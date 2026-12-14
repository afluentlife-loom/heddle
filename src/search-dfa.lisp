;;;; search-dfa.lisp — an unanchored search on DFAs: forward for the end,
;;;; reverse for the start.
;;;;
;;;; WHY. The lazy DFA in thompson.lisp answers only ANCHORED patterns: its
;;;; states are SETS of NFA states, and a set cannot say which thread
;;;; outranks which. An unanchored search's answer depends on that ranking
;;;; (leftmost-first), so fn:matches, fn:replace, fn:tokenize and
;;;; analyze-string over an unanchored pattern all ran the Pike VM: an
;;;; epsilon closure per live thread at every character. RE2 and Rust's
;;;; regex crate answer the same search on DFAs in two passes, and this is
;;;; that design.
;;;;
;;;; FORWARD, for the END. A state is an ORDERED list of raw NFA states,
;;;; in thread priority, plus whether new threads are still being seeded.
;;;; A step does exactly what %STEP-THREADS and THOMPSON-RUN's loop do. An
;;;; :accept ends the step and drops every lower-priority thread. Seeding a
;;;; new thread at each position, at the lowest priority, stops once a
;;;; match is in hand. Each later accept then comes from a higher-priority
;;;; thread, which the Pike VM would let replace the match in hand. So the
;;;; LAST accept the forward pass sees is where the Pike VM's match ends.
;;;;
;;;; REVERSE, for the START. The leftmost-first match starts at the
;;;; leftmost position any match starts at. So from its end E, the
;;;; leftmost S at which the pattern can match exactly [S, E] is the
;;;; start. That is a LONGEST match of the REVERSED pattern, anchored at
;;;; E and read right to left. The reversed AST swaps `^` and `$`. Read
;;;; over the input reversed, position R = LEN - I, a reversed `$` tests
;;;; R = LEN, which is I = 0, the original `^`.
;;;;
;;;; GROUPS, when wanted, come from an anchored run pinned at S, which
;;;; the one-pass engine usually answers.
;;;;
;;;; SCOPE. :thompson programs that are unanchored, not multiline, untagged
;;;; and free of CONTEXT asserts: `\b` and line anchors read a character
;;;; beside the position, which a DFA state cannot carry. Everything else
;;;; keeps THOMPSON-RUN, unchanged.
;;;;
;;;; BUDGET. States are interned under +SEARCH-DFA-BUDGET+, and the table
;;;; is cleared when it fills, as the anchored DFA's is (D4). A pattern
;;;; that keeps clearing it, +SEARCH-DFA-MAX-CLEARS+ times, is no case for
;;;; a DFA. Its searches go back to the Pike VM for good.

(in-package #:heddle)

(defvar *search-dfa-enabled* t
  "When true, an unanchored :thompson search (match-p, scan, scan-all) runs
   on the forward and reverse DFAs of search-dfa.lisp where the pattern
   allows. NIL uses THOMPSON-RUN's Pike VM. The answers must be the same,
   and the differential tests compare them.")

(defvar *reverse-inner-enabled* t
  "When true, an unanchored search whose every match holds a literal after a
   prefix that cannot contain it starts from the literal (%REVERSE-INNER-
   SPAN). NIL leaves it to the forward and reverse search DFAs.")

(defvar *reverse-class-enabled* t
  "When true (and *REVERSE-INNER-ENABLED*), a :thompson test for a match
   may start from the occurrences of a character class of the pattern, the
   rarest-looking, before any literal's (%AST-REVERSE-CLASS). NIL leaves
   the literals and the stepping; the answers are the same.")

(defvar *literal-groups-enabled* t
  "When true, a match's groups that follow from where its literal is — the
   whole prefix one group, the whole rest another (%LITERAL-GROUPS) — are
   built from that, not by a capture pass. NIL leaves them to the engines.")

(defvar *octet-match-enabled* t
  "When true, XPATH-REGEX-MATCH-RANGE-P matches UTF-8 octets where they lie
   when it can (%MATCH-P-OCTETS). NIL decodes them into a scratch string
   first, as before; the answers are the same.")

(defvar *octet-skip-enabled* t
  "When true, a search over UTF-8 octets (%SEARCH-FORWARD-OCTETS) passes the
   octets that leave its state where it is without stepping through them
   (simd-skip.lisp). NIL steps through every octet, as before; the answers
   are the same.")

(defvar *string-skip-enabled* t
  "When true, a search over a string (%SEARCH-FORWARD, with an alphabet)
   passes the characters that leave its state where it is without stepping
   through them (simd-skip-chars.lisp), as the octet search does. NIL steps
   through every character, as before; the answers are the same.")

(defconstant +search-dfa-budget+ 1024
  "States interned per search DFA before its table is cleared.")

(defconstant +search-dfa-max-clears+ 16
  "Clears after which a search DFA gives up and its regex goes back to the
   Pike VM.")

;;; -------------------------------------------------------------------
;;; The reversed AST
;;; -------------------------------------------------------------------

(defun reverse-ast (node)
  "A new AST matching the reverse of every string NODE matches, its anchors
   mirrored: `^` and `$` exchanged, a line anchor turned into the
   assertion that holds at the mirrored position (CHECK-ASSERT's :REV-
   kinds, since XPath's multiline `^` is not `$` read backwards: it fails
   after a final newline), `\b` unchanged. A kind with no mirror here
   (:END-OR-FINAL-NEWLINE, which looks two characters ahead) signals an
   error, and SEARCH-DFA-REVERSE-THUNK declines the pattern."
  (typecase node
    (rx-sequence (make-rx-sequence :children (reverse (mapcar #'reverse-ast (rx-sequence-children node)))))
    (rx-alternation (make-rx-alternation :branches (mapcar #'reverse-ast (rx-alternation-branches node))))
    (rx-group (make-rx-group :index (rx-group-index node) :name (rx-group-name node)
                             :body (reverse-ast (rx-group-body node))))
    (rx-quantifier (make-rx-quantifier :body (reverse-ast (rx-quantifier-body node))
                                       :min (rx-quantifier-min node) :max (rx-quantifier-max node)
                                       :lazy-p (rx-quantifier-lazy-p node)))
    (rx-anchor (make-rx-anchor :kind (ecase (rx-anchor-kind node)
                                       (:start :end)
                                       (:end :start)
                                       (:line-start :rev-line-start)
                                       (:line-end :rev-line-end)
                                       (:ppcre-line-start :ppcre-line-end)
                                       (:ppcre-line-end :ppcre-line-start)
                                       (:word-boundary :word-boundary)
                                       (:non-word-boundary :non-word-boundary)
                                       ;; XPath's, as symmetric as cl-ppcre's
                                       (:xpath-word-boundary :xpath-word-boundary)
                                       (:xpath-non-word-boundary :xpath-non-word-boundary))))
    (t node)))

;;; The context helpers (%CONTEXT-KIND, %CONTEXT-INPUT, …) live in
;;; onepass.lisp, which compiles first and uses them too.

;;; -------------------------------------------------------------------
;;; The machine
;;; -------------------------------------------------------------------

(defstruct (search-dfa (:conc-name sd-))
  (program nil)
  ;; the program's alphabet, or NIL: every state is keyed by it
  (alphabet nil)
  ;; :FIRST (leftmost-first, the forward pass) or :LONGEST (the reverse)
  (mode :first :type keyword)
  ;; the program reads context (see above): states carry PREV
  (context nil)
  (multiline nil)
  (table (host:make-hash-table* :test 'equal :synchronized t))
  ;; initial states by PREV, cached; dropped on a clear
  (starts (make-array +context-codes+ :initial-element nil))
  ;; the same for a run anchored at its start (%SD-ANCHORED-INITIAL): the
  ;; start state, not seeding
  (anchored-starts (make-array +context-codes+ :initial-element nil))
  (clears 0 :type fixnum)
  (off nil)
  ;; a simulation for closures, borrowed with a CAS like the others
  (sim nil)
  ;; the idle skip's first +SKIP-PROBE+ runs and the characters they
  ;; covered, and SKIP-OFF once they showed it does not pay here
  (skip-runs 0 :type fixnum)
  (skip-chars 0 :type fixnum)
  (skip-off nil)
  ;; the same for the prefilter (%PF-PROBE): its first +PF-PROBE+ asks
  ;; mid-search, how far each carried the search, and PF-OFF once they
  ;; showed that asking does not pay
  (pf-asks 0 :type fixnum)
  (pf-chars 0 :type fixnum)
  (pf-off nil)
  ;; characters a string search steps through before its first look for a
  ;; skip (%SEARCH-FORWARD): +OCTET-SKIP-FIRST-LOOK+, doubled by each skip
  ;; that did not pay up to +LOOK-FIRST-FAR+, and put back by one that did.
  ;; Shared by every thread and written without a lock: any of its values
  ;; is a distance a search may use
  (look-first 16 :type fixnum)
  ;; the probe of the skip a span search over octets begins with
  ;; (%SPAN-START-SKIP): how many were tried, how many paid, and START-OFF
  ;; once the first +START-SKIP-PROBE+ showed fewer than half do
  (start-tries 0 :type fixnum)
  (start-pays 0 :type fixnum)
  (start-off nil))

(defstruct (sd-state (:conc-name sds-))
  (raw #() :type simple-vector)        ; ordered raw NFA ids
  (seeding nil :type boolean)
  ;; the kind of the character before: :START, or :ANY without context,
  ;; else :NEWLINE :RETURN :WORD :OTHER
  (prev :start :type keyword)
  ;; an :accept in the closure with the end still open (never set with
  ;; context: a transition decides that), and with the end reached here
  (accept-open nil :type boolean)
  (accept-real nil :type boolean)
  ;; without context: the consuming entries a step walks, in priority order
  ;; (in :FIRST mode, only those ahead of the first :accept)
  (tests #() :type simple-vector)
  (nexts #() :type (simple-array fixnum (*)))
  ;; RAW empty and seeding: nothing alive, a prefilter may skip
  (idle nil :type boolean)
  (ascii nil)
  (extra nil)
  ;; per alphabet class, when the program has one (charset.lisp): the next
  ;; state, and with context whether the step's position accepted (ACC,
  ;; T or NIL per class: a plain vector, as a bit vector's write rewrites
  ;; its whole word and two threads filling neighbouring classes would lose
  ;; one). Without an alphabet, ASCII and EXTRA key by character, and an
  ;; entry is (next . accepted-here) with context.
  (trans nil)
  (acc nil)
  ;; an IDLE state's ASCII characters that leave it where it is, accepting
  ;; nothing, as a bit per code (%SD-SKIP-TABLE), or :NONE when there are
  ;; none; NIL for a state that is not idle
  (skip nil)
  ;; With an alphabet, the state as the search loops walk it (%SD-MAKE-VEC):
  ;; per class the next state's VEC, :DEAD or NIL, then this state, its
  ;; ACCEPT-OPEN, its ACC and its octet skip (%OCTET-SKIP-FOR: NIL until
  ;; asked for). One load a character where TRANS took two
  ;; (the state's TRANS, then the entry): 0.87 ns a character against 3.5
  ;; on (\w+) (\d+) over prose (2026-10-09).
  (vec nil))

(defun %sd-borrow-sim (sd)
  (let ((cached (sd-sim sd)))
    (if (and cached (eq cached (host:compare-and-swap (sd-sim sd) cached nil)))
        cached
        (make-simulation (sd-program sd)))))

(defun %sd-key (raw seeding prev)
  "RAW, SEEDING and PREV as a string, which EQUAL hashes in full: a flags
   character, then one character per NFA id (%ID-CHAR, which moves an id from
   #xD800 up past the surrogates)."
  (let ((key (make-string (1+ (length raw)))))
    (setf (char key 0) (code-char (+ (if seeding 1 0) (* 2 (%context-code prev)))))
    (loop for id across raw for i from 1
          do (setf (char key i) (%id-char id)))
    key))

(defun %sd-close (sd sim raw seeding input pos len)
  "RAW, then the start state when SEEDING, closed in that order at POS of
   INPUT (LEN long): (values dense count), in priority order."
  (let ((program (sd-program sd)) (multiline (sd-multiline sd)))
    (incf (ts-gen sim))
    (setf (ts-carry sim) nil)
    (let ((dense (ts-dense-a sim)) (count 0))
      (loop for id across raw
            do (setf count (%add-thread-fn sim dense nil count id 0 pos input len multiline 0)))
      (when seeding
        (setf count (%add-thread-fn sim dense nil count (tp-start program) 0 pos input len multiline 0)))
      (values dense count))))

(defun %sd-accepts-p (sd dense count)
  (let ((kinds (tp-kinds (sd-program sd))))
    (dotimes (k count nil)
      (when (eq (svref kinds (aref dense k)) :accept) (return t)))))

(defun %sd-make-vec (sd state)
  "STATE with its VEC, when SD has an alphabet: NC entries for the classes
   (NIL until a step caches them), then STATE itself, its ACCEPT-OPEN and
   its ACC, so the search loops read everything from the one vector; and
   last its octet skip (%OCTET-SKIP-FOR), NIL until a search, over octets or
   over a string, first asks for it."
  (let ((alpha (sd-alphabet sd)))
    (when alpha
      (let* ((nc (alpha-count alpha))
             (vec (make-array (+ nc 4) :initial-element nil)))
        (setf (svref vec nc) state
              (svref vec (+ nc 1)) (sds-accept-open state)
              (svref vec (+ nc 2)) (sds-acc state)
              (sds-vec state) vec)))
    state))

(defun %sd-build (sd raw seeding prev)
  (let* ((program (sd-program sd))
         (kinds (tp-kinds program))
         (sim (%sd-borrow-sim sd))
         (first (eq (sd-mode sd) :first))
         (accept-open nil) (accept-real nil)
         (tests '()) (nexts '()))
    (if (sd-context sd)
        ;; only the end is decided by the state; a step decides the rest
        (multiple-value-bind (input pos len) (%context-input prev :end)
          (multiple-value-bind (dense count) (%sd-close sd sim raw seeding input pos len)
            (setf accept-real (%sd-accepts-p sd dense count))))
        (let ((pos (if (eq prev :start) 0 1)))
          (multiple-value-bind (dense count) (%sd-close sd sim raw seeding "" pos +stepper-open-end+)
            (dotimes (k count)
              (let ((id (aref dense k)))
                (if (eq (svref kinds id) :accept)
                    (progn (setf accept-open t)
                           (when first (return)))
                    (progn (push (svref (tp-tests program) id) tests)
                           (push (aref (tp-next1 program) id) nexts))))))
          (multiple-value-bind (dense count) (%sd-close sd sim raw seeding "" pos pos)
            (setf accept-real (%sd-accepts-p sd dense count)))))
    (%publish (sd-sim sd) sim)
    (%sd-make-vec
     sd
     (make-sd-state :raw raw :seeding seeding :prev prev
                    :trans (let ((alpha (sd-alphabet sd)))
                             (and alpha (make-array (alpha-count alpha) :initial-element nil)))
                    :acc (let ((alpha (sd-alphabet sd)))
                           (and alpha (sd-context sd) (make-array (alpha-count alpha) :initial-element nil)))
                    :ascii (and (null (sd-alphabet sd)) (make-array 128 :initial-element nil))
                    :accept-open accept-open :accept-real accept-real
                    :tests (coerce (nreverse tests) 'simple-vector)
                    :nexts (coerce (nreverse nexts) '(simple-array fixnum (*)))
                    :idle (and seeding (zerop (length raw)))))))

(defun %sd-intern (sd raw seeding prev)
  (let* ((table (sd-table sd))
         (key (%sd-key raw seeding prev)))
    (or (gethash key table)
        (let ((built (%sd-build sd raw seeding prev)))
          (when (>= (hash-table-count table) +search-dfa-budget+)
            (clrhash table)
            ;; the cached roots go with the clear, or they keep the whole
            ;; walked graph alive (see %DFA-INTERN)
            (fill (sd-starts sd) nil)
            (fill (sd-anchored-starts sd) nil)
            (when (>= (incf (sd-clears sd)) +search-dfa-max-clears+)
              (setf (sd-off sd) t)))
          (setf (gethash key table) built)
          ;; an idle state's skip table, built with it, so the search loop
          ;; only reads it (%SEARCH-FORWARD); after the state is in the
          ;; table, as building it steps the state to itself
          (when (sds-idle built) (%sd-skip-table sd built))
          built))))

(defun %sd-prev (sd input pos)
  "The PREV kind a pass begins with at POS of INPUT."
  (cond ((zerop pos) :start)
        ((sd-context sd) (%context-kind (schar input (1- pos))))
        (t :any)))

(defun %sd-initial (sd prev)
  "The state a pass begins in: nothing alive, seeding in :FIRST mode; the
   start state itself, unseeded, in :LONGEST."
  (let ((code (%context-code prev)))
    (or (svref (sd-starts sd) code)
        (%publish (svref (sd-starts sd) code)
                  (if (eq (sd-mode sd) :first)
                      (%sd-intern sd #() t prev)
                      (%sd-intern sd (vector (tp-start (sd-program sd))) nil prev))))))

(defun %sd-anchored-initial (sd prev)
  "The state a :FIRST pass anchored at its start begins in: the program's
   start, not seeding, so no match is looked for after the first position."
  (let ((code (%context-code prev)))
    (or (svref (sd-anchored-starts sd) code)
        (%publish (svref (sd-anchored-starts sd) code)
                  (%sd-intern sd (vector (tp-start (sd-program sd))) nil prev)))))

(defun %sd-compute (sd state ch)
  "STATE's transition on CH, computed: (values next accepted-here)."
  (if (sd-context sd)
      (let* ((program (sd-program sd))
             (kinds (tp-kinds program))
             (tests (tp-tests program))
             (next1 (tp-next1 program))
             (first (eq (sd-mode sd) :first))
             (sim (%sd-borrow-sim sd))
             (accepted nil) (raw '()))
        (multiple-value-bind (input pos len) (%context-input (sds-prev state) ch)
          (multiple-value-bind (dense count) (%sd-close sd sim (sds-raw state) (sds-seeding state) input pos len)
            (dotimes (k count)
              (let ((id (aref dense k)))
                (if (eq (svref kinds id) :accept)
                    (progn (setf accepted t) (when first (return)))
                    (when (funcall (the function (svref tests id)) ch)
                      (let ((n (aref next1 id))) (unless (member n raw) (push n raw)))))))))
        (%publish (sd-sim sd) sim)
        (let ((seeding (and (sds-seeding state) (not accepted))))
          (values (if (and (null raw) (not seeding))
                      :dead
                      (%sd-intern sd (coerce (nreverse raw) 'simple-vector) seeding (%context-kind ch)))
                  accepted)))
      (let* ((tests (sds-tests state))
             (nexts (sds-nexts state))
             (raw '())
             ;; seeding stops once a match is in hand
             (seeding (and (sds-seeding state) (not (sds-accept-open state)))))
        (dotimes (i (length tests))
          (when (funcall (the function (svref tests i)) ch)
            (let ((n (aref nexts i)))
              (unless (member n raw) (push n raw)))))
        (values (if (and (null raw) (not seeding))
                    :dead
                    (%sd-intern sd (coerce (nreverse raw) 'simple-vector) seeding :any))
                (sds-accept-open state)))))

(declaim (inline %sd-step))

(defun %sd-step (sd state ch)
  "(values next accepted-here): the state STATE goes to on CH (or :DEAD),
   and whether a match ends at the position before CH. The cached step by
   alphabet class is this inline fast path, its types declared; the rest is
   %SD-STEP-SLOW. The step was about 5.6 ns a character, through generic
   accessors and a cons per context transition (2026-10-09)."
  (declare (type search-dfa sd) (type sd-state state) (type character ch)
           (optimize speed))
  (let ((trans (sds-trans state)))
    (if trans
        (let* ((k (char-class-id (sd-alphabet sd) ch))
               (next (svref (the simple-vector trans) k)))
          (declare (type fixnum k))
          (if next
              (values next (if (sd-context sd)
                               (svref (the simple-vector (sds-acc state)) k)
                               (sds-accept-open state)))
              (%sd-step-slow sd state ch)))
        (%sd-step-slow sd state ch))))

(defun %sd-step-slow (sd state ch)
  "%SD-STEP when the step is not cached by class: compute it and cache it —
   by class (ACC written before TRANS is published, so a reader that sees
   the next state sees its flag), or by character when there is no alphabet."
  (declare (type sd-state state) (type character ch))
  (let* ((code (char-code ch))
         (trans (sds-trans state))
         (class (and trans (char-class-id (sd-alphabet sd) ch)))
         (cached (cond (class nil)
                       ((< code 128) (svref (sds-ascii state) code))
                       (t (getf (sds-extra state) code)))))
    (if cached
        (if (sd-context sd)
            (values (car cached) (cdr cached))
            (values cached (sds-accept-open state)))
        (multiple-value-bind (next accepted) (%sd-compute sd state ch)
          (cond (class
                 (when (sd-context sd) (setf (svref (sds-acc state) class) accepted))
                 (%publish (svref trans class) next)
                 ;; and the loops' vector: the next state's VEC, after ACC
                 (%publish (svref (sds-vec state) class)
                           (if (eq next :dead) :dead (sds-vec next))))
                (t (let ((entry (if (sd-context sd) (cons next accepted) next)))
                     (if (< code 128)
                         (%publish (svref (sds-ascii state) code) entry)
                         (%publish (getf (sds-extra state) code) entry)))))
          (values next accepted)))))

(defun %non-ascii-stays-p (sd state)
  "Does every character past ASCII step STATE to itself, no match ending
   there? Each of the alphabet's intervals is asked by one character, its
   first or U+0080 if that is later: an interval's characters are one
   class, and step alike. (An interval that ends before U+0080 so asks
   U+0080 again, which is some other interval's, and changes nothing.
   Nor does an interval with no character, the surrogates' on CCL: it asks
   the next character there is (%FIRST-CHAR-FROM), another interval's, and
   text cannot hold one of its own.)"
  (declare (type sd-state state))
  (let ((starts (alpha-starts (sd-alphabet sd))))
    (dotimes (j (length starts) t)
      (multiple-value-bind (next accepted)
          (%sd-step sd state (%first-char-from (max (aref starts j) 128)))
        (unless (and (eq next state) (not accepted))
          (return nil))))))

(defun %octet-skip-for (sd state)
  "The octets that step STATE to itself with no match ending there, as an
   OCTET-SKIP (simd-skip.lisp) for the octet search to pass without
   stepping: each ASCII code that does, and every octet past 127 when every
   character past ASCII does (%NON-ASCII-STAYS-P). A state no octet leaves
   where it is has the empty set, which passes nothing. The string search
   reads the same set as one of characters (simd-skip-chars.lisp): its
   ASCII codes, and every character past them or none.

   As %SD-SKIP-TABLE, the string search's, but of any state, idle or not:
   a state in the middle of a match that loops (the .* of foo.*bar) is
   passed through the same way. Asking steps STATE on every ASCII code and
   a character of each class past ASCII, so those steps are made and cached
   whether or not the text ever holds them: once a state."
  (declare (type sd-state state))
  (let ((bits (make-array 128 :element-type 'bit :initial-element 0)))
    (dotimes (code 128)
      (multiple-value-bind (next accepted) (%sd-step sd state (code-char code))
        (when (and (eq next state) (not accepted))
          (setf (sbit bits code) 1))))
    (make-octet-skip bits (%non-ascii-stays-p sd state))))

(defun %skip-chars-past-page (sd state vec slot skip input j end)
  "Where the string search goes on from when %SKIP-CHARS, passing STATE's
   set SKIP, has stopped at INPUT[J], a character past ASCII, and SKIP is
   not WIDE: J, or further.

   Characters past ASCII do not all leave STATE where it is, so the set
   has none of them, and text past ASCII stops the sixteens at every
   character: Greek or accented prose under \\p{Lu}\\p{Lu}\\d was stepped
   through whole, 100 to 140 us for 100,000 characters (2026-10-11). But
   an alphabet's letters mostly lie together. So where the character
   stopped at would itself have been passed, the 128 codes about it are
   asked of STATE once, as %OCTET-SKIP-FOR asks ASCII's, and kept in VEC's
   SLOT as the set's PAGE: the passing goes on by both, here and at every
   later look. One page a state, the first its text shows: a text of two
   alphabets is passed in the first's."
  (declare (type sd-state state) (type simple-vector vec) (type octet-skip skip)
           (type simple-string input) (type fixnum slot j end))
  (if (not (minusp (osk-page skip)))
      j
      (flet ((stays-p (ch)
               (multiple-value-bind (next accepted) (%sd-step sd state ch)
                 (and (eq next state) (not accepted)))))
        (if (not (stays-p (schar input j)))
            j
            (let ((page (logandc2 (char-code (schar input j)) 127))
                  (pbits (make-array 128 :element-type 'bit :initial-element 0)))
              (dotimes (k 128)
                (when (stays-p (code-char (+ page k)))
                  (setf (sbit pbits k) 1)))
              (let ((paged (make-paged-octet-skip skip page pbits)))
                (setf (svref vec slot) paged)
                (%skip-chars paged input j end)))))))

(defconstant +octet-skip-first-look+ 16
  "Octets the octet search steps through before its first look for a skip:
   a value shorter than this is never looked at, and pays nothing. The
   string search's too, in characters, where its DFA has not found reason
   to look later (SD-LOOK-FIRST); as are the three constants below.")

(defconstant +octet-skip-near+ 4
  "Octets from a skip that paid to the next look: a match that fails after
   a few octets is back in the state the skip left, and is passed again.")

(defconstant +octet-skip-far+ 1024
  "The most octets between two looks. Each skip that does not pay doubles
   the distance to the next look, up to this: text that never pays is
   looked at once a kilobyte.")

(defconstant +octet-skip-pays+ 8
  "Octets a skip must pass to have paid: about what its call costs in
   steps (5 ns against 1.1 a step, 2026-10-10).")

(defconstant +look-first-far+ 64
  "The most characters a string search steps through before its first look
   (SD-LOOK-FIRST). The looks of one search space themselves out where
   skips do not pay, but a scan is many searches, each beginning again at
   +OCTET-SKIP-FIRST-LOOK+: (\\w+) (\\d+) over prose, a match every 49
   characters, made two skips a match that passed nothing, 5% of its time
   (2026-10-10). So what the last skips found is kept with the DFA, as a
   distance: where they did not pay, searches shorter than this are not
   looked at; where one pays, the next search looks early again. Not
   further than this, so that a text which would pay is never stepped
   through for long before it is found to.")

(defmacro %skip-kept (sd passed v gap home)
  "What a look's skip, made from the state vector V and having PASSED that
   many characters or octets, leaves behind. For the same search's next
   look, in the places GAP and HOME: one that paid brings the next look
   near and makes V the state a later look skips from at once; one that
   did not puts the next look twice as far off, and leaves HOME as it was
   (the skip may have been another state's, and where it was HOME's own
   the looks are already further apart). For the DFA's next search, in
   SD's LOOK-FIRST: brought back by one that paid, put off by one that did
   not. The string search's looks and the octet search's keep the same
   things, so both write them here."
  `(let ((first (sd-look-first ,sd)))
     (declare (type fixnum first))
     (cond ((>= ,passed +octet-skip-pays+)
            (setf ,gap +octet-skip-near+ ,home ,v)
            (unless (= first +octet-skip-first-look+)
              (setf (sd-look-first ,sd) +octet-skip-first-look+)))
           (t
            (setf ,gap (min +octet-skip-far+ (* 2 ,gap)))
            (when (< first +look-first-far+)
              (setf (sd-look-first ,sd) (* 2 first)))))))

;;; -------------------------------------------------------------------
;;; The passes
;;; -------------------------------------------------------------------

;;; Most characters of a sparse search leave the forward DFA in its idle
;;; state: \d+ over prose reads ~49 characters a match, every one but the
;;; digits a step back to where it was, at ~3 ns a step — the whole of its
;;; gap to ICU (2026-10-09). An idle state's characters that keep it there
;;; are known once its transitions are, so a search that starts idle first
;;; runs over them in a loop that only reads the character and its bit.
;;;
;;; Only at the start: every scan-all search after the first begins where
;;; the last match ended, so that is where the stretches are. Skipping
;;; again whenever the step loop comes back to idle measured slower on
;;; other patterns — any code added to the loop, even a call it never
;;; makes, costs every search its registers (SBCL keeps none across a
;;; call), and mail-shaped text lost 30%.
;;;
;;; And a skip costs ~3-4 ns whether it covers a character or forty, so it
;;; pays only where the stretches are long: (\w+) (\d+) over prose skips
;;; the single space after each match, and its forward pass took 0.43 ms
;;; against 0.40 without. The first +SKIP-PROBE+ skips decide, per DFA.

(defconstant +skip-probe+ 256)
(defconstant +skip-min-average+ 3)

(defconstant +skip-run-near+ 16
  "Characters a search that starts idle passes one at a time before it
   passes sixteen at a time (%SKIP-CHARS): about where that call's cost is
   met. A scan for \\p{Lu}\\w+ with a capital every 48 characters gains 10%
   so, and would gain 22% with the call made at the first character; but
   then the same scan over French prose, its runs a word or two long,
   loses 4%, and from here it loses nothing (2026-10-10).")

(defun %sd-skip-table (sd state)
  "STATE's skip table, built and published once (%SD-INTERN builds an idle
   state's with it): a bit per ASCII code, 1 when that character steps
   STATE to itself and no match ends there."
  (declare (type sd-state state))
  (or (sds-skip state)
      (let ((table (let ((bits (make-array 128 :element-type 'bit :initial-element 0)))
                     (dotimes (code 128)
                       (multiple-value-bind (next accepted) (%sd-step sd state (code-char code))
                         (when (and (eq next state) (not accepted))
                           (setf (sbit bits code) 1))))
                     (if (find 1 bits) bits :none))))
        (%publish (sds-skip state) table)
        table)))

(declaim (inline %skip-run))

(defun %skip-run (sd state bits input pos end)
  "(values position conclusive): the first position in [POS, END) whose
   character does not keep the idle STATE where it is, or END: an ASCII
   character by its bit in BITS, any other by STATE's cached transition
   for its alphabet class. One whose transition is not cached yet stops
   the run too, for the step to compute it, but says nothing about how
   far skips go here: CONCLUSIVE is NIL."
  (declare (type search-dfa sd) (type sd-state state) (type simple-bit-vector bits)
           (type simple-string input) (type fixnum pos end) (optimize speed))
  ;; unchecked reads: %SEARCH-FORWARD, the caller, checked END against
  ;; the input once, and POS stays below it
  (let ((trans (sds-trans state))
        (alphabet (sd-alphabet sd))
        (acc (sds-acc state))
        (open (sds-accept-open state)))
    (macrolet ((run (type)
                 `(let ((s input))
                    (declare (type ,type s) (optimize (safety 0)))
                    (loop while (< pos end)
                          do (let* ((ch (schar s pos)) (code (char-code ch)))
                               (unless (if (< code 128)
                                           (= 1 (sbit bits code))
                                           ;; past a non-ASCII character too, so text
                                           ;; with accents keeps skipping: French prose
                                           ;; stopped at its first é (2026-10-09)
                                           (and trans
                                                (let* ((k (char-class-id alphabet ch))
                                                       (next (svref (the simple-vector trans) k)))
                                                  (declare (type fixnum k))
                                                  (unless next (return (values pos nil)))
                                                  (and (eq next state)
                                                       (not (if acc
                                                                (svref (the simple-vector acc) k)
                                                                open))))))
                                 (return (values pos t))))
                             (incf pos))
                    (values pos t))))
      (if (typep input '(simple-array character (*)))
          (run (simple-array character (*)))
          (run simple-string)))))

(defconstant +pf-probe+ 256)

(defconstant +pf-min-average+ 32)

(defun %pf-probe (sd prefilter pos end next found)
  "Count one ask of PREFILTER at POS, and how far it carried the search.
   Once +PF-PROBE+ asks carried it under +PF-MIN-AVERAGE+ characters on
   average, SD stops asking (PF-OFF): from then the search steps, which is
   what an ask that carries it nowhere costs more than.

   A prefilter that only REJECTS (an inner literal with no bound before
   it) carries the search to FOUND, where it found its literal, or to END
   when none is left: a literal that is everywhere rejects nothing, and
   asking cost (\\w+) (\\d+) over prose — a space every few characters — 59
   of its forward pass's 188 us (2026-10-09). A literal found nowhere
   counts the rest of the input, so a rare one is kept.

   One that says WHERE a match can begin (a prefix, first characters, or a
   literal a bounded way in) carries it to NEXT, the position it gave.
   (fox|dog) \\d+ [A-Z] over prose is given an f or a d every 25
   characters, and each one costs a search for it and a start state: 150
   us for 99 KB against 108 stepping through it (2026-10-10). An ask that
   finds no position at all is not counted: it has rejected the rest of
   the input, and a regex asked of many short values that hold no
   candidate should not lose its prefilter for the long text asked next."
  (declare (type fixnum pos end))
  (let ((asks (sd-pf-asks sd)))
    (when (< asks +pf-probe+)
      (let ((carried (if (and (null (pf-prefix prefilter)) (null (pf-chars prefilter))
                              (null (pf-inner-max prefilter)))
                         (- (the fixnum (or found end)) pos)
                         (and next (- (the fixnum next) pos)))))
        (when carried
          (setf (sd-pf-asks sd) (1+ asks))
          (incf (sd-pf-chars sd) (the fixnum carried))
          (when (and (= (1+ asks) +pf-probe+)
                     (< (sd-pf-chars sd) (* +pf-min-average+ +pf-probe+)))
            (setf (sd-pf-off sd) t)))))))

(defun %search-forward (sd input start end prefilter first-only &optional anchored)
  "The end of the leftmost-first match in INPUT[START, END), or NIL. With
   FIRST-ONLY, the first position any match ends at, for match-p, which
   needs no more. ANCHORED: only a match starting at START (no prefilter).
   A second value is how far the walk read, END where it ran out or a
   prefilter found nothing more: for a caller that runs it from many places
   and must count what that costs (%REVERSE-INNER-SPAN)."
  (declare (type search-dfa sd) (type simple-string input) (type fixnum start end))
  ;; once a search, for %SKIP-RUN's unchecked reads
  (unless (<= end (length input))
    (error "search-dfa: END ~d is past the input's ~d characters" end (length input)))
  ;; a prefilter whose literal turned out to be everywhere (%PF-PROBE)
  (when (and prefilter (sd-pf-off sd)) (setf prefilter nil))
  (let ((state (if anchored
                   (%sd-anchored-initial sd (%sd-prev sd input start))
                   (%sd-initial sd (%sd-prev sd input start))))
        (pos start)
        (last-end nil)
        ;; the inner-literal memo (PREFILTER-NEXT): it never outlives the
        ;; search, so on the stack — a heap cons was 16 bytes a search,
        ;; which guard15's zero-allocation match-p caught (2026-10-09)
        (hint (list nil))
        ;; a prefilter that only REJECTS (PREFILTER-IDLE-P) has nothing to
        ;; say before QUIET, where the literal it found stops covering: one
        ;; compare a character there, not the whole question. Asked at
        ;; every idle character, the question cost a dense scan's ^\s*(\w+):
        ;; about 80 ns a match against the DFA's 120 (2026-10-09).
        (quiet -1)
        ;; the idle skip, unless a prefilter already jumps to where a match
        ;; can begin (a prefix or first characters): then it only costs
        (skip-p (and (not (sd-skip-off sd))
                     (or (null prefilter)
                         (and (null (pf-prefix prefilter)) (null (pf-chars prefilter)))))))
    (declare (type fixnum pos quiet) (dynamic-extent hint))
    ;; the search starts idle, so it starts with the skip, where it pays
    ;; (above, before %SD-SKIP-TABLE); the step loop is left as it was
    (when (and skip-p (sds-idle state))
      (let ((skip (sds-skip state)))
        (when (simple-bit-vector-p skip)
          (let* ((from pos) (conclusive t) (vec (sds-vec state))
                 (near (min end (+ pos +skip-run-near+))))
            (declare (type fixnum near))
            ;; a character at a time for the first few (%SKIP-RUN), which is
            ;; all most runs are; one that is still going is passed sixteen
            ;; characters at a time (%SKIP-CHARS), as far as that goes: to
            ;; the first character outside the state's set, or the first
            ;; past ASCII where they do not all stay. %SKIP-RUN then goes
            ;; on from there, and knows each character past ASCII by its
            ;; class.
            (setf (values pos conclusive)
                  (%skip-run sd state skip input pos (if (and vec *string-skip-enabled*) near end)))
            (when (and conclusive vec *string-skip-enabled* (= pos near) (< pos end))
              (let ((slot (1- (length (the simple-vector vec)))))
                (let ((set (or (svref vec slot)
                               (%publish (svref vec slot) (%octet-skip-for sd state)))))
                  (setf pos (%skip-chars set input pos end))
                  ;; stopped by a character past ASCII: by the set's page,
                  ;; made now if it has none
                  (when (and (< pos end) (>= (char-code (schar input pos)) 128) (not (osk-wide set)))
                    (setf pos (%skip-chars-past-page sd state vec slot set input pos end)))))
              (setf (values pos conclusive) (%skip-run sd state skip input pos end)))
            ;; the probe: counts shared by every thread, so only roughly
            ;; right, which is all a decision needs; a run cut short by a
            ;; transition not yet computed is not counted, or text with
            ;; accents could turn the skip off before its cache filled
            (let ((runs (sd-skip-runs sd)))
              (when (and conclusive (< runs +skip-probe+))
                (setf (sd-skip-runs sd) (1+ runs))
                (incf (sd-skip-chars sd) (- pos from))
                (when (and (= (1+ runs) +skip-probe+)
                           (< (sd-skip-chars sd) (* +skip-min-average+ +skip-probe+)))
                  (setf (sd-skip-off sd) t))))))))
    (%string-cases (input)
      (let ((v (sds-vec state)))
        (if v
            ;; with an alphabet, the states' vectors (SDS-VEC): one load a step
            (let* ((alphabet (sd-alphabet sd))
                   (ascii (alpha-ascii alphabet))
                   (nc (alpha-count alphabet))
                   (context (sd-context sd))
                   ;; where the walk stops stepping to be looked at (below),
                   ;; or END if that is nearer: the one bound the loop tests
                   ;; a step, as %SEARCH-FORWARD-OCTETS
                   (stop (if *string-skip-enabled*
                             (min end (+ pos (sd-look-first sd)))
                             end))
                   ;; the state the last look found, and the characters from
                   ;; a look to the next
                   (seen nil)
                   (gap +octet-skip-near+)
                   ;; the state whose skip last paid: a look that finds the
                   ;; walk back in it skips there and then, where SEEN alone
                   ;; would take a second look (a match begun and failed in
                   ;; between has put another state in SEEN). Asked only at
                   ;; a look: asked at every step it found the state four
                   ;; characters sooner and cost every search 2 to 6%
                   ;; (2026-10-10)
                   (home nil))
              ;; unchecked: a class is below NC, and a VEC holds NC + 4
              (declare (type simple-vector v) (type alphabet alphabet)
                       (type (simple-array fixnum (*)) ascii) (type fixnum nc stop gap)
                       (optimize speed (safety 0)))
              (loop
                ;; nothing alive and nothing in hand: skip to the next candidate
                (when (and prefilter (> pos quiet) (sds-idle (svref v nc)) (< pos end))
                  (if (prefilter-idle-p prefilter pos hint)
                      (setf quiet (- (the fixnum (car hint)) (pf-inner-min prefilter)))
                      (let ((next (prefilter-next prefilter input pos end hint)))
                        (%pf-probe sd prefilter pos end next (and next (car hint)))
                        (unless next (return (values last-end end)))
                        (when (> next pos)
                          (setf pos next
                                v (sds-vec (%sd-initial sd (%sd-prev sd input next)))))
                        ;; found not to pay (%PF-PROBE): no more asks, this
                        ;; search or the next
                        (when (sd-pf-off sd) (setf prefilter nil)))))
                (when (>= pos stop)
                  ;; Before END, a look at the walk, as the octet search's
                  ;; (%SEARCH-FORWARD-OCTETS says how the looks are spaced):
                  ;; found in the state the last look found, it is taken to
                  ;; be looping there, and the characters that leave that
                  ;; state where it is, no match ending, are passed sixteen
                  ;; at a time (%SKIP-CHARS), not stepped through. No match
                  ;; ends among them, so LAST-END stands.
                  (when (< pos end)
                    (when (or (eq v seen) (eq v home))
                      (let* ((skip (or (svref v (+ nc 3))
                                       (%publish (svref v (+ nc 3))
                                                 (%octet-skip-for sd (svref v nc)))))
                             (j (%skip-chars skip input pos end)))
                        (declare (type fixnum j))
                        (when (and (< j end) (>= (char-code (schar input j)) 128) (not (osk-wide skip)))
                          (setf j (%skip-chars-past-page sd (svref v nc) v (+ nc 3) skip input j end)))
                        ;; and what the skip found is kept two ways: for
                        ;; this search's next look, in GAP and HOME; for
                        ;; the DFA's next search, in its LOOK-FIRST
                        ;; (a set with a page costs twice the work to pass by,
                        ;; so half as much is counted as passed)
                        (%skip-kept sd (if (minusp (osk-page skip)) (- j pos) (ash (- j pos) -1))
                                    v gap home)
                        (setf pos j)))
                    ;; the state this look found, skipped from or not: one
                    ;; skipped from by HOME must replace what the look
                    ;; before left here, or the match that fails the same
                    ;; way after every run is found in that state twice
                    ;; running, and skipped from in vain, every other run
                    (setf seen v
                          stop (min end (+ pos gap))))
                  (when (>= pos end)
                    (return (values (if (sds-accept-real (svref v nc)) end last-end) end))))
                (let* ((ch (schar input pos))
                       (code (char-code ch))
                       (k (if (< code 128) (aref ascii code) (char-class-id alphabet ch)))
                       (next (svref v k))
                       (accepted nil))
                  (declare (type fixnum k))
                  (if next
                      (setf accepted (if context
                                         (svref (the simple-vector (svref v (+ nc 2))) k)
                                         (svref v (+ nc 1))))
                      (multiple-value-bind (nx acc) (%sd-step-slow sd (svref v nc) ch)
                        (setf next (if (eq nx :dead) :dead (sds-vec nx)) accepted acc)))
                  (when accepted
                    (setf last-end pos)
                    (when first-only (return (values pos pos))))
                  (when (eq next :dead) (return (values last-end pos)))
                  (setf v next)
                  (incf pos))))
            (loop
              ;; nothing alive and nothing in hand: skip to the next candidate
              (when (and prefilter (> pos quiet) (sds-idle state) (< pos end))
                (if (prefilter-idle-p prefilter pos hint)
                    (setf quiet (- (the fixnum (car hint)) (pf-inner-min prefilter)))
                    (let ((next (prefilter-next prefilter input pos end hint)))
                      (%pf-probe sd prefilter pos end next (and next (car hint)))
                      (unless next (return (values last-end end)))
                      (when (> next pos)
                        (setf pos next state (%sd-initial sd (%sd-prev sd input next))))
                      (when (sd-pf-off sd) (setf prefilter nil)))))
              (when (= pos end)
                (return (values (if (sds-accept-real state) end last-end) end)))
              (multiple-value-bind (next accepted) (%sd-step sd state (schar input pos))
                (when accepted
                  (setf last-end pos)
                  (when first-only (return (values pos pos))))
                (when (eq next :dead) (return (values last-end pos)))
                (setf state next)
                (incf pos))))))))

(defun %search-reverse (sd input len floor e)
  "The leftmost S >= FLOOR at which the pattern matches INPUT[S, E)
   exactly: SD is the reversed pattern's :LONGEST machine, read from E
   leftwards. LEN is the search's end, where the original `$` holds. A
   second value is how far left it read, to within a character: for a
   caller that counts the reading (%REVERSE-OTHER-MATCH-P)."
  (declare (type search-dfa sd) (type simple-string input) (type fixnum len floor e))
  (let ((state (%sd-initial sd (cond ((= e len) :start)
                                     ((sd-context sd) (%context-kind (schar input e)))
                                     (t :any))))
        (i e)
        (best nil))
    (declare (type fixnum i))
    (%string-cases (input)
      (let ((v (sds-vec state)))
        (if v
            ;; with an alphabet, the states' vectors (SDS-VEC): one load a step
            (let* ((alphabet (sd-alphabet sd))
                   (ascii (alpha-ascii alphabet))
                   (nc (alpha-count alphabet))
                   (context (sd-context sd)))
              ;; unchecked: a class is below NC, and a VEC holds NC + 4
              (declare (type simple-vector v) (type alphabet alphabet)
                       (type (simple-array fixnum (*)) ascii) (type fixnum nc)
                       (optimize speed (safety 0)))
              (loop
                (when (zerop i)
                  (return (values (if (sds-accept-real (svref v nc)) 0 best) i)))
                (let* ((ch (schar input (1- i)))
                       (code (char-code ch))
                       (k (if (< code 128) (aref ascii code) (char-class-id alphabet ch)))
                       (next (svref v k))
                       (accepted nil))
                  (declare (type fixnum k))
                  (if next
                      (setf accepted (if context
                                         (svref (the simple-vector (svref v (+ nc 2))) k)
                                         (svref v (+ nc 1))))
                      (multiple-value-bind (nx acc) (%sd-step-slow sd (svref v nc) ch)
                        (setf next (if (eq nx :dead) :dead (sds-vec nx)) accepted acc)))
                  (when accepted (setf best i))
                  (when (= i floor) (return (values best i)))
                  (when (eq next :dead) (return (values best (1- i))))
                  (setf v next)
                  (decf i))))
            (loop
              (when (zerop i)
                (return (values (if (sds-accept-real state) 0 best) i)))
              (multiple-value-bind (next accepted) (%sd-step sd state (schar input (1- i)))
                (when accepted (setf best i))
                (when (= i floor) (return (values best i)))
                (when (eq next :dead) (return (values best (1- i))))
                (setf state next)
                (decf i))))))))

;;; -------------------------------------------------------------------
;;; Entry points, for thompson.lisp
;;; -------------------------------------------------------------------

(defun search-dfa-reverse-thunk (ast case-insensitive single-line program multiline anchored)
  "At compile time: a function building the reversed pattern's program, or
   NIL when the search DFAs cannot serve this pattern. The reverse is
   compiled only on a pattern's first search, so a compile that never
   searches pays nothing for it."
  (declare (ignore multiline))
  (when (and (not anchored) (%context-supported-p program))
    (lambda ()
      (let ((frag (compile-ast (reverse-ast ast) case-insensitive single-line))
            (accept (make-nfa-state :kind :accept)))
        (setf (nfa-state-next1 (nfa-fragment-accept frag)) accept)
        (nfa->thompson-program (nfa-fragment-start frag))))))

;;; Starting from an inner literal (Rust's regex calls it reverse inner).
;;; When every match is PREFIX · LITERAL · REST, the pattern's top-level
;;; sequence, and no match of PREFIX can hold the literal's first
;;; character, the search can find the literal (%FIND-LITERAL, sb-simd where
;;; it loaded) instead of walking every character with the forward DFA: at
;;; each occurrence in turn, PREFIX read backwards from it gives the leftmost
;;; start, and the whole pattern run forward from there, anchored, gives the
;;; match. Leftmost, because the leftmost match's own literal is the first
;;; occurrence after its start (PREFIX holds none), every earlier occurrence
;;; lies before that start, and one yielding a match would start earlier; and
;;; at its own literal, PREFIX read backwards finds that start and no earlier
;;; one (an earlier one would be the start of a match too). (\w+)@(\w+) over
;;; prose with an @ every 500 characters walked all 99 KB, 165 us, where Rust
;;; took 25 (2026-10-09). Where the literal is everywhere — the space of
;;; (\w+) (\d+) — the occurrences cost more than the walk, so a probe turns it
;;; off (%RI-PROBE).

(defstruct (reverse-inner (:conc-name ri-))
  (literal "" :type simple-string)
  ;; the offset of the literal's rarest character, which %FIND-LITERAL seeks
  (anchor 0 :type fixnum)
  ;; the literal as UTF-8 octets, consed to the offset among them of that
  ;; character's first: made by the first search over octets (%RI-OCTETS)
  (octets nil)
  (prefix '() :type list)               ; the top-level sequence's nodes before it
  ;; the groups, when they follow from where the literal is (%LITERAL-
  ;; GROUPS): PLAN true, the groups holding the whole pattern, the one that
  ;; is the whole prefix and the one that is the whole rest (or NIL), and the
  ;; highest group number
  (plan nil)
  (outer-groups '() :type list)
  (prefix-group nil)
  (suffix-group nil)
  (group-count 0 :type fixnum)
  (single-line nil)
  ;; whether PREFIX cannot hold the literal's first character: :YES, :NO, or
  ;; NIL until first asked (%RI-READY-P), as working out a class's charset
  ;; at every compile made compiling (\w+)@(\w+) 5 -> 78 us
  (checked nil)
  ;; the nodes after the literal, and whether they cannot hold its first
  ;; character, which the literal holds only first (%RI-SUFFIX-FREE-P): the
  ;; same three values
  (suffix '() :type list)
  (suffix-checked nil)
  ;; whether PREFIX is plain (%RI-PLAIN-P), so that a test for a match may
  ;; start from the literal though PREFIX can hold it
  ;; (%REVERSE-OTHER-MATCH-P): T, NIL, or :UNKNOWN until first asked
  (plain :unknown)
  ;; PREFIX reversed, as a :LONGEST search DFA, built on first use
  (sd nil)
  ;; the probe: occurrences seen, the characters between them, and OFF once
  ;; they showed the literal is everywhere
  (seen 0 :type fixnum)
  (gaps 0 :type fixnum)
  ;; and, for a literal the prefix may hold (%REVERSE-OTHER-MATCH-P), the
  ;; characters read to try those occurrences
  (work 0 :type fixnum)
  (off nil)
  ;; for a test that starts from a CLASS of the pattern, not a literal
  ;; (%AST-REVERSE-CLASS): the top-level sequence's nodes, among which the
  ;; class is chosen on first use, and then the chosen one, as the set of
  ;; ASCII codes outside it consed to its charset, or :NONE (%RO-CLASS-READY)
  (class-pending nil)
  (class nil)
  ;; and the searches given up over text past ASCII that the class could
  ;; not pass (%RO-FIND-CLASS): at +RO-CLASS-GIVE-UPS+ it is OFF
  (given-up 0 :type fixnum))

(defun %ri-free-of-p (node code single-line)
  "Whether no match of NODE holds the character CODE: every character node
   has a charset without it. Anything else — an anchor, a back-reference, a
   test with no charset — answers NIL, which declines the pattern."
  (flet ((cs-free (cs) (and cs (not (charset-member-p cs code)))))
    (typecase node
      (rx-literal (/= (char-code (rx-literal-char node)) code))
      (rx-dot (cs-free (dot-charset (or single-line (rx-dot-single-line-p node)))))
      (rx-char-class (cs-free (class-charset node nil)))
      ((or rx-property rx-xml-class rx-shorthand) (cs-free (char-node-charset node nil)))
      (rx-sequence (every (lambda (n) (%ri-free-of-p n code single-line)) (rx-sequence-children node)))
      (rx-alternation (every (lambda (n) (%ri-free-of-p n code single-line)) (rx-alternation-branches node)))
      (rx-group (%ri-free-of-p (rx-group-body node) code single-line))
      (rx-quantifier (%ri-free-of-p (rx-quantifier-body node) code single-line))
      (rx-empty t)
      (t nil))))

(defun %ast-reverse-inner (ast case-insensitive single-line)
  "A REVERSE-INNER for AST when its top-level sequence (the whole pattern, or
   the body of groups holding all of it) has a literal after a non-empty
   prefix, else NIL; whether the prefix can hold the literal's first
   character is asked on first use (%RI-PREFIX-FREE-P), not here. Its PLAN
   says whether the groups follow from where the literal is: every group
   either holds the whole pattern, or is the whole prefix, or the whole
   rest. Case-insensitive patterns are declined: %FIND-LITERAL is exact."
  (unless case-insensitive
    (let ((outer '()))
      (labels ((unwrap (node)
                 (cond ((and (rx-sequence-p node) (= 1 (length (rx-sequence-children node))))
                        (unwrap (first (rx-sequence-children node))))
                       ((rx-group-p node)
                        (push (rx-group-index node) outer)
                        (unwrap (rx-group-body node)))
                       (t node)))
               (groups-in (node)
                 (typecase node
                   (rx-group (1+ (groups-in (rx-group-body node))))
                   (rx-sequence (reduce #'+ (rx-sequence-children node) :key #'groups-in))
                   (rx-alternation (reduce #'+ (rx-alternation-branches node) :key #'groups-in))
                   (rx-quantifier (groups-in (rx-quantifier-body node)))
                   (t 0)))
               (sole-group (nodes)
                 ;; the index of the one group NODES is, holding no other
                 (and (= 1 (length nodes)) (rx-group-p (first nodes))
                      (zerop (groups-in (rx-group-body (first nodes))))
                      (rx-group-index (first nodes)))))
        (let ((top (unwrap ast)))
          (when (rx-sequence-p top)
            (let* ((children (rx-sequence-children top))
                   (j (position-if #'rx-literal-p children)))
              (when (and j (plusp j))
                (let* ((run (loop for c in (nthcdr j children)
                                  while (rx-literal-p c) collect (rx-literal-char c)))
                       (literal (coerce run 'simple-string))
                       (prefix (subseq children 0 j))
                       (rest (nthcdr (+ j (length run)) children))
                       (prefix-group (sole-group prefix))
                       (suffix-group (sole-group rest))
                       (plan (and (or prefix-group (zerop (reduce #'+ prefix :key #'groups-in)))
                                  (or suffix-group (zerop (reduce #'+ rest :key #'groups-in))))))
                  (make-reverse-inner :literal literal :anchor (%literal-anchor literal)
                                      :prefix prefix :suffix rest :single-line single-line
                                      :plan plan :outer-groups outer
                                      :prefix-group prefix-group :suffix-group suffix-group
                                      :group-count (reduce #'max (remove nil (list* prefix-group suffix-group outer))
                                                           :initial-value 0)))))))))))

(defun %ri-prefix-free-p (ri)
  "Whether no match of RI's PREFIX can hold the literal's first character —
   decided on first asking and remembered (a race decides it twice, alike).
   The search from the literal and the groups from where it is both rest on
   it, and the groups need it whatever the search's probe says."
  (case (ri-checked ri)
    (:yes t)
    (:no nil)
    (t (let* ((code (char-code (char (ri-literal ri) 0)))
              (ok (every (lambda (n) (%ri-free-of-p n code (ri-single-line ri))) (ri-prefix ri))))
         (setf (ri-checked ri) (if ok :yes :no))
         ok))))

(defun %ri-suffix-free-p (ri)
  "Whether no match of RI's SUFFIX can hold the literal's first character,
   and the literal holds it only first: the literal is then where the last
   of that character in a match is, as it is where the first is when PREFIX
   cannot hold it. XPath's \\w holds `=' (a symbol, not punctuation), so the
   groups of (\\w+)=(\\d+) follow from its last `=', not its first. Decided
   on first asking and remembered."
  (case (ri-suffix-checked ri)
    (:yes t)
    (:no nil)
    (t (let* ((literal (ri-literal ri))
              (c (char literal 0))
              (ok (and (not (find c literal :start 1))
                       (every (lambda (n) (%ri-free-of-p n (char-code c) (ri-single-line ri)))
                              (ri-suffix ri)))))
         (setf (ri-suffix-checked ri) (if ok :yes :no))
         ok))))

(defun %ri-groups-follow-p (ri)
  "Whether the groups of a match follow from where RI's literal is in it
   (%LITERAL-GROUPS): its PLAN, and the literal the first or the last of
   its first character in the match."
  (and (ri-plan ri) (or (%ri-prefix-free-p ri) (%ri-suffix-free-p ri))))

(defun %ri-ready-p (ri)
  "Whether RI's search may be used: on, not turned off by its probe, and its
   PREFIX cannot hold the literal's first character."
  (and *reverse-inner-enabled*
       (not (ri-off ri))
       (%ri-prefix-free-p ri)))

(defun %ri-prefix-sd (ri alphabet)
  "RI's PREFIX reversed, as a :LONGEST search DFA: built on first use, and a
   racing builder's copy kept by CAS. Keyed by ALPHABET, the whole pattern's
   (its classes lie wholly inside or outside each of PREFIX's tests, a subset
   of the pattern's), so no alphabet is built for it: building one made a
   regex compiled per search take twice as long (2026-10-09)."
  (or (ri-sd ri)
      (let* ((frag (compile-ast (reverse-ast (make-rx-sequence :children (ri-prefix ri)))
                                nil (ri-single-line ri)))
             (accept (make-nfa-state :kind :accept)))
        (setf (nfa-state-next1 (nfa-fragment-accept frag)) accept)
        (let* ((program (nfa->thompson-program (nfa-fragment-start frag)))
               (sd (make-search-dfa :program program :mode :longest :alphabet alphabet)))
          (or (host:compare-and-swap (ri-sd ri) nil sd) sd)))))

(defun %ro-first-vec (rev)
  "The vector of the state REV, a literal's prefix reversed, begins its
   reading in, for a caller to ask of the one character before an
   occurrence: a slot that is :DEAD there says no prefix ends at the
   occurrence, which is what most occurrences of a literal say (the x of
   `[a-z]+ \\d+x` after an o), and saying it there costs a load where the
   reading costs a call, 8 ns an occurrence (2026-10-11). NIL when the
   question cannot be put so: REV reads context, so its first state hangs on
   what follows; it has no vectors; or the prefix can be empty, and an
   occurrence is a start whatever stands before it. Asked by the span
   search from a first literal (%REVERSE-INNER-SPAN) and the tests from a
   later one (%REVERSE-OTHER-MATCH-P)."
  (declare (type search-dfa rev))
  (and (not (sd-context rev))
       (let ((v (sds-vec (%sd-initial rev :any))))
         (and v
              (not (svref v (+ (alpha-count (sd-alphabet rev)) 1)))
              v))))

(defmacro %ro-dead-before (v0 rev code)
  "Whether V0 (%RO-FIRST-VEC) says the reading dies on the ASCII character
   CODE, a form evaluated once."
  `(and ,v0
        (let ((code ,code))
          (and (< code 128)
               (eq :dead
                   (svref (the simple-vector ,v0)
                          (aref (the (simple-array fixnum (*)) (alpha-ascii (sd-alphabet ,rev)))
                                code)))))))

(defun %reverse-inner-span (ri fwd input start end)
  "(values match-start match-end t) for the leftmost-first match in
   INPUT[START, END), found from RI's literal (above), or (values nil nil t)
   when there is none. FWD is the pattern's forward search DFA. The floor of
   each backward read is the place after the last occurrence tried: PREFIX
   holds no occurrence, so no match at a later one starts before it.

   Or (values floor nil :from): given up, the search to go on by the plain
   forward search from FLOOR, before which no match starts. The reading is
   counted, backwards from each occurrence and forwards from each start it
   finds, and past the input's length the literal is given up, here and for
   good (RI is OFF), since the reading could otherwise be the square of the
   length. `[a-z]+ x.*z` over a long line of `ab x ` with its z on the next
   line read from every x to the line's end: 20,000 of them, 75 ms, where
   the plain search takes a tenth of one (2026-10-15)."
  (declare (type simple-string input) (type fixnum start end))
  (let ((rev (%ri-prefix-sd ri (sd-alphabet fwd)))
        (literal (ri-literal ri))
        (floor start)
        (budget (- end start))
        ;; asked for at the first occurrence (%REVERSE-OTHER-MATCH-P says why)
        (v0 :unset))
    (declare (type fixnum floor budget))
    (loop
      (let ((i (%find-literal literal input floor end (ri-anchor ri))))
        (when (null i) (return (values nil nil t)))
        (when (eq v0 :unset) (setf v0 (%ro-first-vec rev)))
        (let ((read 0))
          (declare (type fixnum read))
          (multiple-value-bind (s reached)
              ;; most occurrences are turned away by the character before
              ;; them, with a load where the reading is a call: the x of
              ;; `\\d+x` over prose, after an o
              (if (and (> (the fixnum i) floor)
                       (%ro-dead-before v0 rev (char-code (schar input (1- (the fixnum i))))))
                  (values nil (1- (the fixnum i)))
                  (%search-reverse rev input end floor i))
            (setf read (- (the fixnum i) (the fixnum reached)))
            (when s
              (multiple-value-bind (e stopped) (%search-forward fwd input s end nil nil t)
                (when e (return (values s e t)))
                (incf read (- (the fixnum stopped) (the fixnum s))))))
          (decf budget read)
          ;; the probe weighs the characters an occurrence lets the search
          ;; pass against what trying it cost (%RO-PROBE), not the gap alone:
          ;; the x of `\\d+x` comes every 48 characters, under %RI-PROBE's 64,
          ;; and was dropped, though turned away by a load it costs about 9
          ;; (59 us a search, the octets' 25 with this probe, 2026-10-15)
          (%ro-probe ri (- (the fixnum i) floor) read))
        (setf floor (1+ (the fixnum i)))
        (when (minusp budget)
          (setf (ri-off ri) t)
          (return (values floor nil :from)))))))

(defun %ri-plain-p (node)
  "Whether NODE is made of characters, sequences, alternations, groups and
   repeats only: no anchor and no back-reference. Its reverse can then be
   read by a search DFA that knows nothing of context (%RI-PREFIX-SD)."
  (typecase node
    ((or rx-literal rx-dot rx-char-class rx-property rx-xml-class rx-shorthand rx-empty) t)
    (rx-sequence (every #'%ri-plain-p (rx-sequence-children node)))
    (rx-alternation (every #'%ri-plain-p (rx-alternation-branches node)))
    (rx-group (%ri-plain-p (rx-group-body node)))
    (rx-quantifier (%ri-plain-p (rx-quantifier-body node)))
    (t nil)))

(defun %ast-reverse-other (ast case-insensitive single-line)
  "A REVERSE-INNER for a literal of AST's top-level sequence OTHER than the
   first, which is %AST-REVERSE-INNER's: of the runs of literals after it,
   the one whose rarest character is rarest (%CHAR-RARITY), the longer
   where they tie, the later where they tie again. NIL when there is none,
   when the pattern begins with a literal (the prefilter's to seek), or
   when what stands before the run is not plain (%RI-PLAIN-P). Its prefix
   MAY hold the literal, so only a test for a match can start from it
   (%REVERSE-OTHER-MATCH-P), not a search for the leftmost one."
  (unless case-insensitive
    (labels ((unwrap (node)
               (cond ((and (rx-sequence-p node) (= 1 (length (rx-sequence-children node))))
                      (unwrap (first (rx-sequence-children node))))
                     ((rx-group-p node) (unwrap (rx-group-body node)))
                     (t node))))
      (let ((top (unwrap ast)))
        (when (rx-sequence-p top)
          (let* ((children (coerce (rx-sequence-children top) 'simple-vector))
                 (n (length children))
                 (first (position-if #'rx-literal-p children))
                 (best nil) (best-score nil))
            (when (and first (plusp first))
              ;; past the first run, each later run and its score
              (let ((k (or (position-if-not #'rx-literal-p children :start first) n)))
                (loop while (< k n)
                      do (if (not (rx-literal-p (svref children k)))
                             (incf k)
                             (let* ((end (or (position-if-not #'rx-literal-p children :start k) n))
                                    (literal (coerce (loop for j from k below end
                                                           collect (rx-literal-char (svref children j)))
                                                     'simple-string))
                                    (score (+ (* 1000 (%char-rarity (schar literal (%literal-anchor literal))))
                                              (length literal))))
                               (when (or (null best-score) (>= score best-score))
                                 (setf best (cons k literal) best-score score))
                               (setf k end)))))
              (when best
                (let ((prefix (coerce (subseq children 0 (car best)) 'list)))
                  (when (every #'%ri-plain-p prefix)
                    (make-reverse-inner :literal (cdr best) :anchor (%literal-anchor (cdr best))
                                        :prefix prefix :plain t :single-line single-line)))))))))))

(defun %ro-class-source (node)
  "The charset source of NODE when every match of it holds a character of
   one class at a known place, its first: a class node, alone or repeated
   once or more, in groups or not. NIL for anything else."
  (loop
    (cond ((and (rx-sequence-p node) (= 1 (length (rx-sequence-children node))))
           (setf node (first (rx-sequence-children node))))
          ((rx-group-p node) (setf node (rx-group-body node)))
          ((and (rx-quantifier-p node) (>= (rx-quantifier-min node) 1))
           (setf node (rx-quantifier-body node)))
          (t (return (cond ((rx-char-class-p node) (list :class node nil))
                           ((or (rx-property-p node) (rx-xml-class-p node) (rx-shorthand-p node))
                            (list :node node nil))))))))

(defun %ast-reverse-class (ast case-insensitive single-line)
  "A REVERSE-INNER for a CLASS of AST's top-level sequence, where one of its
   nodes after the first is a class (%RO-CLASS-SOURCE), else NIL: as
   %AST-REVERSE-OTHER's for a literal, a test for a match may start from the
   class's occurrences (%REVERSE-OTHER-MATCH-P), every match holding one
   with the nodes before it matching up to it. `(fox|dog) \\d+ [A-Z]` has
   two spaces, which are everywhere, and a capital, which in prose is not.

   Which class is not decided here, nor whether any serves: that takes
   their charsets, which no compile works out (%RO-CLASS-READY does, on
   first use). Only the sequence's nodes are kept."
  (unless case-insensitive
    (labels ((unwrap (node)
               (cond ((and (rx-sequence-p node) (= 1 (length (rx-sequence-children node))))
                      (unwrap (first (rx-sequence-children node))))
                     ((rx-group-p node) (unwrap (rx-group-body node)))
                     (t node))))
      (let ((top (unwrap ast)))
        (when (rx-sequence-p top)
          (let ((children (coerce (rx-sequence-children top) 'simple-vector)))
            (when (loop for k from 1 below (length children)
                          thereis (%ro-class-source (svref children k)))
              (make-reverse-inner :class-pending children :plain t :single-line single-line))))))))

(defconstant +ro-class-rarity+ 40
  "The least %CHAR-RARITY the commonest ASCII member of a class may have
   for a test to start from the class (%RO-CLASS-READY): punctuation,
   digits, capitals and the rest. A class with a small letter, a space or a
   newline in it is met every few characters of any text.")

(defun %ro-class-ready (ri)
  "The class a test starts from, for an RI of %AST-REVERSE-CLASS: an
   OCTET-SKIP of the ASCII codes OUTSIDE it (and of every code past ASCII,
   when the class has none there), consed to its charset. Chosen on first
   asking: of the sequence's class nodes after the first node, with only
   plain nodes before them (%RI-PLAIN-P), the one whose commonest ASCII
   member is rarest (%CHAR-RARITY; a class with none in ASCII is as rare as
   can be), the earliest where they tie, as less is read back from it. RI's
   PREFIX is then the nodes before it. NIL, and RI off for good, when none
   reaches +RO-CLASS-RARITY+ or has a charset. A race chooses twice, alike."
  (let ((class (ri-class ri)))
    (cond ((consp class) class)
          ((eq class :none) nil)
          (t
           (let ((children (ri-class-pending ri)) (best nil) (best-score (1- +ro-class-rarity+)))
             (declare (type simple-vector children))
             (loop for k from 1 below (length children)
                   do (let* ((source (%ro-class-source (svref children k)))
                             (charset (and source
                                           (every #'%ri-plain-p (subseq children 0 k))
                                           (resolve-charset source))))
                        (when (and charset (plusp (length charset)))
                          (let ((score 96))
                            (dotimes (code 128)
                              (when (charset-member-p charset code)
                                (setf score (min score (%char-rarity (code-char code))))))
                            (when (> score best-score)
                              (setf best (cons k charset) best-score score))))))
             (if (null best)
                 (progn (setf (ri-off ri) t (ri-class ri) :none) nil)
                 (let* ((charset (cdr best))
                        (outside (make-array 128 :element-type 'bit :initial-element 1)))
                   (dotimes (code 128)
                     (when (charset-member-p charset code) (setf (sbit outside code) 0)))
                   (setf (ri-prefix ri) (coerce (subseq children 0 (car best)) 'list))
                   (let ((made (cons (make-octet-skip outside
                                                      (< (aref charset (1- (length charset))) 128))
                                     charset)))
                     (%publish (ri-class ri) made)
                     made))))))))

(defconstant +ro-class-strays+ 64
  "Characters past ASCII that are not in the class which one search for
   its occurrences may stop at (%RO-FIND-CLASS) before it gives the search
   up: the sixteens stop at each, where the class has members past ASCII.")

(defconstant +ro-class-give-ups+ 4
  "Searches from a class that may be given up for its strays
   (+RO-CLASS-STRAYS+) before the class is turned off for good: each costs
   about a microsecond and decides nothing, which a test of a short string
   past ASCII would pay every time ([A-Z]{3}\\d over CJK text, 6 -> 7 us).")

(defun %ro-find-class (class input from end strays)
  "(values index strays): the first index in [FROM, END) of INPUT at which a
   character of CLASS (%RO-CLASS-READY) stands, or NIL: the characters
   outside it passed sixteen at a time (%SKIP-CHARS). Where the class has
   members past ASCII the passing stops at every character there, and one
   that is no member is counted in STRAYS, handed back for the next call;
   past +RO-CLASS-STRAYS+ of them the index is :STRAYS, and the caller
   gives the search up: text past ASCII is not passed this way."
  (declare (type simple-string input) (type fixnum from end strays))
  (let ((skip (car class)) (charset (cdr class)))
    (loop
      (let ((i (%skip-chars skip input from end)))
        (declare (type fixnum i))
        (when (>= i end) (return (values nil strays)))
        (let ((code (char-code (schar input i))))
          (when (or (< code 128) (charset-member-p charset code))
            (return (values i strays))))
        (when (> (incf strays) +ro-class-strays+) (return (values :strays strays)))
        (setf from (1+ i))))))

(defun %ro-find-class-octets (class buffer from end strays)
  "%RO-FIND-CLASS over UTF-8 octets, (values index strays), the index that
   of the member's first octet. An octet past ASCII the passing stops at
   begins a sequence (the passing began at one, and goes on from the end of
   each): it is decoded and asked, ill-formed octets as the decoder reads
   them (%UTF8-CHAR-AT), and the passing goes on from the decoder's width."
  (declare (type (simple-array (unsigned-byte 8) (*)) buffer) (type fixnum from end strays))
  (let ((skip (car class)) (charset (cdr class)))
    (loop
      (let ((i (%skip-octets skip buffer from end)))
        (declare (type fixnum i))
        (when (>= i end) (return (values nil strays)))
        (let ((b (aref buffer i)))
          (when (< b 128) (return (values i strays)))
          (multiple-value-bind (ch width) (%utf8-char-at buffer i end)
            (declare (type fixnum width))
            (when (charset-member-p charset (char-code ch))
              (return (values i strays)))
            (when (> (incf strays) +ro-class-strays+) (return (values :strays strays)))
            (setf from (+ i width))))))))

(defconstant +ro-probe+ 256
  "Occurrences a literal the prefix may hold is tried at before its probe
   decides (%RO-PROBE).")

(defconstant +ro-occurrence+ 8
  "What trying one occurrence costs beside the characters it reads, in
   characters of stepping: the search for it, a start state, two calls.")

(defun %ro-probe (ri gap read)
  "Count one occurrence of RI's literal, GAP characters after the last
   place looked, that cost READ characters of reading to try. Once
   +RO-PROBE+ of them have been tried, RI is OFF unless the characters
   they let the search pass were twice what trying them cost: stepping
   through GAP characters is the alternative, and at less than that the
   margin is not worth a regex's two ways of answering. The x of
   [a-z]+ \\d+x over prose comes every 48 characters and dies at once
   (48 against 9), and stays; the second space of (fox|dog) \\d+ [A-Z]
   comes every 5 (5 against 9), and goes."
  (declare (type fixnum gap read))
  (let ((seen (ri-seen ri)))
    (when (< seen +ro-probe+)
      (setf (ri-seen ri) (1+ seen))
      (incf (ri-gaps ri) gap)
      (incf (ri-work ri) (+ read +ro-occurrence+))
      (when (and (= (1+ seen) +ro-probe+)
                 (< (ri-gaps ri) (* 2 (ri-work ri))))
        (setf (ri-off ri) t)))))

(defun %ri-other-usable-p (ri)
  "Whether a test for a match may start from RI's literal by
   %REVERSE-OTHER-MATCH-P: not turned off, and its PREFIX plain (decided on
   first asking and remembered; a race decides it twice, alike)."
  (and (not (ri-off ri))
       (let ((plain (ri-plain ri)))
         (when (eq plain :unknown)
           (setf plain (and (every #'%ri-plain-p (ri-prefix ri)) t)
                 (ri-plain ri) plain))
         plain)))

(defun %reverse-other-match-p (ri fwd input start end)
  "(values match-p decided-p): whether the pattern matches anywhere in
   INPUT[START, END), asked of the occurrences of RI's literal, which the
   prefix before it MAY hold (%AST-REVERSE-OTHER). FWD is the pattern's
   forward search DFA.

   Every match is PREFIX · LITERAL · REST, so every match has an occurrence
   of the literal with PREFIX matching up to it. At each occurrence in
   turn PREFIX is read backwards from it, as far as START; where that
   finds a start, the whole pattern is run forward from there, anchored,
   and a match there is a match. (From the leftmost such start, since if
   PREFIX matches from a later one and REST after the literal, it does
   from the leftmost too.) No occurrence yielding one, there is none.

   Only whether, not where: the first occurrence that yields a match need
   not be the leftmost match's, when PREFIX can hold the literal, so a
   search for a span does not start here.

   DECIDED-P is NIL, and the caller steps through the input instead, when
   the backward reading has added up to more than the input is long (each
   occurrence may read back to START, so without that bound the work could
   be the square of the length), which also turns RI off for good; or when
   the probe turns it off (%RO-PROBE)."
  (declare (type simple-string input) (type fixnum start end))
  (let* ((class (and (ri-class-pending ri)
                     ;; a class to start from, chosen now if not yet: its
                     ;; choosing gives RI its prefix, or turns it off
                     (or (%ro-class-ready ri)
                         (return-from %reverse-other-match-p (values nil nil)))))
         (rev (%ri-prefix-sd ri (sd-alphabet fwd)))
        ;; asked for at the first occurrence: it makes REV's first state,
        ;; which a search that finds no occurrence never needs (2 us of a
        ;; fresh regex's one search)
        (v0 :unset)
        (literal (ri-literal ri))
        (anchor (ri-anchor ri))
        (from start)
        (strays 0)
        (budget (- end start)))
    (declare (type fixnum from budget strays))
    (loop
      (let ((i (if class
                   (multiple-value-bind (at seen) (%ro-find-class class input from end strays)
                     (setf strays seen)
                     at)
                   (%find-literal literal input from end anchor))))
        (when (null i) (return (values nil t)))
        (when (eq i :strays)
          (when (>= (incf (ri-given-up ri)) +ro-class-give-ups+) (setf (ri-off ri) t))
          (return (values nil nil)))
        (when (eq v0 :unset) (setf v0 (%ro-first-vec rev)))
        (multiple-value-bind (s reached)
            ;; most occurrences are turned away by the character before them
            (if (and (> (the fixnum i) start)
                     (%ro-dead-before v0 rev (char-code (schar input (1- (the fixnum i))))))
                (values nil (1- (the fixnum i)))
                (%search-reverse rev input end start i))
          (let ((read (- (the fixnum i) (the fixnum reached))))
            (declare (type fixnum read))
            (when s
              (multiple-value-bind (hit stopped) (%search-forward fwd input s end nil t t)
                (when hit (return (values t t)))
                ;; and what the run forward read, which may be far past the
                ;; occurrence (a `.*` after it reads to the line's end):
                ;; uncounted, the digits of `[a-z]+ \\d+x` passed for worth
                ;; starting from, and `\\d+ [A-Z].*z` read from every capital
                ;; of a long line to its end (2026-10-15)
                (incf read (- (the fixnum stopped) (the fixnum s)))))
            (decf budget read)
            (when (< (the fixnum (ri-seen ri)) +ro-probe+)
              (%ro-probe ri (- (the fixnum i) from) read))
            (when (minusp budget) (setf (ri-off ri) t))
            (when (ri-off ri) (return (values nil nil)))))
        (setf from (1+ (the fixnum i)))))))

;;; The groups from where the literal is. When every group of the pattern
;;; holds the whole of it, or the whole prefix, or the whole rest, a match's
;;; groups follow from its span and where its literal is — and the literal is
;;; at the first of its first character at or after the start, as the prefix
;;; holds none. So the capture pass, a one-pass run from the start, is a
;;; character search instead: (\w+) (\d+) over prose spent 70 of its 178 ns a
;;; match in that run (2026-10-09). This holds whether or not the search came
;;; from the literal (R06's probe turns that off), only on the prefix.

(defun %literal-groups (compiled input s e)
  "The numbered groups vector of the match INPUT[S, E) when they follow from
   where its literal is (above), else NIL."
  (declare (type simple-string input) (type fixnum s e))
  (let ((ri (compiled-thompson-regex-reverse-inner compiled)))
    (when (and ri *literal-groups-enabled* (ri-plan ri))
      (let* ((literal (ri-literal ri))
             (c (schar literal 0))
             (i (cond ((%ri-prefix-free-p ri) (%find-char (char-code c) input s e))
                      ;; the last C: the suffix is a few characters, read back
                      ((%ri-suffix-free-p ri)
                       (loop for j of-type fixnum from (1- e) downto s
                             when (char= (schar input j) c) return j)))))
        (when i
          (let ((groups (make-array (1+ (ri-group-count ri)) :initial-element nil)))
            (dolist (k (ri-outer-groups ri))
              (setf (svref groups k) (cons s e)))
            (let ((k (ri-prefix-group ri)))
              (when k (setf (svref groups k) (cons s i))))
            (let ((k (ri-suffix-group ri)))
              (when k (setf (svref groups k) (cons (+ (the fixnum i) (length literal)) e))))
            groups))))))

(defun %search-dfas (compiled)
  "(values forward reverse) for COMPILED, built on first use, or NIL when
   it is not eligible, is anchored (a delegated run is made so after
   compile) or has given up."
  (when (and *search-dfa-enabled* (not (compiled-thompson-regex-anchored compiled))
             ;; machinery a regex must earn (thompson.lisp, warm-up)
             (compiled-thompson-regex-warm compiled))
    (let ((pair (compiled-thompson-regex-search compiled))
          (thunk (compiled-thompson-regex-search-thunk compiled)))
      (cond (pair (if (or (sd-off (car pair)) (sd-off (cdr pair)))
                      nil
                      (values (car pair) (cdr pair))))
            ((null thunk) nil)
            (t
             (let* ((forward (compiled-thompson-regex-program compiled))
                    (reverse (funcall thunk))
                    (multiline (compiled-thompson-regex-multiline compiled))
                    (fresh (cons (make-search-dfa :program forward :mode :first
                                                  :alphabet (program-alphabet forward)
                                                  :context (tp-context-asserts forward)
                                                  :multiline multiline)
                                 (make-search-dfa :program reverse :mode :longest
                                                  :alphabet (program-alphabet reverse)
                                                  :context (tp-context-asserts reverse)
                                                  :multiline multiline)))
                    (won (or (host:compare-and-swap (compiled-thompson-regex-search compiled)
                                                    nil fresh)
                             fresh)))
               (values (car won) (cdr won))))))))

(defun search-dfa-match-p (compiled input start end)
  "(values match-p handled-p): handled-p NIL when the DFAs cannot answer."
  (multiple-value-bind (fwd rev) (%search-dfas compiled)
    (declare (ignore rev))
    (let ((ri (and fwd (compiled-thompson-regex-reverse-inner compiled))))
      (when (and ri (%ri-ready-p ri))
        (multiple-value-bind (s e how) (%reverse-inner-span ri fwd input start end)
          (declare (ignore e))
          (if (eq how :from)
              ;; given up for its reading: the forward search from S, before
              ;; which no match starts, answers
              (setf start s)
              (return-from search-dfa-match-p (values (and s t) t))))))
    ;; else from another literal of the pattern, which its prefix may hold:
    ;; enough to say whether, which is all that is asked here
    (when (and fwd *reverse-inner-enabled*)
      (flet ((try (ri)
               (when (and ri (%ri-other-usable-p ri))
                 (multiple-value-bind (hit decided) (%reverse-other-match-p ri fwd input start end)
                   (when decided
                     (return-from search-dfa-match-p (values hit t)))))))
        ;; the rarest-looking of the later literals, then the first: here
        ;; its prefix can hold it, or its probe has turned it off (free
        ;; of it and on, it answered above), and off it is not tried
        ;; and before either, a class that looks rarer than any literal
        (when *reverse-class-enabled*
          (try (compiled-thompson-regex-reverse-class compiled)))
        (try (compiled-thompson-regex-reverse-other compiled))
        (try (compiled-thompson-regex-reverse-inner compiled))))
    (if fwd
        (values (and (%search-forward fwd input start end
                                      (compiled-thompson-regex-prefilter compiled) t)
                     t)
                t)
        (values nil nil))))

(defmacro %forward-octets-walk (span)
  "The body of the forward search over UTF-8 octets, written once for the
   two functions that are it: %SEARCH-FORWARD-OCTETS (SPAN NIL), which
   answers at the first match's end, and %SEARCH-FORWARD-OCTETS-SPAN (SPAN
   T), which walks on to the leftmost-first match's own end, as
   %SEARCH-FORWARD does with and without FIRST-ONLY. A macro, not a flag
   asked in the loop: the test for a match is asked of every facet and
   every text run, and pays for nothing the span search needs. It reads the
   function's SD, BUFFER, START, END, ANCHORED and PREV.

   Where it ends with no match in hand, or at END, a third value is how far
   it read: for a caller that runs it from many places and counts the cost
   (%REVERSE-OTHER-MATCH-P-OCTETS, %REVERSE-INNER-SPAN-OCTETS)."
  `(let ((v (sds-vec (if anchored
                         (%sd-anchored-initial sd prev)
                         (%sd-initial sd prev)))))
     (if (null v)
         (values nil nil)
         (let* ((alphabet (sd-alphabet sd))
                (ascii (alpha-ascii alphabet))
                (nc (alpha-count alphabet))
                (context (sd-context sd))
                (i start)
                ,@(and span '((last-end nil)))
                ;; where the walk stops stepping to be looked at (below), or
                ;; END if that is nearer: the one bound the loop tests a step
                (stop (if *octet-skip-enabled*
                          (min end (+ start (sd-look-first sd)))
                          end))
                ;; the state the last look found, and the octets from a look
                ;; to the next
                (seen nil)
                (gap +octet-skip-near+)
                ;; the state whose skip last paid (%SKIP-KEPT)
                (home nil))
           ;; unchecked: END is within BUFFER (the caller checks), a class is
           ;; below NC, and a VEC holds NC + 4
           (declare (type simple-vector v) (type alphabet alphabet)
                    (type (simple-array fixnum (*)) ascii) (type fixnum nc i stop gap)
                    (optimize speed (safety 0)))
           (loop
             (when (>= i stop)
               ;; Before END, a look at the walk. Found in the state the last
               ;; look found, it is taken to be looping there, and the octets
               ;; that leave that state where it is, accepting nothing (its
               ;; OCTET-SKIP, made on the first such look and kept in V), are
               ;; passed sixteen at a time, not stepped through
               ;; (%SKIP-OCTETS). A skip that passes +OCTET-SKIP-PAYS+ octets
               ;; brings the next look near; one that does not puts it twice
               ;; as far off. So text a state idles through is passed, and
               ;; text it does not is looked at ever less. What is kept
               ;; from one look to the next, and from one search of this
               ;; DFA to the next, is %SKIP-KEPT's to say. No match ends
               ;; among octets passed so, so a match in hand stands.
               ;;
               ;; (The look is not taken at END: a value shorter than the
               ;; first look's distance, an XSD facet's, gets none at all.)
               (when (< i end)
                 (when (or (eq v seen) (eq v home))
                   (let* ((skip (or (svref v (+ nc 3))
                                    (%publish (svref v (+ nc 3))
                                              (%octet-skip-for sd (svref v nc)))))
                          (j (%skip-octets skip buffer i end)))
                     (declare (type fixnum j))
                     (%skip-kept sd (- j i) v gap home)
                     (setf i j)))
                 ;; the state this look found, skipped from or not (see
                 ;; %SEARCH-FORWARD, whose looks these are)
                 (setf seen v
                       stop (min end (+ i gap))))
               (when (>= i end)
                 (return ,(if span
                              '(values (if (sds-accept-real (svref v nc)) end last-end) t end)
                              '(values (and (sds-accept-real (svref v nc)) t) t end)))))
             (let ((b (aref buffer i)) (width 1) (ch nil) (k 0))
               (declare (type (unsigned-byte 8) b) (type fixnum width k))
               (if (< b 128)
                   (setf k (aref ascii b))
                   ;; the character the decoder reads, ill-formed octets too
                   (multiple-value-bind (c w) (%utf8-char-at buffer i end)
                     (setf ch c width w k (char-class-id alphabet c))))
               (let ((next (svref v k)) (accepted nil))
                 (if next
                     (setf accepted (if context
                                        (svref (the simple-vector (svref v (+ nc 2))) k)
                                        (svref v (+ nc 1))))
                     (multiple-value-bind (nx acc) (%sd-step-slow sd (svref v nc) (or ch (code-char b)))
                       (setf next (if (eq nx :dead) :dead (sds-vec nx)) accepted acc)))
                 ;; a match ends before this character: the answer, or the
                 ;; match in hand, which a later end of it replaces
                 (when accepted ,(if span '(setf last-end i) '(return (values t t))))
                 (when (eq next :dead) (return (values ,(if span 'last-end nil) t i)))
                 (unless next (return (values nil nil)))
                 (setf v next)
                 (incf i width))))))))

(defun %search-forward-octets (sd buffer start end &optional anchored (prev :start))
  "(values match-p handled-p): whether the pattern matches anywhere in the
   UTF-8 octets BUFFER[START, END), by %SEARCH-FORWARD's vector loop with
   FIRST-ONLY, over the octets where they lie: an octet under 128 classed
   by the ASCII table, a longer sequence decoded by %UTF8-CHAR-AT. START is
   the value's beginning, so the pass begins as at position 0. HANDLED-P is
   NIL, for the caller to decode into its scratch string, when a state has
   no vector or a sequence runs past END.

   ANCHORED: only a match that starts at START, which is then a place in
   the value and not its beginning, and PREV the kind of what stands before
   it (%SD-PREV's: :START, :ANY, or the character's kind for a pattern with
   context). The test from a literal runs the pattern so from a start it
   found (%REVERSE-OTHER-MATCH-P-OCTETS).

   Where the walk loops in one state, the octets that keep it there are
   passed without a step (the look at the loop's head; simd-skip.lisp)."
  (declare (type search-dfa sd) (type (simple-array (unsigned-byte 8) (*)) buffer)
           (type fixnum start end))
  (%forward-octets-walk nil))

(defun %search-forward-octets-span (sd buffer start end &optional anchored (prev :start))
  "(values match-end handled-p): the end, an index into BUFFER, of the
   leftmost-first match in the UTF-8 octets BUFFER[START, END), or NIL: the
   same walk as %SEARCH-FORWARD-OCTETS, gone on past the first place a match
   ends to the last the match in hand can end at, as %SEARCH-FORWARD
   without FIRST-ONLY. START is where the search begins and PREV the kind of
   what stands before it (:START where it is the value's beginning);
   ANCHORED, only a match that starts there."
  (declare (type search-dfa sd) (type (simple-array (unsigned-byte 8) (*)) buffer)
           (type fixnum start end))
  (%forward-octets-walk t))

(defun %utf8-char-before (buffer i floor)
  "(values character start): the character whose UTF-8 encoding ends just
   before BUFFER[I], and where it starts, read backwards and not from below
   FLOOR. NIL when the octets before I are not one whole sequence: no lead
   octet within four, or one whose length is not the distance. A buffer
   read forwards is cut into sequences by its lead octets alone
   (%UTF8-CHAR-AT), so only where the two readings must agree is a
   character answered here; anything else is left to the forward reading."
  (declare (type (simple-array (unsigned-byte 8) (*)) buffer) (type fixnum i floor)
           (optimize speed))
  (when (> i floor)
    (let ((j (1- i)))
      (declare (type fixnum j))
      (if (< (aref buffer j) #x80)
          (values (code-char (aref buffer j)) j)
          (progn
            ;; back over continuation octets, three at most, to the lead
            (loop while (and (> j floor)
                             (= (logand (aref buffer j) #xC0) #x80)
                             (< (- i j) 4))
                  do (decf j))
            ;; a WELL-FORMED sequence only, whole before I: the decoder reads
            ;; it so whatever follows, and from its lead, which is where a
            ;; forward reading stands. Ill-formed octets, whose reading may
            ;; hang on what follows them, are left to the forward reading.
            (let ((lead (aref buffer j)))
              (when (= (- i j) (cond ((< lead #xC0) 0) ((< lead #xE0) 2) ((< lead #xF0) 3) (t 4)))
                (multiple-value-bind (char width) (%utf8-char-at buffer j i)
                  (when (= width (- i j))
                    (values char j))))))))))

(defun %search-reverse-octets (sd buffer floor e)
  "A place at or after FLOOR from which SD's pattern matches the UTF-8
   octets BUFFER[.., E) exactly, or NIL: (values s reached handled-p). SD
   is the reversed pattern's machine, read from E leftwards a character at
   a time: an octet under 128 by the ASCII table, a longer sequence found
   by its lead octet (%UTF8-CHAR-BEFORE). FLOOR is the value's beginning.
   REACHED is how far left it read.

   The FIRST such place met, which is the rightmost: a test for a match
   wants any (%REVERSE-OTHER-MATCH-P-OCTETS), and reading on to the
   leftmost, as %SEARCH-REVERSE does for a search that must report it, is
   reading for nothing.

   HANDLED-P is NIL, and nothing is said, when SD reads context or has no
   state vectors, or the octets before a position are not one whole
   sequence: the caller's forward reading answers then."
  (declare (type search-dfa sd) (type (simple-array (unsigned-byte 8) (*)) buffer)
           (type fixnum floor e))
  (let ((v (and (not (sd-context sd))
                (sds-vec (%sd-initial sd :any)))))
    (if (null v)
        (values nil e nil)
        (let* ((alphabet (sd-alphabet sd))
               (ascii (alpha-ascii alphabet))
               (nc (alpha-count alphabet))
               (i e))
          ;; unchecked: FLOOR and E are within BUFFER (the caller checks), a
          ;; class is below NC, and a VEC holds NC + 4
          (declare (type simple-vector v) (type alphabet alphabet)
                   (type (simple-array fixnum (*)) ascii) (type fixnum nc i)
                   (optimize speed (safety 0)))
          (loop
            (when (= i floor)
              (return (values (and (sds-accept-real (svref v nc)) i) i t)))
            ;; with no context, whether a match starts here is the state's
            ;; to say, before the character behind it is read
            (when (svref v (+ nc 1)) (return (values i i t)))
            (let ((b (aref buffer (1- i))) (j (1- i)) (ch nil) (k 0))
              (declare (type (unsigned-byte 8) b) (type fixnum j k))
              (if (< b 128)
                  (setf k (aref ascii b))
                  (multiple-value-bind (char at) (%utf8-char-before buffer i floor)
                    (when (null char) (return (values nil i nil)))
                    (setf ch char j at k (char-class-id alphabet char))))
              (let ((next (or (svref v k)
                              (let ((nx (%sd-step-slow sd (svref v nc) (or ch (code-char b)))))
                                (if (eq nx :dead) :dead (sds-vec nx))))))
                (when (eq next :dead) (return (values nil j t)))
                (unless next (return (values nil i nil)))
                (setf v next i j))))))))

(defun %octets-prev (sd buffer i start)
  "The PREV kind a pass over UTF-8 octets begins with at BUFFER[I], as
   %SD-PREV's over a string: :START at START, the value's beginning; the
   kind of the character before I for a machine that reads context; else
   :ANY. NIL when that character is wanted and the octets before I are not
   one whole sequence."
  (declare (type search-dfa sd) (type (simple-array (unsigned-byte 8) (*)) buffer)
           (type fixnum i start))
  (cond ((= i start) :start)
        ((sd-context sd)
         (let ((before (%utf8-char-before buffer i start)))
           (and before (%context-kind before))))
        (t :any)))

(defun %search-reverse-octets-span (sd buffer start len floor e)
  "%SEARCH-REVERSE over UTF-8 octets, (values s handled-p): the leftmost S
   >= FLOOR at which the pattern matches BUFFER[S, E) exactly, SD being the
   reversed pattern's :LONGEST machine, read from E leftwards a character at
   a time (%UTF8-CHAR-BEFORE). START is the value's beginning and LEN its
   end, where the original `^` and `$` hold; FLOOR, at or after START, is
   where the search began, before which no match may start, though what
   stands before it is still read for a machine with context.

   HANDLED-P is NIL when a state has no vector, or octets that should be a
   character are not one whole sequence: the caller decodes then."
  (declare (type search-dfa sd) (type (simple-array (unsigned-byte 8) (*)) buffer)
           (type fixnum start len floor e))
  (let* ((context (sd-context sd))
         (v (sds-vec
             (%sd-initial sd (cond ((= e len) :start)
                                   ((not context) :any)
                                   ;; the character the match ends before, as
                                   ;; the decoder reads it
                                   (t (%context-kind (%utf8-char-at buffer e len))))))))
    (if (null v)
        (values nil nil)
        (let* ((alphabet (sd-alphabet sd))
               (ascii (alpha-ascii alphabet))
               (nc (alpha-count alphabet))
               (i e)
               (best nil))
          ;; unchecked: START, FLOOR and E are within BUFFER (the caller
          ;; checks), a class is below NC, and a VEC holds NC + 4
          (declare (type simple-vector v) (type alphabet alphabet)
                   (type (simple-array fixnum (*)) ascii) (type fixnum nc i)
                   (optimize speed (safety 0)))
          (loop
            (when (= i start)
              (return (values (if (sds-accept-real (svref v nc)) i best) t)))
            (let ((b (aref buffer (1- i))) (j (1- i)) (ch nil) (k 0))
              (declare (type (unsigned-byte 8) b) (type fixnum j k))
              (if (< b 128)
                  (setf k (aref ascii b))
                  (multiple-value-bind (char at) (%utf8-char-before buffer i start)
                    (when (null char) (return (values nil nil)))
                    (setf ch char j at k (char-class-id alphabet char))))
              (let ((next (svref v k)) (accepted nil))
                (if next
                    (setf accepted (if context
                                       (svref (the simple-vector (svref v (+ nc 2))) k)
                                       (svref v (+ nc 1))))
                    (multiple-value-bind (nx acc) (%sd-step-slow sd (svref v nc) (or ch (code-char b)))
                      (setf next (if (eq nx :dead) :dead (sds-vec nx)) accepted acc)))
                (when accepted (setf best i))
                (when (= i floor) (return (values best t)))
                (when (eq next :dead) (return (values best t)))
                (unless next (return (values nil nil)))
                (setf v next i j))))))))

(defun %ri-octets (ri)
  "(values needle anchor): RI's literal as UTF-8 octets, and the offset among
   them of its rarest character's first octet, made once (two threads may
   both make them: equal, either kept)."
  (let ((made (or (ri-octets ri)
                  (let* ((literal (ri-literal ri))
                         (fresh (cons (host:string-to-octets literal :external-format :utf-8)
                                      (length (host:string-to-octets literal :external-format :utf-8
                                                                             :end (ri-anchor ri))))))
                    (%publish (ri-octets ri) fresh)
                    fresh))))
    (values (car made) (cdr made))))

(defun %find-octets-by (needle buffer start end anchor)
  "%FIND-OCTETS, the octet at ANCHOR of NEEDLE the one sought by %FIND-OCTET
   and the rest compared where one is found: as %FIND-LITERAL seeks a
   literal by its rarest character. START and END are within BUFFER, the
   caller's to have asked."
  (declare (type (simple-array (unsigned-byte 8) (*)) needle buffer)
           (type fixnum start end anchor) (optimize speed))
  (let* ((n (length needle))
         (octet (aref needle anchor))
         ;; the anchor octet of a start that fits is in [AT, STOP)
         (at (+ start anchor))
         (stop (- end (- n anchor 1))))
    (declare (type fixnum n at stop))
    (loop
      (let ((j (and (< at stop) (%find-octet octet buffer at stop))))
        (when (null j) (return nil))
        (let ((s (- (the fixnum j) anchor)))
          (declare (type fixnum s))
          (when (loop for k of-type fixnum from 0 below n
                      always (= (aref buffer (+ s k)) (aref needle k)))
            (return s)))
        (setf at (1+ (the fixnum j)))))))

(defun %reverse-other-match-p-octets (ri fwd buffer start end)
  "%REVERSE-OTHER-MATCH-P over UTF-8 octets, (values match-p decided-p):
   whether the pattern matches anywhere in BUFFER[START, END), asked of the
   occurrences of RI's literal's octets. At each, RI's prefix is read
   backwards from it (%SEARCH-REVERSE-OCTETS) and, where that finds a start,
   the pattern run forward from there, anchored (%SEARCH-FORWARD-OCTETS).
   The reading is counted and the literal probed as there.

   DECIDED-P is also NIL, and RI left as it is, where either reading hands
   the octets back (a state with no vector, octets that are not whole
   sequences): the caller's forward search answers, or hands them back in
   its turn."
  (declare (type (simple-array (unsigned-byte 8) (*)) buffer) (type fixnum start end))
  ;; a literal holding U+FFFD stands where ill-formed octets do too, which a
  ;; search for its octets does not find: the forward search's to answer
  (unless (or (ri-class-pending ri) (%octet-safe-literal-p (ri-literal ri)))
    (return-from %reverse-other-match-p-octets (values nil nil)))
  (let* ((class (and (ri-class-pending ri)
                     (or (%ro-class-ready ri)
                         (return-from %reverse-other-match-p-octets (values nil nil)))))
         (rev (%ri-prefix-sd ri (sd-alphabet fwd)))
        (v0 :unset)
        (from start)
        (strays 0)
        (budget (- end start)))
    (declare (type fixnum from budget strays))
    (multiple-value-bind (needle anchor) (if class (values nil 0) (%ri-octets ri))
      (loop
        (let ((i (if class
                     (multiple-value-bind (at seen) (%ro-find-class-octets class buffer from end strays)
                       (setf strays seen)
                       at)
                     (%find-octets-by needle buffer from end anchor))))
          (when (null i) (return (values nil t)))
          (when (eq i :strays)
            (when (>= (incf (ri-given-up ri)) +ro-class-give-ups+) (setf (ri-off ri) t))
            (return (values nil nil)))
          (when (eq v0 :unset) (setf v0 (%ro-first-vec rev)))
          (multiple-value-bind (s reached handled)
              ;; most occurrences are turned away by the octet before them
              (if (and (> (the fixnum i) start)
                       (%ro-dead-before v0 rev (aref buffer (1- (the fixnum i)))))
                  (values nil (1- (the fixnum i)) t)
                  (%search-reverse-octets rev buffer start i))
            (unless handled (return (values nil nil)))
            (let ((read (- (the fixnum i) (the fixnum reached))))
              (declare (type fixnum read))
              (when s
                (multiple-value-bind (hit handled stopped)
                    (%search-forward-octets
                     fwd buffer s end t
                     (cond ((= (the fixnum s) start) :start)
                           ((sd-context fwd)
                            (let ((before (%utf8-char-before buffer s start)))
                              (if before (%context-kind before) (return (values nil nil)))))
                           (t :any)))
                  (unless handled (return (values nil nil)))
                  (when hit (return (values t t)))
                  ;; and what the run forward read (%REVERSE-OTHER-MATCH-P)
                  (incf read (- (the fixnum stopped) (the fixnum s)))))
              (decf budget read)
              (when (< (the fixnum (ri-seen ri)) +ro-probe+)
                (%ro-probe ri (- (the fixnum i) from) read))
              (when (minusp budget) (setf (ri-off ri) t))
              (when (ri-off ri) (return (values nil nil)))))
          ;; past the occurrence: a class's is a whole character, and the
          ;; next search for one must begin at a sequence's first octet
          (setf from (if class
                         (+ (the fixnum i)
                            (the fixnum (nth-value 1 (%utf8-char-at buffer i end))))
                         (1+ (the fixnum i)))))))))

(defun %octet-literals (cr)
  "The literals every match of CR holds (its prefilter's prefix and inner
   literal), each as its UTF-8 octets, made once: a list, empty with no
   prefilter. Two threads may both make it: equal lists, either kept."
  (let ((made (compiled-thompson-regex-octet-literals cr)))
    (if (listp made)
        made
        (let* ((prefilter (compiled-thompson-regex-prefilter cr))
               (octets (and prefilter
                            (loop for literal in (list (pf-prefix prefilter) (pf-inner prefilter))
                                  ;; not one holding U+FFFD, which ill-formed
                                  ;; octets read as too (%OCTET-SAFE-LITERAL-P)
                                  when (and literal (%octet-safe-literal-p literal))
                                    collect (host:string-to-octets literal :external-format :utf-8)))))
          (%publish (compiled-thompson-regex-octet-literals cr) octets)
          octets))))

(defun %search-octets-from-literals (cr fwd buffer start end)
  "%MATCH-P-OCTETS' last resort, (values match-p handled-p): from a literal
   of the pattern where one serves, as SEARCH-DFA-MATCH-P over a string
   (the rarest-looking after the first, then the first), and the forward
   search DFA where none decides. A function of its own: written into
   %MATCH-P-OCTETS it cost every call there 2 ns, a facet's 19 among them,
   which never come this far (2026-10-10)."
  (declare (type (simple-array (unsigned-byte 8) (*)) buffer) (type fixnum start end))
  (when *reverse-inner-enabled*
    (flet ((try (ri)
             (when (and ri (%ri-other-usable-p ri))
               (multiple-value-bind (hit decided)
                   (%reverse-other-match-p-octets ri fwd buffer start end)
                 (when decided
                   (return-from %search-octets-from-literals (values hit t)))))))
      (when *reverse-class-enabled*
        (try (compiled-thompson-regex-reverse-class cr)))
      (try (compiled-thompson-regex-reverse-other cr))
      (try (compiled-thompson-regex-reverse-inner cr))))
  (%search-forward-octets fwd buffer start end))

(defun %reverse-inner-span-octets (ri fwd buffer start end from)
  "%REVERSE-INNER-SPAN over UTF-8 octets, (values match-start match-end
   handled-p): the leftmost-first match that starts at or after FROM in the
   value BUFFER[START, END), found from RI's literal, whose prefix cannot
   hold it (the caller asks %RI-READY-P). At each occurrence of the
   literal's octets the prefix is read backwards for its leftmost start
   (not past the last occurrence, where it dies) and the pattern run
   forward from there, anchored, for the match's end.
   HANDLED-P NIL hands the octets back, as the readings do. And :FROM, with
   the first value a FROM to go on from by the plain search, where the
   reading has passed the range's length, as %REVERSE-INNER-SPAN gives up."
  (declare (type (simple-array (unsigned-byte 8) (*)) buffer) (type fixnum start end from))
  ;; a literal holding U+FFFD stands where ill-formed octets do too, which a
  ;; search for its octets does not find: the decoder's to answer
  (unless (%octet-safe-literal-p (ri-literal ri))
    (return-from %reverse-inner-span-octets (values nil nil nil)))
  (let ((rev (%ri-prefix-sd ri (sd-alphabet fwd)))
        (floor from)
        (budget (- end from))
        ;; what trying the occurrence in hand read forward
        (read 0))
    (declare (type fixnum floor budget read))
    (multiple-value-bind (needle anchor) (%ri-octets ri)
      (loop
        (let ((i (%find-octets-by needle buffer floor end anchor)))
          (when (null i) (return (values nil nil t)))
          (setf read 0)
          ;; (the readings backwards are not counted: each stops at the
          ;; last occurrence's place, so together they read the range once)
          (multiple-value-bind (s handled)
              (%search-reverse-octets-span rev buffer start end floor i)
            (unless handled (return (values nil nil nil)))
            (when s
              (let ((prev (%octets-prev fwd buffer s start)))
                (when (null prev) (return (values nil nil nil)))
                (multiple-value-bind (e handled stopped)
                    (%search-forward-octets-span fwd buffer s end t prev)
                  (unless handled (return (values nil nil nil)))
                  (when e (return (values s e t)))
                  (when stopped (setf read (- (the fixnum stopped) (the fixnum s))))))))
          ;; counted, and the probe told, as %REVERSE-INNER-SPAN does
          (decf budget read)
          (%ro-probe ri (- (the fixnum i) floor) read)
          ;; the octet after the occurrence's first: inside its first
          ;; character where that is a longer sequence, which is no place
          ;; an occurrence or a reading stops at, and need not be. A later
          ;; reading dies at that character, which the prefix cannot hold
          (setf floor (1+ (the fixnum i)))
          (when (minusp budget)
            (setf (ri-off ri) t)
            ;; on from the next character's first octet, before which no
            ;; match starts: past the occurrence's first character, as the
            ;; decoder reads it (a continuation octet after it is a
            ;; character of its own, U+FFFD)
            (return (values (+ (the fixnum i)
                               (the fixnum (nth-value 1 (%utf8-char-at buffer i end))))
                            nil :from))))))))

(defconstant +start-skip-probe+ 64
  "Skips at a span search's start that a DFA tries before their probe
   decides (%SPAN-START-SKIP).")

(defun %span-start-skip (sd buffer from end prev)
  "Where a span search of BUFFER[FROM, END) by SD may as well begin: past
   the octets its first state idles on, when it begins with nothing under
   way, as each of a scan's searches does after the first. They are passed
   at once (%SKIP-OCTETS), not after the walk's first look sixteen octets
   in; the walk begins at the place returned in the state it would have
   reached there, which is the one it starts in, so PREV serves it still.

   Not at the value's beginning (PREV :START), whose state no octet leaves
   where it is. And not once SD's first +START-SKIP-PROBE+ tries have shown
   that fewer than half pass sixteen octets: a scan whose matches are a
   word apart. A probe of its own, not the DFA's LOOK-FIRST: put off by one
   of these, that stayed off for every search too short to reach a look,
   and the digits of prose, 49 octets apart, took 203 us where they had
   taken 136. And a function of its own, not part of the walk: written
   there, a log's lines, which it does not serve, took 8% longer for
   carrying it (2026-10-11)."
  (declare (type search-dfa sd) (type (simple-array (unsigned-byte 8) (*)) buffer)
           (type fixnum from end))
  (if (or (sd-start-off sd) (eq prev :start) (>= from end) (not *octet-skip-enabled*))
      from
      (let* ((state (%sd-initial sd prev))
             (v (sds-vec state)))
        ;; (a forward search's first state always has nothing under way)
        (if (null v)
            from
            (let* ((slot (1- (length (the simple-vector v))))
                   (skip (or (svref v slot)
                             (%publish (svref v slot) (%octet-skip-for sd state))))
                   (j (%skip-octets skip buffer from end))
                   (tries (sd-start-tries sd)))
              (declare (type fixnum j tries))
              (when (< tries +start-skip-probe+)
                (setf (sd-start-tries sd) (1+ tries))
                (when (>= (- j from) (* 2 +octet-skip-pays+)) (incf (sd-start-pays sd)))
                (when (and (= (1+ tries) +start-skip-probe+)
                           (< (* 2 (sd-start-pays sd)) +start-skip-probe+))
                  (setf (sd-start-off sd) t)))
              j)))))

(defun search-dfa-span-octets (compiled buffer start end from)
  "SEARCH-DFA-SPAN over UTF-8 octets, (values match-start match-end
   handled-p), the two as indexes into BUFFER: the leftmost-first match
   that starts at or after FROM in the value BUFFER[START, END), read where
   the octets lie. From the pattern's first literal where it serves
   (%REVERSE-INNER-SPAN-OCTETS); else the forward search DFA for the
   match's end and the reversed pattern's, read backwards from there, for
   its start. HANDLED-P is NIL when the DFAs cannot answer or hand the
   octets back; the caller decodes then."
  (declare (type (simple-array (unsigned-byte 8) (*)) buffer) (type fixnum start end from))
  (multiple-value-bind (fwd rev) (%search-dfas compiled)
    (if (null fwd)
        (values nil nil nil)
        (let ((ri (compiled-thompson-regex-reverse-inner compiled)))
          (if (and ri (%ri-ready-p ri)
                   ;; and where it gives up for its reading, on by the
                   ;; plain search from where it stopped
                   (multiple-value-bind (s e how) (%reverse-inner-span-octets ri fwd buffer start end from)
                     (if (eq how :from)
                         (progn (setf from s) nil)
                         (return-from search-dfa-span-octets (values s e how)))))
              nil
              (let ((prev (%octets-prev fwd buffer from start)))
                (if (null prev)
                    (values nil nil nil)
                    (multiple-value-bind (e handled)
                        (%search-forward-octets-span
                         fwd buffer (%span-start-skip fwd buffer from end prev) end nil prev)
                      (cond ((not handled) (values nil nil nil))
                            ((null e) (values nil nil t))
                            (t (multiple-value-bind (s handled)
                                   (%search-reverse-octets-span rev buffer start end from e)
                                 ;; a match ends at E, so one starts at or
                                 ;; after FROM: none found is the readings
                                 ;; disagreeing, and the decoder's to settle
                                 (if (and handled s)
                                     (values s e t)
                                     (values nil nil nil)))))))))))))

(defun %scan-range-decoded (cr buffer start end from)
  "XPATH-REGEX-SCAN-RANGE's answer for what cannot be read where it lies,
   (values match-start match-end) as indexes into BUFFER, or NIL: the octets
   BUFFER[START, END) decoded into CR's scratch string, as the range entry's
   are (%MATCH-RANGE-DECODED), the first match at or after FROM found there
   as a string's is (THOMPSON-RUN), and its two places counted back to
   octets by the decoder's widths (%UTF8-OCTET-AFTER), ill-formed octets
   too."
  (declare (type fixnum start end from))
  (let* ((scratch (%borrow-scratch cr (- end start)))
         (count (%decode-utf8-into buffer start end scratch))
         ;; the characters before FROM
         (char-from (%utf8-char-count buffer start from end)))
    (multiple-value-bind (ms me) (thompson-run cr scratch char-from count)
      ;; returned after the last read of it (see %MATCH-RANGE-DECODED)
      (%return-scratch cr scratch)
      (when ms
        ;; the octet MS characters in, and on from there to ME
        (let ((s (%utf8-octet-after buffer start end ms)))
          (values s (%utf8-octet-after buffer s end (- (the fixnum me) (the fixnum ms)))))))))

(defun %scan-range-octets (cr buffer start end from)
  "(values match-start match-end handled-p): the first match of CR at or
   after FROM in the value BUFFER[START, END), read where the octets lie,
   for a range the caller has checked. A pattern that is one class repeated
   by its own loop (%CLASS-RUN-SPAN-OCTETS), as over a string; else a warm
   regex by its search DFAs (SEARCH-DFA-SPAN-OCTETS). HANDLED-P NIL: not a
   simple octet vector, the octet path off, neither route, or a route that
   hands the octets back."
  (declare (type fixnum start end from))
  (if (not (and *octet-match-enabled*
                (typep buffer '(simple-array (unsigned-byte 8) (*)))))
      (values nil nil nil)
      (let* ((run (compiled-thompson-regex-class-run cr))
             (ascii (and run *class-run-enabled*
                         (not (compiled-thompson-regex-exact cr))
                         (%class-run-ascii run))))
        (cond (ascii (%class-run-span-octets cr run ascii buffer from end))
              ((compiled-thompson-regex-warm cr)
               (search-dfa-span-octets cr buffer start end from))
              (t (values nil nil nil))))))

(defmethod xpath-regex-scan-range ((cr compiled-thompson-regex) buffer start end &key (from start))
  ;; The octets where they lie, when they can be read so (%SCAN-RANGE-OCTETS);
  ;; else by the regex's scratch string
  (if (not (and (typep start 'fixnum) (typep end 'fixnum) (typep from 'fixnum)
                (<= 0 start from end (length buffer))))
      ;; not a range of BUFFER with FROM in it: the default's to refuse
      (call-next-method)
      (multiple-value-bind (s e handled) (%scan-range-octets cr buffer start end from)
        (cond ((not handled) (%scan-range-decoded cr buffer start end from))
              (s (values s e))
              (t nil)))))

(defmethod xpath-regex-map-range (function (cr compiled-thompson-regex) buffer start end)
  ;; XPATH-REGEX-SCAN-RANGE's two routes, asked from one match to the next
  ;; here: one call for all of a range's matches, where asking that entry
  ;; for each cost about 35 ns a match before an octet was read
  (if (not (and (typep start 'fixnum) (typep end 'fixnum)
                (<= 0 start end (length buffer))))
      (call-next-method)
      (let ((function (if (functionp function) function (fdefinition function)))
            (from start)
            (count 0))
        (declare (type function function) (type fixnum from count))
        (loop
          (multiple-value-bind (s e handled) (%scan-range-octets cr buffer start end from)
            (unless handled
              (setf (values s e) (%scan-range-decoded cr buffer start end from)))
            (when (null s) (return count))
            (funcall function s e)
            (incf count)
            (setf from (if (/= (the fixnum s) (the fixnum e))
                           e
                           (%after-empty-match buffer e end)))
            (when (> from end) (return count)))))))

(defun %match-p-octets (cr buffer start end)
  "(values match-p handled-p): whether CR matches anywhere in the UTF-8
   octets BUFFER[START, END), read where they lie: no string decoded, none
   kept. Decoding first, a miss of \\w+@\\w+ over 99 KB took 62 us through
   the range entry where the same text as a string took 6.6, and making
   that string from the octets took far more than either (2026-10-10).

   A warm regex only, its DFAs' states being vectors by then:
   - the anchored DFA where it serves (%DFA-MATCH-P-OCTETS: an XSD facet);
   - a literal set by Teddy over the octets (%OCTET-SET-FIND,
     simd-literals.lisp): any of its literals' octets standing there is a
     match;
   - else, after a look for each literal every match holds
     (%OCTET-LITERALS: octets without one have no match), from the
     occurrences of one of the pattern's literals where one serves, and
     the forward search DFA where none does (%SEARCH-OCTETS-FROM-LITERALS).
   HANDLED-P NIL leaves the answer to the caller's decoded scratch string:
   the flag off, a vector not of octets, a cold regex, no search DFAs, or
   what the two loops hand back."
  (declare (type fixnum start end))
  (if (not (and *octet-match-enabled*
                (typep buffer '(simple-array (unsigned-byte 8) (*)))
                (<= 0 start end (length buffer))
                (compiled-thompson-regex-warm cr)))
      (values nil nil)
      (let ((buffer buffer))
        (declare (type (simple-array (unsigned-byte 8) (*)) buffer))
        (if (%dfa-eligible-p cr)
            (%dfa-match-p-octets cr buffer start end)
            ;; as %MATCH-P-SPAN: a literal set first, when the regex has one
            (let* ((ls (and *literal-set-enabled* (compiled-thompson-regex-literal-set cr)
                            (%literal-set-for cr)))
                   ;; none where a literal holds U+FFFD (%LS-OCTET-SET)
                   (os (and ls (%ls-octet-set ls))))
              (if os
                  (values (and (%octet-set-find os buffer start end) t) t)
                  (let ((fwd (%search-dfas cr)))
                    (cond ((null fwd) (values nil nil))
                          ((loop for needle in (%octet-literals cr)
                                 thereis (not (%find-octets needle buffer start end)))
                           (values nil t))
                          (t (%search-octets-from-literals cr fwd buffer start end))))))))))

(defmethod xpath-regex-range-matcher ((cr compiled-thompson-regex))
  "For a regex the anchored DFA serves (an XSD facet): a function that walks
   a value's ASCII octets itself, from the start state's vector, and calls
   nothing while it does. What %MATCH-P-OCTETS asks of the regex at every
   call (anchored? multiline? assertions?) is asked here once. For any
   other regex, the default: a function that calls the range entry.

   The function reads the start state from CR at each call and keeps
   nothing of the DFA: the table of states is cleared when it fills
   (%DFA-INTERN) and when the regex becomes warm, and a start state kept
   here would keep the old states alive and walk them. It asks the range
   entry whenever it has no vector to walk (a cold regex, a table just
   cleared), so the regex warms and rebuilds as it does for any caller.

   The loop makes only calls it returns the value of, which lets the
   compiler keep what the loop reads in registers; %DFA-MATCH-P-OCTETS'
   loop, with its call to %DFA-TRANSITION, reads them from the stack. So
   at an octet past 127 or a step not yet made the walk is handed on
   (%RANGE-MATCHER-REST, thompson.lisp) and not taken back.

   Through the range entry and through this, on an Apple M5 (2026-10-10):
   a date's facet 16.7 ns and 8.3; an integer's 13.5 and 5.5; an empty
   value 9.9 and 3.3; 64 digits 75 and 54; a Greek word 20.6 and 20.3.
   Rust's regex takes 10.0 for the date."
  (if (not (let ((*dfa-enabled* t)) (%dfa-eligible-p cr)))
      (call-next-method)
      (lambda (buffer start end)
        (if (not (and *octet-match-enabled*
                      *dfa-enabled*
                      (typep buffer '(simple-array (unsigned-byte 8) (*)))
                      (typep start 'fixnum)
                      (typep end 'fixnum)
                      (<= 0 start end (length buffer))))
            (xpath-regex-match-range-p cr buffer start end)
            (let* ((state (compiled-thompson-regex-dfa-start cr))
                   (v (and state (dfas-vec state))))
              (if (null v)
                  (xpath-regex-match-range-p cr buffer start end)
                  (let* ((alphabet (dfas-alphabet state))
                         (ascii (alpha-ascii alphabet))
                         (nc (alpha-count alphabet))
                         (i start))
                    ;; unchecked: START and END are within BUFFER (above), a
                    ;; class is below NC, and a VEC holds NC + 2
                    (declare (type (simple-array (unsigned-byte 8) (*)) buffer)
                             (type fixnum start end nc i)
                             (type simple-vector v) (type alphabet alphabet)
                             (type (simple-array fixnum (*)) ascii)
                             (optimize speed (safety 0)))
                    (loop
                      (when (svref v (1+ nc)) (return t))
                      ;; at END, in a state that does not accept before it
                      ;; (the line above): does it accept there?
                      (when (>= i end)
                        (let ((state (svref v nc)))
                          (declare (type dfa-state state))
                          (return (dfas-accept-real-end-p state))))
                      (let ((b (aref buffer i)))
                        (when (>= b 128)
                          (return (%range-matcher-rest cr buffer start end v i)))
                        (let ((next (svref v (aref ascii b))))
                          (cond ((eq next :dead) (return nil))
                                ((null next)
                                 (return (%range-matcher-rest cr buffer start end v i)))
                                (t (setf v next)
                                   (incf i)))))))))))))

(defun search-dfa-span (compiled input start end)
  "(values match-start match-end handled-p) for the leftmost-first match in
   INPUT[START, END); handled-p NIL when the DFAs cannot answer."
  (multiple-value-bind (fwd rev) (%search-dfas compiled)
    (when fwd
      ;; from the inner literal, where the pattern allows and it pays (above)
      (let ((ri (compiled-thompson-regex-reverse-inner compiled)))
        (when (and ri (%ri-ready-p ri))
          (multiple-value-bind (s e how) (%reverse-inner-span ri fwd input start end)
            (if (eq how :from)
                ;; given up for its reading: on by the plain search from S,
                ;; before which no match starts
                (setf start s)
                (return-from search-dfa-span (values s e how)))))))
    (if (null fwd)
        (values nil nil nil)
        (let ((e (%search-forward fwd input start end
                                  (compiled-thompson-regex-prefilter compiled) nil)))
          (if (null e)
              (values nil nil t)
              (let ((s (%search-reverse rev input end start e)))
                ;; the forward pass saw a match end at E, so one starts
                ;; somewhere; NIL here would be a bug in one of the passes
                (unless s
                  (error "search-dfa: a match ends at ~d but none starts before it" e))
                (values s e t)))))))

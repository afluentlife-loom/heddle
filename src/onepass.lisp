;;;; onepass.lisp — captures without a thread list, when one thread suffices.
;;;;
;;;; WHY. An anchored match that wants its groups runs the Pike VM: every
;;;; step walks an epsilon closure, copies a capture row per live thread,
;;;; and marks states against a generation. Most patterns people anchor
;;;; and capture, like `^(\d{4})-(\d{2})$`, never have two consuming
;;;; threads alive that agree on the next character. Such a pattern is
;;;; ONE-PASS (RE2's OnePass, Rust's onepass DFA): the next character
;;;; alone decides which way the match goes. Then a match is one state per
;;;; character and a fixed list of row writes per transition. Nothing is
;;;; closed over and nothing is copied per thread.
;;;;
;;;; HOW, without proving disjointness. RE2 decides one-passness at
;;;; compile time, from byte ranges. heddle's character tests are opaque
;;;; closures, so their sets cannot be compared. This engine is LAZY
;;;; instead, as the lazy DFA is. A one-pass state is the closure of one
;;;; NFA state, computed by %ADD-THREAD-FN itself, so the dedup by
;;;; (state, K), the empty-iteration rule and the priority order are the
;;;; Pike VM's own. It is cached the first time a match reaches it. At
;;;; each character, the consuming entries ahead of the first :accept are
;;;; tested. With one passing, the match takes it. With none, the match
;;;; ends. With two or more, this input is not one-pass here: the run
;;;; answers :FALLBACK, THOMPSON-RUN repeats it on the Pike VM, and the
;;;; compiled regex stops trying one-pass when that happens often (see WHEN
;;;; TO STOP TRYING, below). The worst case is a wasted prefix on at most
;;;; 1 in +ONEPASS-MAX-FALLBACK-RATE+ matches.
;;;;
;;;; WHY IT IS THE PIKE VM'S ANSWER. With one consuming thread passing
;;;; per step, the Pike VM's next list is exactly that thread's closure,
;;;; and its row is the thread's row with the closure's writes applied.
;;;; An :accept ends the step there: it becomes the match in hand, and
;;;; the entries after it are dropped, as in %STEP-THREADS. Anchored, every
;;;; thread has one start, so a later accept always replaces an earlier one.
;;;;
;;;; ROW WRITES, RELATIVE. A closure's writes depend on the position and
;;;; on the row it starts from, so they are recorded symbolically. The
;;;; closure is walked from a row whose cell I holds -2-I. Afterwards an
;;;; emitted row's cell holds either a position (>= 0, meaning "here"), its
;;;; own marker (unchanged), or another cell's marker (a CLOSE committing a
;;;; pending start). The cached ACTIONS are the cells that changed, as
;;;; (cell source) pairs, where source -1 means the position.
;;;;
;;;; SCOPE. Anchored programs with captures wanted, and no CONTEXT assert.
;;;; :start and :end read only the position, so a state is keyed by
;;;; (NFA state, at-start, at-end). Without captures, the lazy DFA already
;;;; answers an anchored match, so a one-pass state would buy nothing.

(in-package #:heddle)

(defvar *onepass-enabled* t
  "When true, an anchored :thompson match that wants its groups first tries
   the one-pass engine (onepass.lisp), and falls back to the Pike VM when
   the input is not one-pass. NIL always uses the Pike VM. The answers must
   be the same, and the differential tests compare them.")

(defconstant +onepass-max-states+ 4096
  "A program larger than this many NFA states gets no one-pass engine: its
   state cache is a vector of 4 slots per NFA state, allocated whole on
   first use.")

;;; -------------------------------------------------------------------
;;; Context: what a CONTEXT assert reads beside its position
;;; -------------------------------------------------------------------
;;;
;;; A line anchor or `\b` reads the character before its position and the
;;; one after (CHECK-ASSERT). A DFA state cannot hold a character, but it
;;; can hold the KIND of the one before. Every context assert asks only
;;; whether that is the start, a newline, a carriage return, a word
;;; character (cl-ppcre's: alphanumeric or `_`) or something else. The
;;; character after is the one the transition consumes, so whether a match
;;; ENDS here is decided by the transition too, not by the state. So in a
;;; program with context asserts a state carries PREV, and a step returns
;;; the next state AND whether the step's position accepted. The closures are
;;; computed over a two-character stand-in, a representative of PREV and
;;; the real next character, which is exactly what the asserts read. A
;;; program without them keeps AT-START as before (PREV :START or :ANY).

(defun %context-kind-of (ch)
  "%CONTEXT-KIND, worked out."
  (cond ((char= ch #\Newline) :newline)
        ((char= ch #\Return) :return)
        (t (let ((ppcre (%ppcre-word-char-p ch))
                 (xpath (%xpath-word-char-p ch)))
             (cond ((and ppcre xpath) :word)
                   (ppcre :pword)
                   (xpath :xword)
                   (t :other))))))

(defvar *context-kinds-ascii* nil
  "%CONTEXT-KIND of each ASCII code, or NIL until asked. Set back to NIL
   where *XPATH-WORD-TEST* is set: the kinds depend on it.")

(defun %context-kinds-ascii ()
  (let ((kinds (make-array 128)))
    (dotimes (code 128)
      (setf (svref kinds code) (%context-kind-of (code-char code))))
    (setf *context-kinds-ascii* kinds)))

(defun %context-kind (ch)
  "The kind of CH for a context assert. Two notions of a word character are
   read, cl-ppcre's for its `\\b` and XPath's for XPath's (CHECK-ASSERT):
   :WORD is one by both (a letter, a digit), :PWORD by cl-ppcre's only (`_`),
   :XWORD by XPath's only (a symbol, a mark), :OTHER by neither. ASCII by a
   table, made on first use and again when the dialect loads."
  (let ((code (char-code ch)))
    (if (< code 128)
        (svref (the simple-vector (or *context-kinds-ascii* (%context-kinds-ascii))) code)
        (%context-kind-of ch))))

(defun %context-representative (kind)
  ;; `_` is a word character to cl-ppcre and punctuation to XPath; `$`, a
  ;; symbol, the other way about
  (ecase kind
    (:newline #\Newline) (:return #\Return) (:word #\a) (:other #\Space)
    (:pword #\_) (:xword #\$)))

(defconstant +context-codes+ 8
  "How many %CONTEXT-CODEs there are: what a table keyed by one is sized by.")

(defun %context-code (kind)
  ;; below +CONTEXT-CODES+
  (ecase kind
    (:start 0) (:any 1) (:newline 2) (:return 3) (:word 4) (:other 5)
    (:pword 6) (:xword 7)))

(defun %context-input (prev next)
  "(values input pos len): a stand-in INPUT whose character before POS is
   of kind PREV (none, for :START) and whose character at POS is NEXT, or
   which ends at POS when NEXT is :END."
  (let ((before (if (eq prev :start) '() (list (%context-representative prev))))
        (after (if (eq next :end) '() (list next))))
    (let ((input (coerce (append before after) 'simple-string)))
      (values input (length before) (length input)))))

(defun %context-supported-p (program)
  "Every assert PROGRAM makes is one the context DFA models."
  (every (lambda (kind)
           (member kind '(nil :start :end :line-start :line-end :rev-line-start :rev-line-end
                          :ppcre-line-start :ppcre-line-end :word-boundary :non-word-boundary
                          :xpath-word-boundary :xpath-non-word-boundary)))
         (tp-asserts program)))

(defstruct (onepass-state (:conc-name ops-))
  ;; The consuming entries ahead of the first :accept, in priority order:
  ;; their NFA ids, tests and row writes.
  (ids #() :type (simple-array fixnum (*)))
  (tests #() :type simple-vector)
  (actions #() :type simple-vector)
  ;; Per entry, 1 when its row writes can be made to the row in place: no
  ;; write reads a cell an earlier one in the same step changed
  ;; (%ONEPASS-IN-PLACE-P), so the step needs no copy of the row.
  (inplace #* :type simple-bit-vector)
  ;; The row writes of the :accept that ends the list, or NIL for none.
  (accept nil)
  ;; Per entry, the state after consuming: [2i] not at the end, [2i+1] at
  ;; the end. Filled lazily.
  (next #() :type simple-vector)
  ;; Per ASCII code, the entry that code takes: NIL for not yet known, -1
  ;; for none, -2 for more than one.
  (ascii nil)
  ;; per class of ALPHABET when the regex was warm at build (charset.lisp)
  (alphabet nil)
  (trans nil)
  ;; With an alphabet, what ONEPASS-RUN walks (%ONEPASS-MAKE-VEC): per class
  ;; K, at [2K] and [2K+1] (not at the end, at it) the next state's VEC, or
  ;; :STOP, :FALLBACK, NIL until cached; at [2NC+K] the in-place row writes
  ;; that class makes; then the state and its ACCEPT. A cached step is one
  ;; load and its writes, where TRANS, then NEXT, were three or four.
  (vec nil))

(defun %onepass-table (compiled program)
  "The per-regex cache of one-pass states, (id, at-start, at-end) → state,
   created on first use. Racing creators each build one; the CAS keeps
   one."
  (or (compiled-thompson-regex-onepass compiled)
      ;; 4 keys per NFA state without context (at-start, at-end); 6 with
      ;; (the previous character's kind)
      (let ((fresh (make-array (* +context-codes+ (max 1 (tp-n program))) :initial-element nil)))
        (or (sb-ext:compare-and-swap (compiled-thompson-regex-onepass compiled) nil fresh)
            fresh))))

(defun %onepass-actions (caps k w)
  "The row writes of emitted entry K in CAPS, relative: a fixnum vector of
   (cell source) pairs, source -1 for the position."
  (declare (type (simple-array fixnum (*)) caps) (type fixnum k w))
  (let ((pairs '()))
    (dotimes (i w)
      (let ((v (aref caps (+ (* k w) i))))
        (cond ((>= v 0) (push -1 pairs) (push i pairs))
              ((/= v (- -2 i)) (push (- -2 v) pairs) (push i pairs)))))
    (coerce pairs '(simple-array fixnum (*)))))

(defun %onepass-in-place-p (actions)
  "Whether the row writes ACTIONS can be made to the row itself: none reads
   a cell an earlier write in the list changed. A write of the position
   reads nothing. Most steps open or close a group, or write nothing."
  (declare (type (simple-array fixnum (*)) actions))
  (loop for j of-type fixnum from 0 below (length actions) by 2
        for source = (aref actions (1+ j))
        always (or (minusp source)
                   (loop for i of-type fixnum from 0 below j by 2
                         never (= (aref actions i) source)))))

(defun %onepass-make-vec (state)
  "STATE with its VEC, when it is keyed by an alphabet's classes: 3NC
   entries, all NIL until ONEPASS-RUN caches a class, then STATE and its
   ACCEPT (the ONEPASS-STATE slot says what each holds). As the DFAs' vectors
   (aeaebc7, ecc44fa): through TRANS and NEXT a step of \\d+ took 4.6 ns,
   three dependent loads and their checks (2026-10-10)."
  (let ((alpha (ops-alphabet state)))
    (when (and alpha (ops-trans state))
      (let* ((nc (alpha-count alpha))
             (vec (make-array (+ (* 3 nc) 2) :initial-element nil)))
        (setf (svref vec (* 3 nc)) state
              (svref vec (+ (* 3 nc) 1)) (ops-accept state)
              (ops-vec state) vec)))
    state))

(defun %onepass-build (sim program id at-start at-end alphabet)
  "The one-pass state for the closure of NFA state ID at a position that
   is (or is not) the start and (or is not) the end."
  (let* ((w (tp-row-width program))
         (row (ts-row sim))
         (dense (ts-dense-a sim))
         (caps (ts-caps-a sim))
         ;; CHECK-ASSERT's :start and :end read only POS and LEN
         (pos (if at-start 0 1))
         (len (if at-end pos (1+ pos)))
         (count 0))
    (declare (type fixnum w pos len count))
    (dotimes (i w) (setf (aref row i) (- -2 i)))
    (incf (ts-gen sim))
    (setf (ts-carry sim) row (ts-emit-caps sim) caps)
    (setf count (%add-thread-fn sim dense nil 0 id 0 pos "  " len nil 0))
    (setf (ts-carry sim) nil (ts-emit-caps sim) nil)
    (let ((ids '()) (tests '()) (actions '()) (accept nil))
      (dotimes (k count)
        (let ((e (aref dense k)))
          (when (eq (svref (tp-kinds program) e) :accept)
            (setf accept (%onepass-actions caps k w))
            (return))
          (push e ids)
          (push (svref (tp-tests program) e) tests)
          (push (%onepass-actions caps k w) actions)))
      (let* ((m (length ids))
             (actions (coerce (nreverse actions) 'simple-vector))
             (inplace (make-array m :element-type 'bit :initial-element 0)))
        (dotimes (k m)
          (when (%onepass-in-place-p (svref actions k)) (setf (sbit inplace k) 1)))
        (%onepass-make-vec
         (make-onepass-state
          :alphabet alphabet
          :trans (and alphabet (make-array (alpha-count alphabet) :initial-element nil))
          :ascii (and (null alphabet) (make-array 128 :initial-element nil))
          :ids (coerce (nreverse ids) '(simple-array fixnum (*)))
          :tests (coerce (nreverse tests) 'simple-vector)
          :actions actions
          :inplace inplace
          :accept accept
          :next (make-array (* 2 m) :initial-element nil)))))))

(defun %onepass-state (compiled program table sim id at-start at-end)
  (declare (type simple-vector table) (type fixnum id))
  (let ((key (+ (* 4 id) (if at-start 2 0) (if at-end 1 0))))
    (or (svref table key)
        (let ((state (%onepass-build sim program id at-start at-end (%alphabet-for compiled))))
          (%publish (svref table key) state)
          state))))

(declaim (inline %onepass-apply))

(defun %onepass-apply (dst src actions pos)
  "DST := SRC with ACTIONS applied at POS. Every source cell is read from
   SRC, so the writes do not see each other."
  (declare (type (simple-array fixnum (*)) dst src actions) (type fixnum pos)
           (optimize speed))
  (replace dst src)
  (loop for i of-type fixnum from 0 below (length actions) by 2
        do (let ((cell (aref actions i)) (source (aref actions (1+ i))))
             (setf (aref dst cell) (if (minusp source) pos (aref src source)))))
  dst)

(declaim (inline %onepass-apply-in-place))

(defun %onepass-apply-in-place (row actions pos)
  "ROW with ACTIONS applied at POS, in the row itself: for ACTIONS that
   %ONEPASS-IN-PLACE-P allows, the same row %ONEPASS-APPLY makes in a copy.
   Copying the row at every character, and swapping it for the next, cost
   one-pass a date's groups twice what the DFA took for its span
   (2026-10-09)."
  (declare (type (simple-array fixnum (*)) row actions) (type fixnum pos)
           (optimize speed))
  (loop for i of-type fixnum from 0 below (length actions) by 2
        do (let ((source (aref actions (1+ i))))
             (setf (aref row (aref actions i)) (if (minusp source) pos (aref row source)))))
  row)

(defun %onepass-choose-slow (state ch)
  "%ONEPASS-CHOOSE when the answer is not cached: test STATE's entries
   against CH, and cache the answer by class (or ASCII code)."
  (declare (type onepass-state state) (type character ch))
  (flet ((compute ()
           (let ((tests (ops-tests state)) (hit -1))
             (declare (type fixnum hit))
             (dotimes (i (length tests) hit)
               (when (funcall (the function (svref tests i)) ch)
                 (when (>= hit 0) (return -2))
                 (setf hit i))))))
    (let ((code (char-code ch))
          (trans (ops-trans state)))
      (cond (trans
             (let ((class (char-class-id (ops-alphabet state) ch)))
               (or (svref trans class)
                   (let ((hit (compute)))
                     (%publish (svref trans class) hit)
                     hit))))
            ((< code 128)
             (or (svref (ops-ascii state) code)
                 (let ((hit (compute)))
                   (%publish (svref (ops-ascii state) code) hit)
                   hit)))
            (t (compute))))))

(declaim (inline %onepass-choose))

(defun %onepass-choose (state ch)
  "The entry of STATE that CH takes: its index, -1 for none, -2 for more
   than one. The cached answer inline, its types declared; the rest is
   %ONEPASS-CHOOSE-SLOW."
  (declare (type onepass-state state) (type character ch) (optimize speed))
  (let ((trans (ops-trans state)))
    (the fixnum
         (or (if trans
                 (svref (the simple-vector trans)
                        (char-class-id (the alphabet (ops-alphabet state)) ch))
                 (let ((code (char-code ch)) (ascii (ops-ascii state)))
                   (and ascii (< code 128) (svref (the simple-vector ascii) code))))
             (%onepass-choose-slow state ch)))))

;;; WHEN TO STOP TRYING. A fallback wastes the prefix read so far. The first
;;; cut stopped trying one-pass at the regex's FIRST fallback. That is right
;;; for `^(a|ab)…`, ambiguous at its first character on every input, and wrong
;;; for `^(\w+)\s(\w+|\d+)$`, ambiguous only when the second word starts with
;;; a digit: one such input cost it one-pass for good. So a regex counts its
;;; one-pass runs and fallbacks, and stops only when, after
;;; +ONEPASS-MIN-RUNS+ runs, fallbacks pass 1 in +ONEPASS-MAX-FALLBACK-RATE+.
;;; A regex ambiguous on every input stops after that sample, having wasted
;;; that many prefixes once. One that falls back rarely keeps one-pass, and
;;; pays a wasted prefix on at most that share of its matches. The sample is
;;; what lets an early unlucky input, the rare ambiguous one first, not decide. (Deciding
;;; at compile time from the charsets, as RE2 does, was measured and dropped
;;; on 2026-10-09: sound, but it refuted 43% of patterns that random inputs
;;; never made fall back, and gained only the one prefix this already caps.)

(defconstant +onepass-min-runs+ 16
  "One-pass runs a regex makes before its fallback rate can stop it.")

(defconstant +onepass-max-fallback-rate+ 8
  "A regex stops trying one-pass when more than 1 in this many of its
   one-pass runs fell back.")

(defun %onepass-note-fallback (compiled)
  "Count a fallback against COMPILED, and stop one-pass for it when they are
   too frequent. The counters are heuristic: a lost update under a race
   moves the decision by a run, never an answer."
  (let ((fallbacks (incf (compiled-thompson-regex-onepass-fallbacks compiled))))
    (when (let ((runs (compiled-thompson-regex-onepass-runs compiled)))
            (and (>= runs +onepass-min-runs+)
                 (> (* +onepass-max-fallback-rate+ fallbacks) runs)))
      (setf (compiled-thompson-regex-onepass-off compiled) t))))

(defun onepass-run (compiled input start end)
  "THOMPSON-RUN's answer with groups, (values match-start match-end groups),
   for an anchored COMPILED, or :FALLBACK when the input is not one-pass
   here (onepass.lisp). Call it only when %ONEPASS-ELIGIBLE-P."
  (declare (type simple-string input) (type fixnum start end) (optimize speed))
  (incf (compiled-thompson-regex-onepass-runs compiled))
  (when (tp-context-asserts (compiled-thompson-regex-program compiled))
    (return-from onepass-run (%onepass-run-context compiled input start end)))
  (let* ((program (compiled-thompson-regex-program compiled))
         (table (%onepass-table compiled program))
         (sim (%borrow-sim compiled program))
         ;; the working rows are the sim's OP-A and OP-B, and BEST its own,
         ;; so %ROW-GROUPS reads it; TS-ROW and CAPS-A belong to
         ;; %ONEPASS-BUILD, which may run mid-match
         (cur (ts-op-a sim))
         (nxt (ts-op-b sim))
         (best (ts-best sim))
         (best-end nil)
         (pos start)
         (state (%onepass-state compiled program table sim (tp-start program)
                                (zerop pos) (= pos end))))
    (declare (type fixnum pos) (type onepass-state state)
             (type (simple-array fixnum (*)) cur nxt best))
    ;; a loop, not FILL: for a row of a few cells FILL's call to its block
    ;; fill was 3 ns of a date's 74 (2026-10-10)
    (dotimes (i (length cur)) (setf (aref cur i) -1))
    (flet ((step-state (state hit at-end)
             ;; the state after STATE's entry HIT, built and cached on first use
             (declare (type onepass-state state) (type fixnum hit))
             (let* ((slot (+ (* 2 hit) (if at-end 1 0)))
                    (next (svref (ops-next state) slot)))
               (unless next
                 (setf next (%onepass-state compiled program table sim
                                            (aref (tp-next1 program) (aref (ops-ids state) hit))
                                            nil at-end))
                 (%publish (svref (ops-next state) slot) next))
               (the onepass-state next))))
      (declare (inline step-state))
      (let ((outcome
              (%string-cases (input)
                (block steps
                  ;; with an alphabet, the states' vectors (%ONEPASS-MAKE-VEC):
                  ;; a cached step is one load and its row writes
                  (let ((v (ops-vec state)))
                    (when v
                      (let* ((alphabet (ops-alphabet state))
                             (ascii (alpha-ascii alphabet))
                             (nc (alpha-count alphabet))
                             (n2 (* 2 nc))
                             (n3 (* 3 nc)))
                        ;; unchecked: a class is below NC, a VEC holds 3NC + 2,
                        ;; and its row writes are what %ONEPASS-ACTIONS made
                        (declare (type simple-vector v) (type alphabet alphabet)
                                 (type (simple-array fixnum (*)) ascii) (type fixnum nc n2 n3)
                                 (optimize speed (safety 0)))
                        (loop
                          (let ((accept (svref v (1+ n3))))
                            (when accept
                              (%onepass-apply best cur accept pos)
                              (setf best-end pos)))
                          (when (>= pos end) (return-from steps :done))
                          (let* ((ch (schar input pos))
                                 (code (char-code ch))
                                 (k (if (< code 128) (aref ascii code) (char-class-id alphabet ch)))
                                 (e (if (= (1+ pos) end) 1 0))
                                 (next (svref v (+ (* 2 k) e)))
                                 ;; read apart from NEXT, so NIL in a race: then
                                 ;; the step below, which answers the same
                                 (actions (svref v (+ n2 k))))
                            (declare (type fixnum k e))
                            (cond ((and actions (simple-vector-p next))
                                   (%onepass-apply-in-place cur actions pos)
                                   (incf pos)
                                   (setf v next))
                                  ((eq next :stop) (return-from steps :done))
                                  ((eq next :fallback) (return-from steps :fallback))
                                  ;; not cached: the step from V's state, cached
                                  ;; when its writes can be made in place
                                  (t (setf state (svref v n3))
                                     (let ((hit (%onepass-choose state ch)))
                                       (declare (type fixnum hit))
                                       (cond ((= hit -1)
                                              (%publish (svref v (+ (* 2 k) e)) :stop)
                                              (return-from steps :done))
                                             ((= hit -2)
                                              (%publish (svref v (+ (* 2 k) e)) :fallback)
                                              (return-from steps :fallback)))
                                       (let ((acts (svref (ops-actions state) hit))
                                             (inplace (= 1 (sbit (ops-inplace state) hit))))
                                         (declare (type (simple-array fixnum (*)) acts))
                                         (if inplace
                                             (%onepass-apply-in-place cur acts pos)
                                             (progn (%onepass-apply nxt cur acts pos)
                                                    (rotatef cur nxt)))
                                         (incf pos)
                                         (setf state (step-state state hit (= pos end)))
                                         (let ((nv (ops-vec state)))
                                           (when (and inplace nv)
                                             (%publish (svref v (+ n2 k)) acts)
                                             (%publish (svref v (+ (* 2 k) e)) nv))
                                           ;; a state with no vector: on below
                                           (if nv (setf v nv) (return))))))))))))
                  ;; with no alphabet, or on from a state with no vector
                  (loop
                    (let ((accept (ops-accept state)))
                      (when accept
                        (%onepass-apply best cur accept pos)
                        (setf best-end pos)))
                    (when (>= pos end) (return :done))
                    (let ((hit (%onepass-choose state (schar input pos))))
                      (declare (type fixnum hit))
                      (cond ((= hit -1) (return :done))
                            ((= hit -2) (return :fallback)))
                      ;; in place where the entry allows it, which is most steps
                      (let ((actions (svref (ops-actions state) hit)))
                        (if (= 1 (sbit (ops-inplace state) hit))
                            (%onepass-apply-in-place cur actions pos)
                            (progn (%onepass-apply nxt cur actions pos)
                                   (rotatef cur nxt))))
                      (incf pos)
                      (setf state (step-state state hit (= pos end)))))))))
        (multiple-value-prog1
            (cond ((eq outcome :fallback)
                   (%onepass-note-fallback compiled)
                   :fallback)
                  (best-end
                   (values start best-end
                           (%row-groups program (tp-capture-table program) best)))
                  (t (values nil nil nil)))
          (%return-sim compiled sim))))))

(defun %onepass-eligible-p (compiled &optional pinned)
  "PINNED: the run is seeded at its start only (THOMPSON-RUN's PINNED), as
   an anchored pattern's always is."
  (and *onepass-enabled*
       ;; its states repay themselves over many matches, not one
       (compiled-thompson-regex-warm compiled)
       (or pinned (compiled-thompson-regex-anchored compiled))
       (not (compiled-thompson-regex-onepass-off compiled))
       ;; what the program alone decides, once: asked a match at a time it
       ;; cost a dense grouped scan 18 ns a match (2026-10-09)
       (let ((shape (compiled-thompson-regex-onepass-shape compiled)))
         (when (eq shape :unknown)
           (setf shape (%onepass-shape-p (compiled-thompson-regex-program compiled))
                 (compiled-thompson-regex-onepass-shape compiled) shape))
         shape)))

(defun %onepass-shape-p (program)
  "Whether PROGRAM's shape admits one-pass at all, whatever the input."
  (and (<= (tp-n program) +onepass-max-states+)
       (tp-capture-table program)
       (plusp (tp-row-width program))
       (not (tp-tags program))
       ;; line anchors and \b: one-pass with context (below)
       (or (not (tp-context-asserts program))
           (%context-supported-p program))
       t))

;;; ===================================================================
;;; One-pass with CONTEXT: multiline line anchors and \b
;;; ===================================================================
;;;
;;; A context assert reads the characters beside its position, so a closure
;;; depends on the kind of the character before and on the character after,
;;; as in the search DFAs (search-dfa.lisp). A state here is keyed by its
;;; NFA state and PREV, the previous character's kind. Which entry the next
;;; character takes, and whether the position accepts, are decided per (state,
;;; character class): the closure is computed over the two-character stand-in
;;; %CONTEXT-INPUT. The end of input is a closure of its own, per state.
;;; Without this a multiline pattern with groups, `^\s*(\w+):` over a log,
;;; read every match's groups with the bounded backtracker: 43% of its scan
;;; (2026-10-09). The step's answer is the same as the context-free engine's:
;;; accept first (it ends the step), consuming entries ahead of it, more than
;;; one passing = :FALLBACK.

(defstruct (onepass-cstate (:conc-name opc-))
  (id 0 :type fixnum)
  (prev :start :type keyword)
  ;; the row writes of an accept at the END of input, NIL for none, or
  ;; :UNBUILT
  (end :unbuilt)
  ;; per alphabet class (when the regex has one), else per ASCII code: the
  ;; ONEPASS-CSTEP the next character takes
  (alphabet nil)
  (trans nil)
  (ascii nil))

(defstruct (onepass-cstep (:conc-name opk-))
  ;; row writes of the accept at this position, or NIL
  (accept nil)
  ;; the entry taken: -1 none, -2 more than one; its row writes and NFA
  ;; successor, and the state that follows (filled lazily)
  (hit -1 :type fixnum)
  (actions nil)
  ;; whether ACTIONS can be made to the row in place (%ONEPASS-IN-PLACE-P)
  (inplace nil :type boolean)
  (next-id -1 :type fixnum)
  (next nil)
  ;; NEXT's TRANS, when it has one, set with NEXT: what %ONEPASS-RUN-CONTEXT
  ;; walks on to, one load from the step rather than two through NEXT
  (next-vec nil))

(defun %onepass-context-entries (compiled program sim id input pos len)
  "The closure of ID at POS of INPUT as (nfa-id . row-writes) in priority
   order, row writes relative as in %ONEPASS-BUILD."
  (let* ((w (tp-row-width program))
         (row (ts-row sim))
         (dense (ts-dense-a sim))
         (caps (ts-caps-a sim))
         (count 0))
    (declare (type fixnum w count))
    (dotimes (i w) (setf (aref row i) (- -2 i)))
    (incf (ts-gen sim))
    (setf (ts-carry sim) row (ts-emit-caps sim) caps)
    (setf count (%add-thread-fn sim dense nil 0 id 0 pos input len
                                (compiled-thompson-regex-multiline compiled) 0))
    (setf (ts-carry sim) nil (ts-emit-caps sim) nil)
    (loop for k below count
          collect (cons (aref dense k) (%onepass-actions caps k w)))))

(defun %onepass-cstate (compiled program table id prev)
  (declare (type simple-vector table) (type fixnum id))
  (let ((key (+ (* +context-codes+ id) (%context-code prev))))
    (or (svref table key)
        (let* ((alphabet (%alphabet-for compiled))
               ;; TRANS holds a step per class, then the state itself: the
               ;; vector %ONEPASS-RUN-CONTEXT walks
               (trans (and alphabet (make-array (1+ (alpha-count alphabet)) :initial-element nil)))
               (state (make-onepass-cstate
                       :id id :prev prev :alphabet alphabet
                       :trans trans
                       :ascii (and (null alphabet) (make-array 128 :initial-element nil)))))
          (when trans (setf (svref trans (alpha-count alphabet)) state))
          (%publish (svref table key) state)
          state))))

(defun %onepass-cend (compiled program sim state)
  "STATE's accept at the end of input: its row writes, or NIL."
  (let ((end (opc-end state)))
    (if (not (eq end :unbuilt))
        end
        (let ((accept (multiple-value-bind (input pos len) (%context-input (opc-prev state) :end)
                        (loop for (e . acts) in (%onepass-context-entries compiled program sim (opc-id state)
                                                                          input pos len)
                              when (eq (svref (tp-kinds program) e) :accept) return acts))))
          (%publish (opc-end state) accept)
          accept))))

(declaim (inline %onepass-cstep))

(defun %onepass-cstep (compiled program sim state ch)
  "The ONEPASS-CSTEP STATE takes on CH, cached by class (or ASCII code):
   the cached step inline, its types declared, else %ONEPASS-CSTEP-SLOW.
   Out of line, the call was a third of a dense grouped scan (2026-10-09)."
  (declare (type onepass-cstate state) (type character ch) (optimize speed))
  (let ((trans (opc-trans state)))
    (or (if trans
            (svref (the simple-vector trans) (char-class-id (opc-alphabet state) ch))
            (let ((code (char-code ch)) (ascii (opc-ascii state)))
              (and ascii (< code 128) (svref (the simple-vector ascii) code))))
        (%onepass-cstep-slow compiled program sim state ch))))

(defun %onepass-cstep-slow (compiled program sim state ch)
  "%ONEPASS-CSTEP when the step is not cached: compute it, and cache it by
   class or ASCII code."
  (declare (type onepass-cstate state) (type character ch))
  (let* ((trans (opc-trans state))
         (code (char-code ch))
         (slot-vector (if trans trans (and (< code 128) (opc-ascii state))))
         (slot (if trans (char-class-id (opc-alphabet state) ch) code)))
    (or (and slot-vector (svref slot-vector slot))
        (let ((step (multiple-value-bind (input pos len) (%context-input (opc-prev state) ch)
                      (let ((accept nil) (hit -1) (actions nil) (next-id -1) (index 0))
                        (declare (type fixnum hit index))
                        (loop for (e . acts) in (%onepass-context-entries compiled program sim (opc-id state)
                                                                          input pos len)
                              do (cond ((eq (svref (tp-kinds program) e) :accept)
                                        (setf accept acts)
                                        (return))
                                       ((funcall (the function (svref (tp-tests program) e)) ch)
                                        (when (>= hit 0) (setf hit -2) (return))
                                        (setf hit index actions acts next-id (aref (tp-next1 program) e))))
                                 (incf index))
                        (make-onepass-cstep :accept accept :hit hit :actions actions :next-id next-id
                                            :inplace (and actions (%onepass-in-place-p actions) t))))))
          (when slot-vector (%publish (svref slot-vector slot) step))
          step))))

(defun %onepass-run-context (compiled input start end)
  "ONEPASS-RUN for a program with context asserts."
  (declare (type simple-string input) (type fixnum start end) (optimize speed))
  (let* ((program (compiled-thompson-regex-program compiled))
         (table (%onepass-table compiled program))
         (sim (%borrow-sim compiled program))
         (cur (ts-op-a sim))
         (nxt (ts-op-b sim))
         (best (ts-best sim))
         (best-end nil)
         (pos start)
         (state (%onepass-cstate compiled program table (tp-start program)
                                 (if (zerop pos) :start (%context-kind (schar input (1- pos)))))))
    (declare (type fixnum pos) (type onepass-cstate state)
             (type (simple-array fixnum (*)) cur nxt best))
    (dotimes (i (length cur)) (setf (aref cur i) -1))
    (flet ((next-state (step ch)
             ;; the state after STEP, built and cached on first use, and its
             ;; TRANS beside it
             (declare (type onepass-cstep step))
             (or (opk-next step)
                 (let ((next (%onepass-cstate compiled program table (opk-next-id step)
                                              (%context-kind ch))))
                   (%publish (opk-next step) next)
                   (when (opc-trans next) (%publish (opk-next-vec step) (opc-trans next)))
                   next))))
      (declare (inline next-state))
      (let ((outcome
              ;; as ONEPASS-RUN: over the string as the kind it is, the row
              ;; written in place where the step allows, and with an alphabet
              ;; the states' TRANS walked from step to step, two loads where
              ;; through the state were four. Copied at every character, every
              ;; SCHAR asking the string's kind, a multiline ^\s*(\w+): spent
              ;; 66 of its 99 ns a line here (2026-10-10)
              (%string-cases (input)
                (block steps
                  (let ((v (opc-trans state)))
                    (when v
                      (let* ((alphabet (opc-alphabet state))
                             (ascii (alpha-ascii alphabet))
                             (nc (alpha-count alphabet)))
                        ;; unchecked: a class is below NC, TRANS holds NC + 1,
                        ;; and a step's writes are what %ONEPASS-ACTIONS made
                        (declare (type simple-vector v) (type alphabet alphabet)
                                 (type (simple-array fixnum (*)) ascii) (type fixnum nc)
                                 (optimize speed (safety 0)))
                        (loop
                          (when (>= pos end)
                            (setf state (svref v nc))
                            (return))
                          (let* ((ch (schar input pos))
                                 (code (char-code ch))
                                 (k (if (< code 128) (aref ascii code) (char-class-id alphabet ch)))
                                 (step (svref v k))
                                 (on (and step (opk-next-vec (the onepass-cstep step)))))
                            (declare (type fixnum k))
                            (if on
                                ;; cached, an entry taken, and the state after it
                                ;; known: its accept, its writes, on
                                (let ((step step))
                                  (declare (type onepass-cstep step))
                                  (let ((accept (opk-accept step)))
                                    (when accept
                                      (%onepass-apply best cur accept pos)
                                      (setf best-end pos)))
                                  (let ((actions (opk-actions step)))
                                    (declare (type (simple-array fixnum (*)) actions))
                                    (if (opk-inplace step)
                                        (%onepass-apply-in-place cur actions pos)
                                        (progn (%onepass-apply nxt cur actions pos)
                                               (rotatef cur nxt))))
                                  (incf pos)
                                  (setf v on))
                                ;; else the step from V's state, as below
                                (let* ((here (svref v nc))
                                       (step (%onepass-cstep compiled program sim here ch))
                                       (hit (opk-hit step)))
                                  (declare (type onepass-cstate here) (type onepass-cstep step)
                                           (type fixnum hit))
                                  (let ((accept (opk-accept step)))
                                    (when accept
                                      (%onepass-apply best cur accept pos)
                                      (setf best-end pos)))
                                  (cond ((= hit -1) (return-from steps :done))
                                        ((= hit -2) (return-from steps :fallback)))
                                  (let ((actions (opk-actions step)))
                                    (declare (type (simple-array fixnum (*)) actions))
                                    (if (opk-inplace step)
                                        (%onepass-apply-in-place cur actions pos)
                                        (progn (%onepass-apply nxt cur actions pos)
                                               (rotatef cur nxt))))
                                  (incf pos)
                                  (let ((next (next-state step ch)))
                                    (declare (type onepass-cstate next))
                                    (if (opc-trans next)
                                        (setf v (opc-trans next))
                                        ;; a state with no TRANS: on below
                                        (progn (setf state next) (return))))))))))
                    ;; at the end, or on from a state keyed by character
                    (loop
                      (when (>= pos end)
                        (let ((accept (%onepass-cend compiled program sim state)))
                          (when accept
                            (%onepass-apply best cur accept pos)
                            (setf best-end pos)))
                        (return :done))
                      (let* ((ch (schar input pos))
                             (step (%onepass-cstep compiled program sim state ch))
                             (hit (opk-hit step)))
                        (declare (type onepass-cstep step) (type fixnum hit))
                        (let ((accept (opk-accept step)))
                          (when accept
                            (%onepass-apply best cur accept pos)
                            (setf best-end pos)))
                        (cond ((= hit -1) (return :done))
                              ((= hit -2) (return :fallback)))
                        (let ((actions (opk-actions step)))
                          (declare (type (simple-array fixnum (*)) actions))
                          (if (opk-inplace step)
                              (%onepass-apply-in-place cur actions pos)
                              (progn (%onepass-apply nxt cur actions pos)
                                     (rotatef cur nxt))))
                        (incf pos)
                        (setf state (next-state step ch)))))))))
        (multiple-value-prog1
            (cond ((eq outcome :fallback)
                   (%onepass-note-fallback compiled)
                   :fallback)
                  (best-end
                   (values start best-end
                           (%row-groups program (tp-capture-table program) best)))
                  (t (values nil nil nil)))
          (%return-sim compiled sim))))))

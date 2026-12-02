;;;; thompson.lisp — state-set simulation over the NFA the compiler
;;;; already builds. Stage C of docs/thompson-stream-nfa-scope.md.
;;;;
;;;; WHY THIS EXISTS, stated honestly and narrowly. Stage B's benchmark
;;;; retired the motivation this arc opened with: :pcre2 is FLAT on
;;;; `^(?:a+)+$` (20 us at N=26 where :native needs 2,059 ms), so a
;;;; linear-time guarantee is NOT an argument against the default
;;;; backend. Three reasons survived and they are the whole brief:
;;;;
;;;;   1. STREAMING. No other backend can consume input incrementally
;;;;      at all — :pcre2 needs a contiguous foreign buffer, :ppcre a
;;;;      string, and :native BACKTRACKS, which means it must be able
;;;;      to go backwards and therefore to retain everything.
;;;;   2. RANGE ENTRY without building a string (benchmark 3 measures
;;;;      that tax at ~120-130 ns per call across all three backends).
;;;;   3. The DEPENDENCY-FREE configuration. backlog_dependency_free_core
;;;;      wants pcre2 as a boundary format rather than a requirement,
;;;;      and the pure-CL fallback today is exactly the exponential one.
;;;;      This makes the build that CANNOT reach for pcre2 safe.
;;;;
;;;; So the safety argument is configuration-dependent: worth ~nothing
;;;; where :pcre2 exists, and the whole game where it does not.
;;;;
;;;; THE ALGORITHM is Thompson/Pike: hold the set of live states,
;;;; consume one character, compute the successor set. Every state is
;;;; visited at most once per position, so the work is O(states x
;;;; input) with no backtracking and no retained input. The compiler
;;;; ALREADY emits Thompson's construction — :match/:split/:accept/
;;;; :assert with next1/next2 is the Pike representation — so nothing
;;;; here re-parses or re-compiles, and every piece of XPath/XSD syntax
;;;; work (char-class subtraction, \i/\c, properties) is inherited.
;;;;
;;;; PRIORITY, which is what makes this agree with the other backends
;;;; rather than merely be correct in the abstract. Perl-family engines
;;;; are leftmost-FIRST, not leftmost-longest: `a|ab` against "ab"
;;;; matches "a". The compiler encodes that preference in split
;;;; ordering (next1 before next2), so the epsilon closure walks in
;;;; that order and the thread list stays in priority order. When a
;;;; thread accepts, every LOWER-priority thread is discarded and
;;;; higher ones keep running — which is the Pike rule that reproduces
;;;; backtracking's answer without backtracking.

(in-package #:heddle)

;;; ===================================================================
;;; The program — the state graph flattened into arrays
;;; ===================================================================
;;;
;;; A separate compact form rather than ids stored on NFA-STATE. The
;;; struct is shared with the :native executor, and adding a slot to it
;;; would mean an image restart (CLAUDE.md) to buy that executor
;;; nothing. Flattening also removes a pointer chase and a hash lookup
;;; from the inner loop, so the indirection is not a compromise.

(defstruct (thompson-program (:conc-name tp-))
  (n 0 :type fixnum)
  (start 0 :type fixnum)
  (kinds   #() :type simple-vector)   ; :match :split :accept :assert
  (tests   #() :type simple-vector)   ; char-test closure or NIL
  (asserts #() :type simple-vector)   ; :start :end :line-start :line-end
  (next1   #() :type (simple-array fixnum (*)))
  (next2   #() :type (simple-array fixnum (*)))
  ;; Deepest loop nesting + 1: an epsilon state is deduplicated per
  ;; (state, K) — see COMPILE-UNBOUNDED-LOOP — so the simulation's mark
  ;; array holds MARK-STRIDE cells per state. 1 for a loop-free program.
  (mark-stride 1 :type fixnum)
  ;; True when some :assert reads a character beside its position (every
  ;; kind but :start and :end — CHECK-ASSERT). The DFA precomputes its
  ;; closures without the input, and the stepper and the lexer door close
  ;; with none, so such a program takes none of them.
  (context-asserts nil :type boolean)
  ;; CAPTURES (docs/regex-engine-scope.md C1, C3). Per state, the group
  ;; NUMBER a marker opens or closes there (0 elsewhere), and at a close the
  ;; row cell its slot pair starts at (CLOSE-BASE). The row is G pending
  ;; starts, then a (start end) pair per slot: W = G + 2S words per thread.
  ;; W = 0 — nothing captures — means no row work anywhere.
  ;;
  ;; A single pattern has one CAPTURE-TABLE. A TAGGED machine has one per
  ;; tag (TAG-TABLES, by declaration index, NIL for a group-free tag),
  ;; numbered from 1 by each pattern's own parse, and CAPTURE-TABLE NIL so
  ;; the ordinary protocol carries no rows for it. The tags' rows OVERLAP
  ;; (N7): no thread crosses two tags' branches, so G and S are the MAXIMA
  ;; over tags, not the sums, and CLOSE-BASE comes from the state's own
  ;; tag's table.
  (group-open (make-array 0 :element-type 'fixnum) :type (simple-array fixnum (*)))
  (group-close (make-array 0 :element-type 'fixnum) :type (simple-array fixnum (*)))
  (close-base (make-array 0 :element-type 'fixnum) :type (simple-array fixnum (*)))
  (capture-table nil)
  (tag-tables nil)
  ;; Per declaration index, the state id each tagged pattern's own branch
  ;; starts at: the capture pass seeds THERE, not at the root, so its
  ;; closure walks one pattern rather than every tag's first states (2.6 µs
  ;; against 0.5 µs per grouped integer token in the 12-token lexer, C3).
  (tag-starts nil)
  (group-count 0 :type fixnum)
  (row-width 0 :type fixnum)
  ;; TAGGED ALTERNATION (docs/tagged-alternation-scope.md). TAGS holds
  ;; the pattern name at each ACCEPT state and NIL elsewhere; REACH
  ;; holds, for every state, the bitmask of tags still reachable FROM
  ;; it. Both NIL for an ordinary single-pattern program, which is how
  ;; TAGGED-P answers.
  ;;
  ;; REACH is what makes a live-tag set NARROW rather than merely
  ;; report what has already accepted: after `2026-` the machine has
  ;; not accepted anything, but only :date and :datetime can still be
  ;; reached, and that is the entropy the typed-stream conversation
  ;; wanted. It is a compile-time fixpoint over the state graph, so
  ;; the stream pays one OR per live state per query.
  (tags  nil)
  (reach nil)
  ;; index -> tag, so a live-set query decodes a bitmask in
  ;; O(tag-count) instead of scanning every state for its tag. The
  ;; first cut walked all N states per query, which on twelve fused
  ;; patterns is hundreds of reads per CHARACTER — enough on its own to
  ;; lose the benchmark this mechanism exists for.
  (tag-vector nil)
  (tag-count 0 :type fixnum)
  ;; Its tests' charset SOURCES (charset.lisp), :NONE when some test has
  ;; none, and the ALPHABET they divide the code points into: :UNBUILT
  ;; until PROGRAM-ALPHABET first needs it, then an alphabet or NIL.
  (charset-sources nil)
  (alphabet :unbuilt))

(defun %compute-reach (kinds next1 next2 tags n tag-count)
  "Bitmask per state of the tags reachable from it. Fixpoint, because
   the graph has cycles (every quantifier is one).

   Swept from the HIGHEST id down. Ids are assigned walking forward from
   the start, so a state's successors mostly sit above it, and a downward
   sweep carries reach all the way back in one pass; only a loop's back
   edge needs another. The ascending sweep this replaced moved reach one
   state per pass: a tagged alternation's N-split spine took ~N passes of
   N-bit ORs over every state — 358 s to compile 10,000 tags (2026-09-28).
   The fixpoint, and so the answer, does not depend on the order."
  (declare (ignore tag-count))
  (let ((reach (make-array n :initial-element 0)))
    (dotimes (i n)
      (let ((tag (and tags (svref tags i))))
        (when tag (setf (aref reach i) (ash 1 (cdr tag))))))
    (loop with changed = t
          while changed
          do (setf changed nil)
             (loop for i from (1- n) downto 0 do
               (let ((before (aref reach i)))
                 (macrolet ((absorb (succ)
                              `(let ((j ,succ))
                                 (when (>= j 0)
                                   (setf (aref reach i)
                                         (logior (aref reach i) (aref reach j)))))))
                   ;; An :accept has no successors; everything else
                   ;; passes its successors' reach upward unchanged.
                   (unless (eq (svref kinds i) :accept)
                     (absorb (aref next1 i))
                     (absorb (aref next2 i))))
                 (unless (= before (aref reach i)) (setf changed t)))))
    reach))

(defun %loop-nesting-depth (kinds next1 next2 n start)
  "Deepest unbounded-loop nesting in the flattened program — the most K
   (COMPILE-UNBOUNDED-LOOP) can reach. :loop-enter's successor is one
   deeper, :loop-exit's one shallower; every other edge, including
   :loop-back's two, stays at its source's depth. The compiler emits
   properly nested loops, so the first depth assigned to a state is its
   only one."
  (if (zerop n)
      0
      (let ((depth (make-array n :element-type 'fixnum :initial-element -1))
            (stack (list start))
            (deepest 0))
        (setf (aref depth start) 0)
        (loop while stack
              do (let* ((i (pop stack))
                        (d (aref depth i))
                        (d1 (case (svref kinds i)
                              (:loop-enter (1+ d))
                              (:loop-exit (max 0 (1- d)))
                              (t d))))
                   (setf deepest (max deepest d1))
                   (flet ((visit (j dj)
                            (when (and (>= j 0) (minusp (aref depth j)))
                              (setf (aref depth j) dj)
                              (push j stack))))
                     (visit (aref next1 i) d1)
                     (visit (aref next2 i) d))))
        deepest)))

(defun %capture-layout (capture-table)
  "(values G S) for the row layout CAPTURE-TABLE (a table, or a state →
   table hash) implies: the largest group count and the largest slot count
   among its tables (N7: tags' rows overlap). 0 0 for NIL."
  (let ((tables (cond ((null capture-table) '())
                      ((hash-table-p capture-table)
                       (loop for table being the hash-values of capture-table
                             collect table))
                      (t (list capture-table)))))
    (values (reduce #'max tables :key #'capture-table-group-count :initial-value 0)
            (reduce #'max tables :key #'capture-table-slot-count :initial-value 0))))

(defun %fill-capture-arrays (states ids capture-table layout-g group-open group-close close-base)
  "Copy each marker state's group numbers into GROUP-OPEN / GROUP-CLOSE and
   its slot pair's row cell into CLOSE-BASE, reading the state's table —
   CAPTURE-TABLE itself, or the state's entry when it is a hash (tagged)."
  (dolist (s states)
    (let ((i (gethash s ids))
          (table (if (hash-table-p capture-table)
                     (gethash s capture-table)
                     capture-table)))
      (when table
        (let ((close (nfa-state-group-end s)))
          (setf (aref group-open i) (nfa-state-group-start s)
                (aref group-close i) close)
          (when (plusp close)
            (setf (aref close-base i)
                  (+ layout-g
                     (* 2 (1- (aref (capture-table-group-slot table) close)))))))))))

(defun %tag-capture-tables (tag-table tag-count capture-table)
  "Per declaration index, the capture table of that tag's pattern — read at
   its ACCEPT state, which the tagged fuser maps like every other state of
   the pattern — or NIL. NIL unless CAPTURE-TABLE is a state hash."
  (when (and tag-table (hash-table-p capture-table))
    (let ((v (make-array (or tag-count 0) :initial-element nil)))
      (maphash (lambda (accept hit)
                 (setf (svref v (cdr hit)) (gethash accept capture-table)))
               tag-table)
      v)))

(defun nfa->thompson-program (start-state &optional tag-table tag-count capture-table tag-starts)
  "Flatten the state graph reachable from START-STATE into arrays.

   The EQ table is a COMPILE-time cost paid once; the simulation never
   hashes. -1 stands for a null successor.

   CAPTURE-TABLE, when given, is either the pattern's CAPTURE-TABLE
   (BUILD-CAPTURE-TABLE) or, for a tagged machine, an EQ hash table from
   each NFA state to its tag's table (states with no entry capture
   nothing). The group markers' numbers are copied into GROUP-OPEN /
   GROUP-CLOSE, each close's slot pair offset into CLOSE-BASE, and the row
   width is G + 2S over the shared layout. Without one the program
   captures nothing. TAG-STARTS, for a tagged machine, lists each pattern's
   branch start state in declaration order."
  (let ((ids (make-hash-table :test 'eq))
        (order '()))
    ;; Ids in PREORDER, next1's whole subtree before next2, from an explicit
    ;; stack: next2 pushed under next1, and a state already numbered when it
    ;; comes off is skipped — the numbering the recursive walk gave. The
    ;; recursion took a frame per state of a next1 chain and exhausted the
    ;; 2 MB control stack at 4,776 states: `\p{Ll}{2385}' (plan-0233 S1).
    (let ((todo (list start-state)))
      (loop while todo
            do (let ((s (pop todo)))
                 (when (and s (not (nth-value 1 (gethash s ids))))
                   (setf (gethash s ids) (hash-table-count ids))
                   (push s order)
                   (push (nfa-state-next2 s) todo)
                   (push (nfa-state-next1 s) todo)))))
    (let* ((states (nreverse order))
           (n (length states))
           (kinds (make-array n :initial-element :match))
           (tests (make-array n :initial-element nil))
           (asserts (make-array n :initial-element nil))
           (next1 (make-array n :element-type 'fixnum :initial-element -1))
           (next2 (make-array n :element-type 'fixnum :initial-element -1))
           (group-open (make-array n :element-type 'fixnum :initial-element 0))
           (group-close (make-array n :element-type 'fixnum :initial-element 0))
           (close-base (make-array n :element-type 'fixnum :initial-element 0)))
      (dolist (s states)
        (let ((i (gethash s ids)))
          (setf (aref kinds i) (nfa-state-kind s)
                (aref tests i) (nfa-state-char-test s)
                (aref asserts i) (nfa-state-assert-kind s)
                (aref next1 i) (let ((x (nfa-state-next1 s)))
                                 (if x (gethash x ids) -1))
                (aref next2 i) (let ((x (nfa-state-next2 s)))
                                 (if x (gethash x ids) -1)))))
      (multiple-value-bind (layout-g layout-s) (%capture-layout capture-table)
      (%fill-capture-arrays states ids capture-table layout-g
                            group-open group-close close-base)
      (let ((tags (when tag-table
                    (let ((v (make-array n :initial-element nil)))
                      (dolist (s states v)
                        (let ((hit (gethash s tag-table)))
                          (when hit (setf (svref v (gethash s ids)) hit))))))))
        (make-thompson-program
          :n n :start (gethash start-state ids)
          :kinds kinds :tests tests :asserts asserts
          :next1 next1 :next2 next2
          :mark-stride (1+ (%loop-nesting-depth kinds next1 next2 n
                                                (gethash start-state ids)))
          :context-asserts (and (find-if (lambda (k) (and k (not (member k '(:start :end)))))
                                         asserts)
                                t)
          :group-open group-open
          :group-close group-close
          :close-base close-base
          :capture-table (and (not (hash-table-p capture-table)) capture-table)
          :tag-tables (%tag-capture-tables tag-table tag-count capture-table)
          :tag-starts (and tag-starts
                           (map '(simple-array fixnum (*)) (lambda (s) (gethash s ids)) tag-starts))
          :group-count layout-g
          :row-width (+ layout-g (* 2 layout-s))
          :tags tags
          :reach (when tags
                   (%compute-reach kinds next1 next2 tags n tag-count))
          :tag-vector (when tags
                        (let ((v (make-array (or tag-count 0)
                                             :initial-element nil)))
                          (dotimes (i n v)
                            (let ((hit (svref tags i)))
                              (when hit (setf (svref v (cdr hit)) (car hit)))))))
          :tag-count (or tag-count 0)
          :charset-sources (%charset-sources states)))))))

(defun %charset-sources (states)
  "STATES' charset sources, or :NONE when some test has none."
  (let ((sources '()))
    (dolist (s states sources)
      (when (nfa-state-char-test s)
        (let ((source (nfa-state-charset s)))
          (unless source (return :none))
          (pushnew source sources :test #'equal))))))

(defun program-alphabet (program)
  "PROGRAM's alphabet, built the first time it is asked for, or NIL when
   compression is off or some test has no charset. A race builds it twice
   and keeps either: both are the same alphabet."
  (let ((alphabet (tp-alphabet program)))
    (if (not (eq alphabet :unbuilt))
        alphabet
        (let* ((sources (tp-charset-sources program))
               (charsets (and *alphabet-compression* (listp sources)
                              (mapcar #'resolve-charset sources)))
               (built (and charsets (notany #'null charsets)
                           (build-alphabet
                            (remove-duplicates
                             ;; a context assert reads the KIND of the characters
                             ;; beside it (search-dfa.lisp): every class one kind
                             (append charsets (and (tp-context-asserts program) (context-charsets)))
                             :test #'equalp)))))
          ;; %PUBLISH's release, written out: the macro is defined below
          (sb-thread:barrier (:write))
          (setf (tp-alphabet program) built)
          built))))

(defconstant +dfa-state-budget+ 512
  "Distinct DFA states cached per compiled regex before the table is
   cleared and rebuilt lazily (RE2's move — see D4 of
   docs/lazy-dfa-scope.md). Subset construction can be exponential on
   adversarial patterns; a cache with no ceiling is the billion-laughs
   lesson ignored. Clearing rather than refusing means a pattern whose
   working set exceeds the cap degrades toward NFA speed instead of
   failing or growing without bound.")

;; The bounded backtracker's switches (bounded.lisp) are defined HERE: THOMPSON-RUN
;; reads *BOUNDED-BACKTRACKER-ENABLED*, and a special first seen after its use
;; compiles as an undeclared free variable that no LET binding reaches. The
;; d16ef5b pre-gate refused it on that WARNING (2026-10-09).
(defvar *bounded-backtracker-enabled* t
  "When true, a grouped run pinned at a known start — an anchored pattern,
   or the start the search DFAs found — tries the bounded backtracker when
   its bitmap fits, before the Pike VM. NIL skips it; capture zones then
   fall back to :native's executor. The answers must be the same, and the
   differential tests compare them.")

(defvar *bounded-capture-zones* t
  "When true, :AUTO sends a capture-zone pattern to :thompson with EXACT
   captures — the bounded backtracker's, or :native's executor when the
   bitmap would not fit — instead of to :native outright, when the
   fallback is :native. Read at ROUTING time.")

(defvar *exact-captures* nil
  "Bound true while :AUTO compiles a capture-zone pattern for :thompson: the
   compiled regex then takes its GROUPS only from a backtracking order — the
   bounded backtracker, or :native's executor (its EXACT companion) when the
   bitmap would not fit — so they are :native's values (bounded.lisp).")

(defstruct compiled-thompson-regex
  "Compiled XPath regex for the state-set simulation."
  (program nil)
  (multiline nil :type boolean)
  (anchored nil :type boolean)
  ;; A scratch simulation, BORROWED for the duration of a match and
  ;; put back afterwards. See THOMPSON-RUN for why it is claimed with
  ;; a CAS rather than simply read: COMPILE-XPATH-REGEX memoises, so
  ;; one compiled regex object is shared by every caller in the image.
  (sim nil)
  ;; Reused decode buffer for the range entry point — borrowed like
  ;; SIM, for the same reason and with the same sharing hazard.
  (scratch nil)
  ;; Lazy DFA (docs/lazy-dfa-scope.md) — a cache of subset-construction
  ;; states, keyed by the set of raw NFA ids they name. NIL until the
  ;; first state is interned, so a regex that never uses the DFA path
  ;; (unanchored, or multiline) never allocates the table.
  (dfa-states nil)
  (dfa-budget +dfa-state-budget+ :type fixnum)
  ;; The interned START state, cached once (review F2), and DROPPED
  ;; whenever the intern table is cleared — see %DFA-INTERN for why a
  ;; root that outlives the clear defeats the budget entirely. Re-interning it
  ;; per call cost 42.6 bytes/call — %DFA-STATE-KEY allocates a
  ;; tp-n-bit key vector even on a hit — which silently regressed the
  ;; 0 bytes/call this backend had the same day it was reported. The
  ;; slot is CLEARED by a budget CLRHASH. It originally survived the
  ;; clear "deliberately", with a comment arguing that was safe because
  ;; the evicted state stays valid — true, and beside the point: a
  ;; valid root keeps the whole walked graph alive, so the clear freed
  ;; nothing. Measured before/after in %DFA-INTERN's comment.
  (dfa-start nil)
  ;; A tagged alternation's plain literals as a trie, and a machine for
  ;; the rest (literal-trie.lisp) — NIL when it has no literals, or is
  ;; untagged. Only the tagged queries read it.
  (literals nil)
  ;; Where an unanchored search's matches can begin (prefilter.lisp), or
  ;; NIL. THOMPSON-RUN skips to it whenever no thread is alive.
  (prefilter nil)
  ;; Every match begins at a line start (AST-LINE-ANCHORED-P): a grouped
  ;; search tries one-pass at each line start (%LINE-START-RUN).
  (line-anchored nil)
  ;; One character class repeated (%AST-CLASS-RUN): a search is a run of
  ;; that class (%CLASS-RUN-SPAN), or NIL.
  (class-run nil)
  ;; An alternation of plain literals: its plan (%AST-LITERAL-SET), then
  ;; once warm its LITERAL-SET (simd-literals.lisp) or :NONE
  ;; (%LITERAL-SET-FOR); NIL for any other pattern. THOMPSON-RUN and
  ;; match-p find its literals by Teddy
  (literal-set nil)
  ;; The prefilter's literals (prefix, inner) as UTF-8 octets, made on the
  ;; first match over octets (%OCTET-LITERALS, search-dfa.lisp): octets
  ;; without one of them have no match
  (octet-literals :unbuilt)
  ;; Every match a prefix, then a literal the prefix cannot hold
  ;; (%AST-REVERSE-INNER, search-dfa.lisp): a search starts from the
  ;; literal, or NIL.
  (reverse-inner nil)
  ;; and another literal of the top-level sequence, the rarest-looking of
  ;; those after the first, which the prefix before it MAY hold
  ;; (%AST-REVERSE-OTHER, search-dfa.lisp): a test for a match starts from
  ;; it where the first literal does not serve, or NIL.
  (reverse-other nil)
  ;; The one-pass engine's state cache (onepass.lisp), NIL until first
  ;; used; ONEPASS-OFF once an input showed the pattern is not one-pass.
  (onepass nil)
  (onepass-off nil)
  ;; whether the program's shape admits one-pass (%ONEPASS-SHAPE-P), or
  ;; :UNKNOWN until first asked
  (onepass-shape :unknown)
  ;; One-pass runs and fallbacks so far, for when to stop trying (onepass.lisp)
  (onepass-runs 0 :type fixnum)
  (onepass-fallbacks 0 :type fixnum)
  ;; The unanchored search's forward and reverse DFAs (search-dfa.lisp), a
  ;; cons once built, and the function that builds the reverse program, or
  ;; NIL when the pattern cannot use them.
  (search nil)
  (search-thunk nil)
  ;; The bounded backtracker's scratch (bounded.lisp), borrowed like SIM.
  (bt nil)
  ;; The cached thread lists a pinned run's groups are read by where it is
  ;; not one-pass (tracked.lisp): their table, NIL until first used;
  ;; TRACKED-OFF once the lists passed their budget; and how many runs
  ;; found no match at the end the search gave them, which should be none.
  (tracked nil)
  (tracked-off nil)
  (tracked-misses 0 :type fixnum)
  ;; WARM-UP (%NOTE-WORK): the characters searched so far, and whether the
  ;; regex has done enough work to repay the search DFAs and an alphabet.
  (work 0 :type fixnum)
  (warm nil)
  ;; For a capture zone compiled under *EXACT-CAPTURES*: the same pattern
  ;; compiled for :native, whose executor answers a run too large for the
  ;; bounded backtracker's bitmap. NIL otherwise.
  (exact nil)
  (pattern "" :type string)
  ;; The slots below are AFTER the rest on purpose, though each belongs
  ;; with one above: put in beside it, they moved every slot after them.
  ;; `^\\p{L}+$` on a short word then read 0.3 to 0.5 ns of its 13 slower
  ;; in four races of four, and level in four more with them here; that is
  ;; at the edge of what those races resolve (2026-10-11). A new slot goes
  ;; here, where it moves nothing.
  ;;
  ;; With REVERSE-OTHER: a character class of that sequence, the
  ;; rarest-looking, chosen on first use (%AST-REVERSE-CLASS,
  ;; search-dfa.lisp): a test for a match starts from its occurrences
  ;; before either literal's, or NIL.
  (reverse-class nil)
  ;; With TRACKED: the same lists seeded at every position, which find a
  ;; match and its groups in one pass (TRACKED-SEARCH): their table; off for
  ;; good past the state budget; and what its matches have been like, the
  ;; characters before them, the characters in them and how many, by which
  ;; a search goes there or to the search DFAs first
  ;; (%TRACKED-SEARCH-WANTED-P)
  (tracked-search nil)
  (tracked-search-off nil)
  (search-gaps 0 :type fixnum)
  (search-lens 0 :type fixnum)
  (search-seen 0 :type fixnum))

;;; ===================================================================
;;; Publication — returning a borrowed resource on a weakly ordered CPU
;;; ===================================================================
;;;
;;; Every shared resource in this file is BORROWED with a CAS (which
;;; SBCL compiles to CASAL on arm64: acquire AND release) and was
;;; RETURNED with a plain SETF — a bare STR, with no release semantics
;;; at all. On x86-64 that is sound, because TSO keeps one core's
;;; stores in program order. On arm64 it is not: the owner's last
;;; writes into the sim's MARKS/GEN/STARTS, or into the scratch
;;; string, may become visible to another core AFTER its store of the
;;; slot pointer does. The next borrower — whose CASAL acquire is
;;; paired with NO release on the other side — takes the resource and
;;; then watches the previous owner's stores land on top of its own.
;;; For the scratch string that is a torn buffer and a wrong verdict;
;;; for the sim it is a stale GEN whose late MARK stores drop a live
;;; thread.
;;;
;;; Found 2026-08-23 by guard17 failing ONCE in a cold clone gate while
;;; another SBCL was loading the machine: 1 wrong in 12,000 on the
;;; range entry — the one check in that guard that reaches
;;; THOMPSON-RUN rather than the DFA — and 0 on the two DFA checks.
;;; Reproduced on an Apple M5 Max (SBCL 2.6.7): two SBCL processes,
;;; each 16 matcher threads + 24 memory-thrashing threads, gave 26
;;; wrong answers in 128,000,000 range-entry matches and 0 in the DFA
;;; path. The borrow side needs nothing (CASAL already acquires), and
;;; readers of a published DFA-STATE are ordered by address
;;; dependency; only the publishing STORE was missing its half of the
;;; pairing. Measured after the fix: see the narrative entry
;;; guard17-range-entry-race-2026-08.

;;; ===================================================================
;;; Warm-up — machinery a regex must earn
;;; ===================================================================
;;;
;;; The search DFAs, and the alphabet every DFA keys by, cost allocation
;;; to build: a reversed program, interned states, charsets. A regex
;;; searched once over a short string never repays it. The cold QT3 regex
;;; sets, where most patterns are compiled and used once, allocated 59%
;;; more on fn/replace (2026-10-09 gate). So a regex counts the characters
;;; it has searched. It becomes WARM after *DFA-WARM-WORK* of them, or at
;;; once on one input of *DFA-WARM-INPUT* or more. Until then it runs the
;;; Pike VM and the anchored DFA keyed by character, as before either
;;; existed. Becoming warm clears the anchored DFA and the one-pass tables
;;; once, so they rebuild with the alphabet.

(defvar *dfa-warm-work* 4096
  "Characters a regex searches before the search DFAs and alphabet are built.")

(defvar *dfa-warm-input* 1024
  "An input at least this long makes a regex warm at once.")

(defun %become-warm (compiled)
  (unless (compiled-thompson-regex-warm compiled)
    (setf (compiled-thompson-regex-warm compiled) t)
    ;; the cold tables were built keyed by character: start them again
    (let ((table (compiled-thompson-regex-dfa-states compiled)))
      (when (and table (plusp (hash-table-count table)))
        (clrhash table)
        (setf (compiled-thompson-regex-dfa-start compiled) nil)))
    (setf (compiled-thompson-regex-onepass compiled) nil)))

(declaim (inline %note-work))

(declaim (inline %note-work))

(defun %note-work (compiled n)
  "Count N characters of search against COMPILED's warm-up."
  (declare (type fixnum n))
  (unless (compiled-thompson-regex-warm compiled)
    (when (or (>= n (the fixnum *dfa-warm-input*))
              (>= (incf (compiled-thompson-regex-work compiled) n) (the fixnum *dfa-warm-work*)))
      (%become-warm compiled))))

(defun %alphabet-for (compiled)
  "The alphabet a DFA state of COMPILED is keyed by: its program's, once
   warm; NIL (keyed by character) before."
  (and (compiled-thompson-regex-warm compiled)
       (program-alphabet (compiled-thompson-regex-program compiled))))

(defmacro %publish (place value)
  "Store VALUE into PLACE with RELEASE semantics: every store this
   thread made before the call is visible to any thread that later
   reads PLACE and acquires — which every reader here does, via CAS or
   a dependent load. VALUE is evaluated BEFORE the barrier, so a value
   that is itself freshly built (a DFA-STATE) is fully written before
   its pointer is published. DMB ISHST on arm64."
  (let ((v (gensym "V")))
    `(let ((,v ,value))
       (sb-thread:barrier (:write))
       (setf ,place ,v))))

;;; ===================================================================
;;; The simulation
;;; ===================================================================
;;;
;;; Two thread lists (current / next), each a dense id vector plus a
;;; count, with a GENERATION-stamped mark array so clearing a list is
;;; incrementing a counter rather than touching N cells. Each thread
;;; carries the position its match STARTED at, which is what lets one
;;; pass answer `where` and not merely `whether`.

(defstruct (tsim (:conc-name ts-))
  (program nil)
  (dense-a #() :type (simple-array fixnum (*)))
  (dense-b #() :type (simple-array fixnum (*)))
  (count-a 0 :type fixnum)
  (count-b 0 :type fixnum)
  (marks #() :type (simple-array fixnum (*)))
  ;; A thread's match start, PARALLEL TO ITS LIST ENTRY: STARTS-A[k]
  ;; belongs to DENSE-A[k]. It was one array indexed by STATE ID and
  ;; shared by both lists, so stepping the current list overwrote the
  ;; start of a thread still waiting at the same state in it —
  ;; `(?:cb)?bd` on "cbd" scanned (0 3) (2026-09-14). A thread is a
  ;; state PLUS its data, and the data rides with the entry, which is
  ;; also where a Pike VM's capture slots have to live.
  (starts-a #() :type (simple-array fixnum (*)))
  (starts-b #() :type (simple-array fixnum (*)))
  ;; Capture ROWS, W words per list entry and parallel to the lists in the
  ;; same way — CAPS-A[k*W .. (k+1)*W) belongs to DENSE-A[k] — plus the
  ;; working ROW the closure writes through and the BEST row of the match
  ;; in hand. All W = 0 for a program that captures nothing.
  (caps-a #() :type (simple-array fixnum (*)))
  (caps-b #() :type (simple-array fixnum (*)))
  (row #() :type (simple-array fixnum (*)))
  (best #() :type (simple-array fixnum (*)))
  ;; The one-pass engine's two working rows (onepass.lisp).
  (op-a #() :type (simple-array fixnum (*)))
  (op-b #() :type (simple-array fixnum (*)))
  ;; The cached thread lists' rows, a row per NFA state and one spare cell
  ;; (tracked.lisp), made by the first run that wants them.
  (tk-rows (make-array 0 :element-type 'fixnum) :type (simple-array fixnum (*)))
  ;; What the closure carries, READ FROM HERE rather than passed: CARRY is
  ;; ROW while THOMPSON-RUN wants groups and NIL at every other moment (so
  ;; the stepper and the DFA, which share borrowed simulations, do no row
  ;; work);
  ;; EMIT-CAPS is the caps array of the list being built. As two more
  ;; arguments on the recursive closure they cost the group-free search
  ;; `[0-9]+` over "abc 42 def" 200 → 250 ns (C1 bench, 2026-09-15).
  (carry nil :type (or null (simple-array fixnum (*))))
  (emit-caps nil :type (or null (simple-array fixnum (*))))
  (gen 0 :type fixnum))

(defun make-simulation (program)
  (let ((n (tp-n program))
        (w (tp-row-width program)))
    (make-tsim :program program
               :dense-a (make-array (max n 1) :element-type 'fixnum)
               :dense-b (make-array (max n 1) :element-type 'fixnum)
               :marks (make-array (max (* n (tp-mark-stride program)) 1)
                                  :element-type 'fixnum :initial-element -1)
               :starts-a (make-array (max n 1) :element-type 'fixnum
                                               :initial-element -1)
               :starts-b (make-array (max n 1) :element-type 'fixnum
                                               :initial-element -1)
               :caps-a (make-array (* (max n 1) w) :element-type 'fixnum :initial-element -1)
               :caps-b (make-array (* (max n 1) w) :element-type 'fixnum :initial-element -1)
               :row (make-array w :element-type 'fixnum :initial-element -1)
               :best (make-array w :element-type 'fixnum :initial-element -1)
               :op-a (make-array w :element-type 'fixnum :initial-element -1)
               :op-b (make-array w :element-type 'fixnum :initial-element -1))))

(declaim (inline %emit-thread))

(defun %emit-thread (sim dense starts count id start)
  "Put state ID on the list at COUNT with its match START and, when
   captures are carried, the path's row (TS-CARRY) into TS-EMIT-CAPS;
   return the new count."
  (declare (type fixnum count id start)
           (type (simple-array fixnum (*)) dense)
           (type (or null (simple-array fixnum (*))) starts))
  (setf (aref dense count) id)
  (when starts (setf (aref starts count) start))
  (let ((row (ts-carry sim)))
    (when row
      (replace (the (simple-array fixnum (*)) (ts-emit-caps sim)) row
               :start1 (* count (length row)))))
  (1+ count))

(declaim (inline %check-loop-context))

(defun %check-loop-context (k stride)
  "Refuse a loop context K the program's nesting cannot hold. K never
   exceeds the nesting %LOOP-NESTING-DEPTH measured; if it did, the mark
   key would land in the NEXT state's row — in bounds, so no array check
   fires, and the closure silently drops live paths (seen with a mutant
   :loop-exit, 2026-09-14). Refused instead."
  (declare (type fixnum k stride))
  (unless (< k stride)
    (error "thompson: loop context K=~d exceeds the program's loop ~
            nesting (mark stride ~d)" k stride)))

(defun %add-thread-fn (sim dense starts count id start pos input len multiline k)
  "Epsilon-closure from ID into DENSE, returning the new COUNT.

   DEPTH-FIRST in next1-before-next2 order, which is what keeps the
   thread list in PRIORITY order and so reproduces the Perl-family
   leftmost-first answer the other backends give.

   STARTS is the array parallel to DENSE (see TSIM) and receives START
   at the same index as the state; NIL for callers that read no start —
   the stepper and the DFA, which are anchored at 0.

   Captures ride in SIM (docs/regex-engine-scope.md C1): TS-CARRY is the
   path's capture row as the closure walks it — group markers write it and
   restore it on return — and an EMITTED state copies it into TS-EMIT-CAPS
   at its list index. CARRY is NIL when nothing is captured, and then no
   row work is done anywhere.

   K is how many innermost loops began their current iteration inside
   this closure (COMPILE-UNBOUNDED-LOOP); every caller starts at 0. An
   epsilon state is marked per (ID, K), because what follows it depends
   on K; a state that is EMITTED — a consuming :match or an :accept — is
   marked per ID alone, so the list holds it once and the first,
   highest-priority path to it wins, with that path's row."
  (declare (type fixnum id start pos len count k)
           (type (simple-array fixnum (*)) dense)
           (type (or null (simple-array fixnum (*))) starts))
  (if (minusp id)
      count
      (let* ((program (ts-program sim))
             (kind (svref (tp-kinds program) id))
             (emits (or (eq kind :accept)
                        (and (eq kind :match) (svref (tp-tests program) id))))
             (stride (tp-mark-stride program))
             (key (+ (* id stride) (if emits 0 k)))
             (marks (ts-marks sim))
             (gen (ts-gen sim)))
        (declare (type fixnum stride key))
        (%check-loop-context k stride)
        (if (= (aref marks key) gen)
            count
            (progn
              (setf (aref marks key) gen)
              (macrolet ((follow (next &optional (k 'k))
                           `(%add-thread-fn sim dense starts count ,next
                                            start pos input len multiline ,k))
                         (emit ()
                           `(%emit-thread sim dense starts count id start)))
                (ecase kind
                  (:split
                   (let ((c (follow (aref (tp-next1 program) id))))
                     (%add-thread-fn sim dense starts c (aref (tp-next2 program) id)
                                     start pos input len multiline k)))
                  (:loop-enter (follow (aref (tp-next1 program) id) (1+ k)))
                  (:loop-exit (follow (aref (tp-next1 program) id) (max 0 (1- k))))
                  (:loop-back
                   ;; K >= 1: this loop's iteration consumed nothing — move on
                   ;; to the loop's exit, as PCRE does. K = 0: begin the next
                   ;; iteration, which starts empty.
                   (if (plusp k)
                       (follow (aref (tp-next2 program) id))
                       (follow (aref (tp-next1 program) id) 1)))
                  (:assert
                   (if (check-assert (svref (tp-asserts program) id)
                                     input pos len multiline)
                       (follow (aref (tp-next1 program) id))
                       count))
                  (:match
                   ;; No char-test means an epsilon transition — the compiler
                   ;; uses bare :match states for group markers and for the
                   ;; empty pattern. A marker writes the row when captures
                   ;; are carried, and is exactly an epsilon when they are not.
                   (cond (emits (emit))
                         ((and (ts-carry sim)
                               (or (plusp (aref (tp-group-open program) id))
                                   (plusp (aref (tp-group-close program) id))))
                          (%thread-through-marker sim dense starts count id
                                                  start pos input len multiline k))
                         (t (follow (aref (tp-next1 program) id)))))
                  (:accept (emit))
                  (:backref
                   ;; Unreachable: refused at compile time. Left as a
                   ;; hard error rather than a silent skip, because a
                   ;; backreference quietly treated as epsilon would make
                   ;; the engine ACCEPT strings the pattern rejects.
                   (error "thompson: backreference reached the simulation")))))))))

(defun %thread-through-marker (sim dense starts count id start pos input len multiline k)
  "A group marker in the capture-carrying closure (%ADD-THREAD-FN). The
   row layout is the capture table's (docs/regex-engine-scope.md, C0 design
   point): cells 0..G-1 hold each group NUMBER's pending start; the pair at
   G + 2(S-1) holds SLOT S's committed (start end). An OPEN sets its pending
   start; a CLOSE commits (pending start, POS) into its group's slot — the
   whole extent at the close, so a shared slot takes the later write. Either
   write is undone when the closure returns, so the next alternative walks
   from the row as it was: the backtracker's save/recurse/restore, applied
   inside a closure. The row a state is EMITTED with is the row at emission,
   copied there."
  (declare (type fixnum count id start pos len k))
  (let* ((program (ts-program sim))
         (row (ts-carry sim))
         (next (aref (tp-next1 program) id))
         (open (aref (tp-group-open program) id))
         (close (aref (tp-group-close program) id)))
    (declare (type fixnum next open close)
             (type (simple-array fixnum (*)) row))
    (flet ((onward ()
             (%add-thread-fn sim dense starts count next
                             start pos input len multiline k)))
      (if (plusp open)
          (let* ((cell (1- open))
                 (old (aref row cell)))
            (setf (aref row cell) pos)
            (prog1 (onward) (setf (aref row cell) old)))
          (let* ((base (aref (tp-close-base program) id))
                 (old-start (aref row base))
                 (old-end (aref row (1+ base))))
            (declare (type fixnum base))
            (setf (aref row base) (aref row (1- close))
                  (aref row (1+ base)) pos)
            (prog1 (onward)
              (setf (aref row base) old-start
                    (aref row (1+ base)) old-end)))))))

(defun %row-groups (program table row &optional (offset 0))
  "The numbered group vector a capture ROW stands for under TABLE (the
   pattern's, or the chosen tag's): index N is group N's slot pair as
   (start . end), each plus OFFSET, or NIL when that slot never committed.
   Slot pairs start after the PROGRAM's pending cells, which for a tagged
   machine is the widest tag's group count, not TABLE's."
  (declare (type (simple-array fixnum (*)) row) (type fixnum offset) (optimize speed))
  (let* ((layout-g (tp-group-count program))
         (group-count (capture-table-group-count table))
         (group-slot (capture-table-group-slot table))
         (groups (make-array (1+ group-count) :initial-element nil)))
    ;; typed: undeclared, each read of the slot table and row was generic,
    ;; 11 ns of a date's 74 (2026-10-10)
    (declare (type fixnum layout-g group-count) (type (simple-array fixnum (*)) group-slot))
    (loop for number of-type fixnum from 1 to group-count
          for base = (+ layout-g (* 2 (1- (aref group-slot number))))
          do (when (>= (aref row base) 0)
               (setf (svref groups number)
                     (cons (+ offset (aref row base))
                           (+ offset (aref row (1+ base)))))))
    groups))

;;; THOMPSON-RUN's per-position work, split out for the CC ratchet and
;;; inlined back: out of line, the calls cost `[0-9]+` over "abc 42 def"
;;; 200 → 305 ns (C1 bench, 2026-09-15). Writing the step's body into
;;; THOMPSON-RUN instead measured no faster than the inline call.
(declaim (inline %earlier-or-longer-p %seed-thread %step-threads))

(defun %earlier-or-longer-p (thread-start pos best-start best-end)
  "Does an accept by a thread starting at THREAD-START, at POS, replace the
   match in hand? Yes when none is in hand, when it starts earlier, or when
   it starts equally and ends later."
  (or (null best-start)
      (< thread-start best-start)
      (and (= thread-start best-start) (> pos (or best-end -1)))))

(defun %seed-thread (sim program clist cstarts ccaps row ccount pos input end multiline
                    &optional (from (tp-start program)))
  "Add a new thread starting at POS to the current list; return its count.
   Re-seeding shares the generation with the surviving threads, so they are
   re-marked first or the closure would think them unvisited. A new thread
   has captured nothing: its row starts unset."
  (declare (type fixnum ccount pos end)
           (type (simple-array fixnum (*)) clist))
  (incf (ts-gen sim))
  (let ((g (ts-gen sim)) (marks (ts-marks sim))
        (stride (tp-mark-stride program)))
    (dotimes (k ccount) (setf (aref marks (* stride (aref clist k))) g)))
  (when row
    (fill row -1)
    (setf (ts-emit-caps sim) ccaps))
  (%add-thread-fn sim clist cstarts ccount from
                  pos pos input end multiline 0))

(defun %step-threads (sim program input pos end multiline
                      clist cstarts ccaps ccount nlist nstarts ncaps
                      row best best-start best-end)
  "Step every live thread of the current list over INPUT[POS], in priority
   order, into the next list. Returns (values ncount best-start best-end).

   An accepting thread outranks everything after it (leftmost-first), so it
   ends the step: it becomes the match in hand when it starts earlier, or
   starts equally and ends later — a later accept can only come from a
   higher-priority thread still running — and its row, when captures are
   carried, becomes BEST. A consuming thread's successors walk from ITS row."
  (declare (type fixnum pos end ccount)
           (type (simple-array fixnum (*)) clist cstarts nlist nstarts))
  (let ((kinds (tp-kinds program))
        (tests (tp-tests program))
        (next1 (tp-next1 program))
        (w (if row (length row) 0))
        (ncount 0))
    (declare (type fixnum w ncount))
    (incf (ts-gen sim))
    (when row (setf (ts-emit-caps sim) ncaps))
    (dotimes (k ccount (values ncount best-start best-end))
      (let ((id (aref clist k))
            (thread-start (aref cstarts k)))
        (if (eq (svref kinds id) :accept)
            (progn
              (when (%earlier-or-longer-p thread-start pos best-start best-end)
                (setf best-start thread-start best-end pos)
                (when best (replace best ccaps :start2 (* k w) :end2 (* (1+ k) w))))
              (return (values ncount best-start best-end)))
            (when (and (< pos end) (funcall (svref tests id) (char input pos)))
              (when row (replace row ccaps :start2 (* k w) :end2 (* (1+ k) w)))
              (setf ncount (%add-thread-fn sim nlist nstarts ncount (aref next1 id)
                                           thread-start (1+ pos) input end multiline 0))))))))

(defmacro %string-cases ((var) &body body)
  "BODY twice: with VAR known to be a (SIMPLE-ARRAY CHARACTER (*)) — the
   string the reader, FORMAT and MAKE-STRING make — and for any other
   SIMPLE-STRING. Declared only SIMPLE-STRING, every SCHAR asks which of
   the two it is reading; a search loop asked it at every character."
  `(if (typep ,var '(simple-array character (*)))
       (let ((,var ,var))
         (declare (type (simple-array character (*)) ,var))
         ,@body)
       (progn ,@body)))

;;; A pattern that is one character class repeated — [a-z]+, \d+, \w+,
;;; \p{L}+, [^,]+, C{n,}, the whole of it or of group 1 — matches the first
;;; run of that class at least n long, all of it: leftmost-first takes the
;;; first start that can match, and greedy the whole run. So the search is
;;; two loops over the input, one past characters outside the class and
;;; one past those in it, with no DFA and no reverse pass. Through the
;;; search DFAs, [a-z]+ over prose cost 78 ns a match (forward 31, reverse
;;; 19, the rest dispatch and the result) where ICU took 63 (2026-10-09).

(defvar *class-run-enabled* t
  "When true, a pattern that is one character class repeated searches as
   a run of that class (%CLASS-RUN-SPAN). NIL leaves it to the engines.")

(defstruct (class-run (:conc-name cr-))
  ;; the class as a compiler charset SOURCE (compile-ast), the fewest
  ;; characters a match takes, and whether group 1 is the whole match
  (source nil)
  (min 1 :type fixnum)
  (group nil)
  ;; built on the first search: the charset, a bit per ASCII code, and past
  ;; ASCII a bit per class of the program's ALPHABET (NIL: no alphabet, so
  ;; the charset is asked)
  (charset nil)
  (ascii nil)                           ; a bit vector, or :NONE: no charset
  ;; with the bits, the ranges NEON finds the class's first character by
  ;; (%CLASS-RANGES, simd-class.lisp), or NIL: a character at a time
  (ranges nil :type (or null (simple-array (unsigned-byte 32) (*))))
  ;; the probe of whether those calls pay (%CLASS-RANGES-PROBE): shared by
  ;; every thread, so only roughly counted, which is all a decision needs
  (probe-calls 0 :type fixnum)
  (probe-chars 0 :type fixnum)
  (alphabet nil)
  (classes :unbuilt)
  ;; for a search over octets (%CLASS-RUN-SPAN-OCTETS): the ASCII codes that
  ;; are NOT in the class, as an OCTET-SKIP, made on its first such search
  (outside nil))

(defun %ast-class-run (ast case-insensitive single-line)
  "A CLASS-RUN when every match of AST is a greedy run of one character
   class at least N >= 1 long — the whole pattern, or group 1 holding all
   of it — else NIL. A character node's charset source is the one
   COMPILE-AST gives it; a node it gives none (a front end's predicate)
   is not a run."
  (labels ((unwrap (node)
             (if (and (rx-sequence-p node) (= 1 (length (rx-sequence-children node))))
                 (unwrap (first (rx-sequence-children node)))
                 node))
           (source (node)
             (cond ((rx-literal-p node) (list :literal (rx-literal-char node) case-insensitive))
                   ((rx-dot-p node) (list :dot (or single-line (rx-dot-single-line-p node))))
                   ((rx-char-class-p node) (list :class node case-insensitive))
                   ((or (rx-property-p node) (rx-xml-class-p node) (rx-shorthand-p node))
                    (list :node node case-insensitive))))
           (run (node group)
             (let ((node (unwrap node)))
               (and (rx-quantifier-p node)
                    (not (rx-quantifier-lazy-p node))
                    (null (rx-quantifier-max node))
                    (>= (rx-quantifier-min node) 1)
                    (let ((source (source (unwrap (rx-quantifier-body node)))))
                      (and source
                           (make-class-run :source source :min (rx-quantifier-min node)
                                           :group group)))))))
    (let ((node (unwrap ast)))
      (if (rx-group-p node)
          (and (= (rx-group-index node) 1) (run (rx-group-body node) t))
          (run node nil)))))

(defun %ast-literal-set (ast case-insensitive)
  "The plan of a LITERAL-SET (simd-literals.lisp), (:PLAN CHAR-LISTS GROUP
   CASE-INSENSITIVE), when every match of AST is one of an alternation of
   plain literals — the whole pattern, or group 1 holding all of it — else
   NIL. %LITERAL-SET-FOR builds the set from it once the regex is warm:
   its case-insensitive spellings ask LITERAL-CHARSET, ~10 us a character,
   and at compile time that cost compiling QT3's 328 patterns 35%
   (2026-10-10). Case-insensitive, a single literal is planned too (σοφία,
   X1); without a case it has a prefix prefilter instead."
  (labels ((unwrap (node)
             (if (and (rx-sequence-p node) (= 1 (length (rx-sequence-children node))))
                 (unwrap (first (rx-sequence-children node)))
                 node))
           (chars (node)
             (cond ((rx-literal-p node) (list (rx-literal-char node)))
                   ((and (rx-sequence-p node) (rx-sequence-children node)
                         (every #'rx-literal-p (rx-sequence-children node)))
                    (mapcar #'rx-literal-char (rx-sequence-children node)))))
           (plan (node group)
             (let ((node (unwrap node)))
               (when (or (rx-alternation-p node) case-insensitive)
                 (let ((char-lists (mapcar (lambda (b) (chars (unwrap b)))
                                           (if (rx-alternation-p node) (rx-alternation-branches node) (list node)))))
                   (and (every #'identity char-lists)
                        (<= (length char-lists) +literal-set-max+)
                        (list :plan char-lists group case-insensitive)))))))
    (let ((node (unwrap ast)))
      (if (rx-group-p node)
          (and (= (rx-group-index node) 1) (plan (rx-group-body node) t))
          (plan node nil)))))

(defun %literal-set-for (compiled)
  "COMPILED's LITERAL-SET, built from its plan (%AST-LITERAL-SET) on the
   first search once it is warm, or NIL: no plan, not yet warm, or a plan
   that makes none (no NEON, a character with many spellings, too many, a
   single spelling). Racing builders make equal sets; the last one stays."
  (let ((ls (compiled-thompson-regex-literal-set compiled)))
    (cond ((literal-set-p ls) ls)
          ((and (consp ls) (compiled-thompson-regex-warm compiled))
           (destructuring-bind (char-lists group case-insensitive) (rest ls)
             (flet ((spellings (chars)
                      ;; the strings CHARS matches: without a case the one;
                      ;; with it, the product of the charsets the compiler
                      ;; gives its characters, NIL past a few a character
                      (if (not case-insensitive)
                          (list (coerce chars 'string))
                          (let ((alternatives
                                  (mapcar (lambda (c)
                                            (let ((cs (literal-charset c case-insensitive)))
                                              (and cs
                                                   (loop for i from 0 below (length cs) by 2
                                                         sum (1+ (- (aref cs (1+ i)) (aref cs i))) into n
                                                         finally (return
                                                                   (and (<= n 4)
                                                                        (loop for i from 0 below (length cs) by 2
                                                                              append (loop for x from (aref cs i) to (aref cs (1+ i))
                                                                                           collect (code-char x)))))))))
                                          chars)))
                            (when (and (every #'identity alternatives)
                                       (<= (reduce #'* (mapcar #'length alternatives)) +literal-set-max+))
                              (let ((strings (list "")))
                                (dolist (alts alternatives strings)
                                  (setf strings (loop for s in strings
                                                      append (loop for c in alts
                                                                   collect (concatenate 'string s (string c))))))))))))
               (let* ((spelled (mapcar #'spellings char-lists))
                      (built (or (and (every #'identity spelled)
                                      ;; a literal's spellings before the next
                                      ;; literal's: the least index is still
                                      ;; the first literal
                                      (let ((strings (reduce #'append spelled)))
                                        (and (> (length strings) 1)
                                             (%make-literal-set strings group))))
                                 :none)))
                 (%publish (compiled-thompson-regex-literal-set compiled) built)
                 (and (literal-set-p built) built)))))
          (t nil))))

(defun %class-run-ascii (run)
  "RUN's bit per ASCII code, built on its first search — the charset and
   ranges set before the bits are published, so a reader of the bits finds
   them — or
   NIL when the class has no charset (a block name only cl-unicode knows,
   \\p{IsEmoticons}): then it is not searched as a run at all."
  (let ((ascii (cr-ascii run)))
    (cond ((simple-bit-vector-p ascii) ascii)
          ((eq ascii :none) nil)
          (t (let ((charset (resolve-charset (cr-source run))))
               (if (null charset)
                   (progn (setf (cr-ascii run) :none) nil)
                   (let ((bits (make-array 128 :element-type 'bit :initial-element 0)))
                     (dotimes (code 128)
                       (when (charset-member-p charset code) (setf (sbit bits code) 1)))
                     (setf (cr-charset run) charset
                           (cr-ranges run) (%class-ranges bits charset))
                     (sb-thread:barrier (:write))
                     (setf (cr-ascii run) bits)
                     bits)))))))

(defun %class-run-wide-p (compiled run ch)
  "Whether CH, past ASCII, is in RUN's class: by its alphabet class (the
   class table, charset.lisp) when the program has an alphabet — every
   class of it lies wholly inside or outside the one charset the program
   tests — else by the charset. Out of line: the run's loops call it only
   past ASCII."
  (let ((classes (cr-classes run)))
    (when (eq classes :unbuilt)
      (let ((alphabet (program-alphabet (compiled-thompson-regex-program compiled))))
        (setf classes
              (and alphabet
                   (let ((bits (make-array (alpha-count alphabet) :element-type 'bit :initial-element 0))
                         (starts (alpha-starts alphabet)))
                     (dotimes (i (length starts) bits)
                       (when (charset-member-p (cr-charset run) (aref starts i))
                         (setf (sbit bits (aref (alpha-classes alphabet) i)) 1))))))
        (setf (cr-alphabet run) alphabet)
        (sb-thread:barrier (:write))
        (setf (cr-classes run) classes)))
    (if classes
        (= 1 (sbit classes (char-class-id (cr-alphabet run) ch)))
        (charset-member-p (cr-charset run) (char-code ch)))))

(defun %class-ranges-probe (run moved)
  "Count a %FIND-IN-RANGES call that moved MOVED characters; at the
   +CLASS-RANGES-PROBE+th, if the calls moved fewer than
   +CLASS-RANGES-MIN-GAP+ on average, the run drops its ranges and goes a
   character at a time from then on, as a class with none does."
  (declare (type class-run run) (type fixnum moved))
  (let ((calls (cr-probe-calls run)))
    (when (< calls +class-ranges-probe+)
      (setf (cr-probe-calls run) (1+ calls))
      (incf (cr-probe-chars run) moved)
      (when (and (= (1+ calls) +class-ranges-probe+)
                 (< (cr-probe-chars run) (* +class-ranges-min-gap+ +class-ranges-probe+)))
        (setf (cr-ranges run) nil)))))

(defun %class-run-span (compiled run ascii input start end)
  "(values s e) of the leftmost run of RUN's class in INPUT[START, END) at
   least its MIN long, the whole run; (values nil nil) when there is none.
   ASCII is RUN's bits (%CLASS-RUN-ASCII), which the caller has already
   asked for: asking twice a match cost [a-z]+ over prose 6% (2026-10-10)."
  (declare (type class-run run) (type simple-bit-vector ascii) (type simple-string input)
           (type fixnum start end) (optimize speed))
  (let ((min (cr-min run))
        (ranges (cr-ranges run))
        (pos start))
    (declare (type fixnum min pos))
    (flet ((in-p (ch)
             (let ((code (char-code ch)))
               (if (< code 128)
                   (= 1 (sbit ascii code))
                   (%class-run-wide-p compiled run ch)))))
      (declare (inline in-p))
      (%string-cases (input)
        (loop
          (if (and ranges (typep input '(simple-array character (*))) (<= end (length input)))
              ;; the next few characters one at a time (+CLASS-RANGES-NEAR+),
              ;; then NEON to the next candidate (simd-class.lisp): one in an
              ;; ASCII range is a member; one past ASCII only may be, and
              ;; the stretch past ASCII it opens goes a character at a
              ;; time, or CJK text would ask NEON at every character
              ;; — each character asked once: past ASCII the asking is a
              ;; class lookup, and asked twice it cost French 5%
              (block skip
                (loop
                  (let ((near (min end (+ pos +class-ranges-near+))))
                    (declare (type fixnum near))
                    (loop (when (>= pos near) (return))
                          (when (in-p (schar input pos)) (return-from skip))
                          (incf pos)))
                  (when (>= pos end) (return-from skip))
                  (let ((from pos))
                    (setf pos (or (%find-in-ranges ranges input pos end) end))
                    (when (< (cr-probe-calls run) +class-ranges-probe+)
                      (%class-ranges-probe run (- pos from))))
                  (when (or (>= pos end) (< (char-code (schar input pos)) 128))
                    (return-from skip))
                  (loop (when (or (>= pos end) (< (char-code (schar input pos)) 128)) (return))
                        (when (in-p (schar input pos)) (return-from skip))
                        (incf pos))))
              (loop while (and (< pos end) (not (in-p (schar input pos))))
                    do (incf pos)))
          (when (>= pos end) (return (values nil nil)))
          (let ((s pos))
            (declare (type fixnum s))
            (loop do (incf pos)
                  while (and (< pos end) (in-p (schar input pos))))
            (when (>= (- pos s) min) (return (values s pos)))))))))

(defun %class-run-span-octets (compiled run ascii buffer start end)
  "%CLASS-RUN-SPAN over UTF-8 octets, (values s e handled-p), S and E
   indexes into BUFFER: the leftmost run of RUN's class in BUFFER[START,
   END) at least its MIN characters long, the whole run. An octet under 128
   is asked of ASCII, RUN's bits; a longer sequence is decoded and asked as
   a character past ASCII is (%CLASS-RUN-WIDE-P).

   Between runs, the next +CLASS-RANGES-NEAR+ octets are asked one at a
   time, where the next member mostly is; past them the ASCII octets
   outside the class are passed sixteen at a time (%SKIP-OCTETS, of a set
   made on the run's first search here), which stops at a member or at an
   octet past ASCII, and the asking goes on from there.

   HANDLED-P is NIL when a sequence runs past END: the caller decodes."
  (declare (type class-run run) (type simple-bit-vector ascii)
           (type (simple-array (unsigned-byte 8) (*)) buffer)
           (type fixnum start end) (optimize speed))
  (let ((min (cr-min run))
        (outside (or (cr-outside run)
                     (let ((fresh (make-octet-skip (bit-not ascii) nil)))
                       (%publish (cr-outside run) fresh)
                       fresh)))
        (pos start))
    (declare (type fixnum min pos))
    (macrolet ((member-at (width)
                 ;; whether the character at POS is in the class, WIDTH set
                 ;; to its octets; out of the function where they pass END
                 `(let ((b (aref buffer pos)))
                    (if (< b 128)
                        (progn (setf ,width 1) (= 1 (sbit ascii b)))
                        (progn
                          (setf ,width (cond ((< b #xE0) 2) ((< b #xF0) 3) (t 4)))
                          (when (> (+ pos ,width) end)
                            (return-from %class-run-span-octets (values nil nil nil)))
                          (%class-run-wide-p compiled run (%utf8-char-at buffer pos)))))))
      (let ((width 1))
        (declare (type fixnum width))
        (loop
          ;; to the next member
          (block gap
            (loop
              (let ((near (min end (+ pos +class-ranges-near+))))
                (declare (type fixnum near))
                (loop (when (>= pos near) (return))
                      (when (member-at width) (return-from gap))
                      (incf pos width)))
              (when (>= pos end) (return-from gap))
              (setf pos (%skip-octets outside buffer pos end))
              (when (>= pos end) (return-from gap))))
          (when (>= pos end) (return (values nil nil t)))
          ;; the run from there, its characters counted
          (let ((s pos) (count 0))
            (declare (type fixnum s count))
            (loop do (incf pos width) (incf count)
                  while (and (< pos end) (member-at width)))
            (when (>= count min) (return (values s pos t)))))))))

;;; A line-anchored pattern's match begins at a line start, so a grouped
;;; search need not find its span first: one-pass from each line start in
;;; turn, the first that matches being the leftmost, gives the span and the
;;; groups in one pass over the match. Through the search DFAs, the forward
;;; pass reads the gap and the match, the reverse reads the match again, and
;;; one-pass a third time: a multiline ^\s*(\w+): scan of 4,000 log lines
;;; took ~320 ns a match that way (2026-10-09).
;;;
;;; But only while matches are near. Where they are rare the search DFAs
;;; skip the lines between, with a prefilter, faster than one-pass can
;;; refuse them one by one: tried at every line, ^(a) over 20,000 empty
;;; lines took 0.41 ms against their 0.014. So after +LINE-START-TRIES+
;;; refusals the run hands the rest of the search to them.

(defconstant +line-start-tries+ 4)

(defun %line-start-run (compiled input start end)
  "(values match-start match-end groups resume): THOMPSON-RUN's grouped
   answer for a line-anchored COMPILED, one-pass tried at each position in
   [START, END] that begins a line, up to +LINE-START-TRIES+ of them.
   RESUME, when one-pass fell back or the tries ran out, is where the
   search must go on another way; no match starts before it."
  (declare (type simple-string input) (type fixnum start end) (optimize speed))
  (let ((p start) (tries 0))
    (declare (type fixnum p tries))
    (loop
      ;; a line begins after a newline, #x0A only (CHECK-ASSERT, F&O 3.1
      ;; §5.6.2.1; cl-ppcre's multiline ^ likewise)
      (when (or (zerop p) (char= (schar input (1- p)) #\Newline))
        (multiple-value-bind (ms me groups) (onepass-run compiled input p end)
          (cond ((eq ms :fallback) (return (values nil nil nil p)))
                (ms (return (values ms me groups nil)))
                ;; every line start before P + 1 has been tried
                ((>= (incf tries) +line-start-tries+)
                 (return (if (< p end) (values nil nil nil (1+ p)) (values nil nil nil nil)))))))
      ;; the next newline, several characters at a time where sb-simd is
      ;; (simd.lisp); a character at a time this was 13 of a log line's
      ;; 63 ns (2026-10-10)
      (let ((i (%find-char (char-code #\Newline) input p end)))
        (if i
            (setf p (1+ (the fixnum i)))
            (return (values nil nil nil nil)))))))

(defun thompson-run (compiled input start end &optional want-groups pinned limit)
  "(values match-start match-end groups) or (values nil nil nil).

   GROUPS is the numbered group vector (index N = group N's (start . end)
   or NIL) when WANT-GROUPS is true and the program carries captures, and
   NIL otherwise — built HERE, before the borrowed simulation is published
   back, because the best row lives in it and another thread may take it
   the moment it is. A caller that reads only the span (match-p, the range
   entry) leaves WANT-GROUPS false and the run does no row work at all:
   guard 15 caught the first cut consing a group vector per hit for a
   match-p that threw it away.

   fn:matches and fn:replace are unanchored SEARCHES (see
   XPATH-REGEX-MATCH-P's contract, corrected 2026-08-20), so by default
   a new thread is seeded at every position. When the PATTERN is
   start-anchored, however, no match can begin anywhere but START, and
   seeding elsewhere buys a full epsilon closure per position for an
   assertion guaranteed to fail.

   The simulation is BORROWED (%BORROW-SIM: CAS out of the compiled object,
   losers allocate their own) because COMPILE-XPATH-REGEX memoises into a
   global cache and one compiled regex is shared by every caller; allocating
   it per call cost 974 bytes and was the whole of the short-string loss.

   An anchored run that wants its groups tries the one-pass engine first
   (onepass.lisp), and comes here only when the input is not one-pass.

   An unanchored run goes to the search DFAs (search-dfa.lisp) where the
   pattern allows: the forward DFA finds the match's end, the reverse its
   start, and a run PINNED at that start — seeded there only, as if the
   pattern were anchored — finds its groups when they are wanted. LIMIT,
   for a pinned run, is the end the search already found: the bounded
   backtracker consumes nothing past it (bounded.lisp).

   A capture zone compiled for EXACT captures takes its span from the
   engines here, and its groups only from a backtracking order."
  (declare (type simple-string input) (type fixnum start end))
  (unless pinned (%note-work compiled (- end start)))
  (when (and want-groups (not pinned) (compiled-thompson-regex-exact compiled))
    (multiple-value-bind (s e) (thompson-run compiled input start end nil)
      (return-from thompson-run
        (if s (%exact-groups compiled input s e end) (values nil nil nil)))))
  (let* ((run (compiled-thompson-regex-class-run compiled))
         (ascii (and run (not pinned) *class-run-enabled* (%class-run-ascii run))))
    (when ascii
      (multiple-value-bind (s e) (%class-run-span compiled run ascii input start end)
        (return-from thompson-run
          (cond ((null s) (values nil nil nil))
                ((and want-groups (cr-group run)) (values s e (vector nil (cons s e))))
                (t (values s e nil)))))))
  ;; an alternation of plain literals: the first of them, by Teddy
  ;; (simd-literals.lisp)
  (let ((ls (and (not pinned) *literal-set-enabled* (compiled-thompson-regex-literal-set compiled)
                 (%literal-set-for compiled))))
    (when ls
      (multiple-value-bind (s index) (%literal-set-find ls input start end)
        (return-from thompson-run
          (if (null s)
              (values nil nil nil)
              (let ((e (+ s (length (the simple-string (svref (ls-lits ls) index))))))
                (if (and want-groups (ls-group ls))
                    (values s e (vector nil (cons s e)))
                    (values s e nil))))))))
  (when (and want-groups (not pinned) (compiled-thompson-regex-line-anchored compiled)
             (%onepass-eligible-p compiled t))
    (multiple-value-bind (ms me groups resume) (%line-start-run compiled input start end)
      (if resume
          ;; no match starts before RESUME: the rest is the search DFAs'
          (setf start resume)
          (return-from thompson-run (values ms me groups)))))
  ;; the search DFAs refuse an anchored regex (%SEARCH-DFAS): not asked, the
  ;; asking was 4 ns of a date's 74 (2026-10-10)
  ;; matches that come close together, their groups the cached lists' to
  ;; read: found and read in one pass (TRACKED-SEARCH, tracked.lisp)
  (when (and want-groups (not pinned)
             (not (compiled-thompson-regex-tracked-search-off compiled))
             (%tracked-search-usable-p compiled)
             (%tracked-search-wanted-p compiled))
    (multiple-value-bind (ms me groups) (tracked-search compiled input start end)
      (unless (eq ms :fallback)
        (return-from thompson-run (values ms me groups)))))
  (unless (or pinned (compiled-thompson-regex-anchored compiled))
    (multiple-value-bind (s e handled) (search-dfa-span compiled input start end)
      (when handled
        ;; what TRACKED-SEARCH's matches would have been like, while it is
        ;; not asked: for a regex it has searched for (its table is made by
        ;; its first search), which is one load to ask
        (when (and s want-groups (compiled-thompson-regex-tracked-search compiled)
                   (%tracked-search-usable-p compiled))
          (%tracked-search-note compiled (- (the fixnum s) start) (- (the fixnum e) (the fixnum s))))
        (return-from thompson-run
          (cond ((null s) (values nil nil nil))
                ((and want-groups
                      (tp-capture-table (compiled-thompson-regex-program compiled))
                      (plusp (tp-row-width (compiled-thompson-regex-program compiled))))
                 ;; from where the literal is, where the groups allow it
                 ;; (search-dfa.lisp); else the pinned capture pass
                 (let ((groups (%literal-groups compiled input s e)))
                   (if groups
                       (values s e groups)
                       (thompson-run compiled input s end t t e))))
                (t (values s e nil)))))))
  (when (and want-groups (%onepass-eligible-p compiled pinned))
    (multiple-value-bind (ms me groups) (onepass-run compiled input start end)
      (unless (eq ms :fallback)
        (return-from thompson-run (values ms me groups)))))
  ;; not one-pass here, or not any more: the Pike VM's own steps, kept
  ;; (tracked.lisp), before the backtracker, which walks a state at a time
  (when (and want-groups
             (or pinned (compiled-thompson-regex-anchored compiled))
             (%tracked-eligible-p compiled))
    (multiple-value-bind (ms me groups) (tracked-run compiled input start end limit)
      (unless (eq ms :fallback)
        (return-from thompson-run (values ms me groups)))))
  (when (and want-groups *bounded-backtracker-enabled*
             (or pinned (compiled-thompson-regex-anchored compiled))
             (tp-capture-table (compiled-thompson-regex-program compiled))
             (plusp (tp-row-width (compiled-thompson-regex-program compiled))))
    (multiple-value-bind (ms me groups) (bounded-run compiled input start end (or limit end))
      (unless (eq ms :too-big)
        (return-from thompson-run (values ms me groups)))))
  (let* ((program (compiled-thompson-regex-program compiled))
         (multiline (compiled-thompson-regex-multiline compiled))
         (anchored (or pinned (compiled-thompson-regex-anchored compiled)))
         (prefilter (and (not anchored) (compiled-thompson-regex-prefilter compiled)))
         (hint (list nil))
         (sim (%borrow-sim compiled program))
         ;; Captures: NIL rows when unwanted, when W = 0, or on a tagged
         ;; machine (no single numbering — LEX-TOKEN reads its tags' groups),
         ;; so the closure and the step do no row work at all.
         (w (tp-row-width program))
         (row (and want-groups (tp-capture-table program) (plusp w) (ts-row sim)))
         (best (and row (ts-best sim)))
         (groups nil)
         (best-start nil) (best-end nil)
         (pos start))
    (declare (type fixnum pos w) (dynamic-extent hint))
    (let ((clist (ts-dense-a sim)) (cstarts (ts-starts-a sim)) (ccount 0)
          (ccaps (and row (ts-caps-a sim)))
          (nlist (ts-dense-b sim)) (nstarts (ts-starts-b sim))
          (ncaps (and row (ts-caps-b sim))))
      (declare (type fixnum ccount)
               (type (simple-array fixnum (*)) clist cstarts nlist nstarts))
      (setf (ts-carry sim) row)
      ;; ONE loop, EXPANDED TWICE: with CAPTURES nil every row form is a
      ;; constant NIL and compiles away, so a run that carries nothing pays
      ;; for no capture test at any position. Tested per position instead,
      ;; they cost `[0-9]+` over "abc 42 def" 200 → 240 ns (C1, 2026-09-15).
      (macrolet ((search-loop (captures)
                   (flet ((cap (form) (and captures form)))
                     `(loop
                        ;; Nothing alive and nothing in hand: no match can
                        ;; start before the prefilter's next candidate, so
                        ;; go there — or stop, when there is none.
                        (when (and prefilter (zerop ccount) (null best-start)
                                   (not (prefilter-idle-p prefilter pos hint)))
                          (let ((next (prefilter-next prefilter input pos end hint)))
                            (if next (setf pos next) (return))))
                        ;; Seed a new thread at POS unless a match is in hand
                        ;; (a later start could never be leftmost) or the
                        ;; caller pinned the start.
                        (when (and (null best-start) (or (not anchored) (= pos start)))
                          (setf ccount (%seed-thread sim program clist cstarts
                                                     ,(cap 'ccaps) ,(cap 'row) ccount
                                                     pos input end multiline)))
                        ;; An EMPTY list is not failure while the search is
                        ;; still unanchored — nothing can start HERE, and the
                        ;; next position has not been tried (returning on it
                        ;; made `$` against "abc" report no match). Stop early
                        ;; once a match is in hand and nothing runs, or when
                        ;; the pattern is anchored: its one seed has been
                        ;; planted, so an empty list stays empty (a 4,000-char
                        ;; reject walked to the end).
                        (when (and (zerop ccount) (or best-start anchored)) (return))
                        (multiple-value-bind (ncount new-start new-end)
                            (%step-threads sim program input pos end multiline
                                           clist cstarts ,(cap 'ccaps) ccount
                                           nlist nstarts ,(cap 'ncaps)
                                           ,(cap 'row) ,(cap 'best) best-start best-end)
                          (setf best-start new-start best-end new-end)
                          (when (>= pos end) (return))
                          (incf pos)
                          (rotatef clist nlist)
                          (rotatef cstarts nstarts)
                          ,@(and captures '((rotatef ccaps ncaps)))
                          (setf ccount ncount))))))
        (if row (search-loop t) (search-loop nil))))
    (when (and best best-start)
      (setf groups (%row-groups program (tp-capture-table program) best)))
    ;; CARRY is NIL outside a grouped run: the stepper and the DFA close
    ;; over borrowed simulations too. A stale CARRY would not change an
    ;; answer — every caps row is written at emission before it is read —
    ;; but they would pay for row copies nobody reads.
    (setf (ts-carry sim) nil (ts-emit-caps sim) nil)
    ;; Return the scratch to the slot. GEN is deliberately NOT reset: it
    ;; only ever increments, so marks left by a previous run are always
    ;; strictly less than the current generation — PROVIDED the next
    ;; borrower sees this run's final GEN and MARKS before it sees the
    ;; slot, which %PUBLISH's release barrier guarantees (see its header).
    (%publish (compiled-thompson-regex-sim compiled) sim)
    (if best-start (values best-start best-end groups) (values nil nil nil))))

;;; ===================================================================
;;; Backend registration
;;; ===================================================================

(defun compile-thompson-regex-from-ast (ast group-count pattern
                                        &key case-insensitive multiline single-line
                                          anchored-run)
  "A COMPILED-THOMPSON-REGEX from an already-parsed AST, carrying captures
   through the AST's CAPTURE-TABLE — the :thompson compile step taken apart
   from the XPath parser, as COMPILE-NFA-REGEX-FROM-AST is for :native, so a
   front end that names groups compiles through the same path."
  ;; REFUSED, not approximated. A backreference is not a regular
  ;; language and no state-set simulation can express one; treating
  ;; it as anything else would make this backend answer differently
  ;; from every other, silently. The house rule throughout this
  ;; codebase is that not modelling a thing is fine and silently not
  ;; modelling it is misreading.
  (when (ast-has-backrefs ast)
    (error "XPath regex: backreferences are not supported by the ~
            :thompson backend (not a regular language); use :pcre2, ~
            :ppcre or :native"))
  (check-nfa-size ast pattern)
  (when multiline (transform-anchors-multiline ast))
  ;; a state-set simulation cannot count: unrolled, even for a run
  ;; delegated from inside a :native compile
  (let* ((frag (let ((*counting-compile* nil))
                 (compile-ast ast case-insensitive single-line)))
         (accept (make-nfa-state :kind :accept)))
    (setf (nfa-state-next1 (nfa-fragment-accept frag)) accept)
    (let ((program (nfa->thompson-program (nfa-fragment-start frag) nil nil
                                          (build-capture-table ast group-count))))
    (make-compiled-thompson-regex
      :program program
      :multiline multiline
      :anchored (ast-start-anchored-p ast)
      ;; ANCHORED-RUN: a delegated run (delegate.lisp), only ever matched
      ;; at one position, so neither is ever used
      :prefilter (and (not anchored-run) (literal-prefilter ast case-insensitive))
      :line-anchored (and (not anchored-run) (not (ast-start-anchored-p ast))
                          (ast-line-anchored-p ast) t)
      :class-run (and (not anchored-run) (%ast-class-run ast case-insensitive single-line))
      :literal-set (and (not anchored-run) (%ast-literal-set ast case-insensitive))
      :reverse-inner (and (not anchored-run) (not (ast-start-anchored-p ast))
                          (%ast-reverse-inner ast case-insensitive single-line))
      :reverse-other (and (not anchored-run) (not (ast-start-anchored-p ast))
                          (%ast-reverse-other ast case-insensitive single-line))
      :reverse-class (and (not anchored-run) (not (ast-start-anchored-p ast))
                          (%ast-reverse-class ast case-insensitive single-line))
      :search-thunk (and (not anchored-run)
                         (search-dfa-reverse-thunk ast case-insensitive single-line program multiline
                                                   (ast-start-anchored-p ast)))
      :exact (and *exact-captures*
                  (compile-nfa-regex-from-ast ast group-count pattern
                                              :case-insensitive case-insensitive
                                              :multiline multiline
                                              :single-line single-line))
      :pattern pattern))))

(defun %match-p-span (cr s end)
  "Whether CR matches anywhere in S[0, END): the anchored DFA where it
   serves, else the search DFAs, else the Pike VM. The string entry and the
   range entry both come here, so a UTF-8 range takes the same fast path a
   string does."
  (declare (type simple-string s) (type fixnum end))
  (%note-work cr end)
  ;; an alternation of plain literals: whether any is there, by Teddy
  (let ((ls (and *literal-set-enabled* (compiled-thompson-regex-literal-set cr)
                 (%literal-set-for cr))))
    (when ls
      (return-from %match-p-span (and (%literal-set-find ls s 0 end) t))))
  (if (%dfa-eligible-p cr)
      (%dfa-match-p cr s end)
      (multiple-value-bind (hit handled) (search-dfa-match-p cr s 0 end)
        (if handled
            hit
            (multiple-value-bind (ms me) (thompson-run cr s 0 end)
              (declare (ignore me))
              (not (null ms)))))))

(defmethod xpath-regex-scan ((cr compiled-thompson-regex) input &key (start 0))
  "The first match at or after START, with its groups: the Pike VM's
   capture rows (docs/regex-engine-scope.md C1) give the numbered vector,
   and the result carries the program's CAPTURE-TABLE for MATCH-CAPTURE.
   Until C1 this backend returned the span with an empty group vector."
  (let ((s (coerce input 'simple-string))
        (program (compiled-thompson-regex-program cr)))
    (multiple-value-bind (ms me groups) (thompson-run cr s start (length s) t)
      (when ms
        (make-match-result :start ms :end me
                           :groups (or groups (make-array 1 :initial-element nil))
                           :table (tp-capture-table program))))))

(defmethod xpath-regex-scan-all ((cr compiled-thompson-regex) input)
  (let* ((s (coerce input 'simple-string))
         (len (length s))
         (table (tp-capture-table (compiled-thompson-regex-program cr)))
         ;; collected at the tail, in order: no NREVERSE pass at the end
         (head (list nil))
         (tail head)
         (pos 0)
         (run (compiled-thompson-regex-class-run cr))
         ;; THOMPSON-RUN's class-run test, once a scan, not once a match
         (ascii (and run *class-run-enabled* (not (compiled-thompson-regex-exact cr))
                     (%class-run-ascii run))))
    (declare (type fixnum len pos))
    (flet ((emit (ms me groups)
             (setf tail (setf (cdr tail)
                              (list (make-match-result :start ms :end me :groups groups :table table))))))
      (declare (inline emit))
      (if ascii
          ;; a class run: its spans straight from %CLASS-RUN-SPAN. Through
          ;; THOMPSON-RUN each cost 6 ns more, and [a-z]+ over prose has
          ;; 18,000 (2026-10-10). Its work counted as THOMPSON-RUN counts
          ;; it, so the warm-up comes when it did; a run is never empty, so
          ;; the next search starts at the match's end.
          (loop
            (%note-work cr (- len pos))
            (multiple-value-bind (ms me) (%class-run-span cr run ascii s pos len)
              (unless ms (return))
              (emit ms me (if (cr-group run) (vector nil (cons ms me)) (vector nil)))
              (setf pos me)))
          (loop while (<= pos len)
                do (multiple-value-bind (ms me groups) (thompson-run cr s pos len t)
                     (if (null ms)
                         (return)
                         (progn
                           (emit ms me (or groups (make-array 1 :initial-element nil)))
                           ;; Step over a zero-width match from its OWN
                           ;; position — the defect fixed in the other two
                           ;; backends the same day, not reintroduced here.
                           (setf pos (if (= ms me) (1+ me) me))))))))
    (cdr head)))

;;; ===================================================================
;;; Range entry — matching UTF-8 octets without building a string
;;; ===================================================================
;;;
;;; The default method on XPATH-REGEX-MATCH-RANGE-P decodes into a
;;; fresh string and delegates, which is correct and costs the ~120-130
;;; ns / ~570 B this entry point exists to remove. This override
;;; decodes into a REUSED scratch string borrowed the same way the
;;; simulation is, so the steady-state allocation is zero.
;;;
;;; WHY NOT A BYTE-LEVEL AUTOMATON, which would skip decoding
;;; altogether: the compiler's char-tests are closures over CHARACTERS,
;;; so a byte automaton means a second compiler, and D1 of the scope
;;; brief put that behind a measurement. Decoding into a reused buffer
;;; removes the allocation half of the tax now; whether the remaining
;;; decode half is worth a byte-level pass is a question for numbers,
;;; not for ambition.

(defun %borrow-scratch (compiled needed)
  "The scratch string, BORROWED out of the slot for the duration of one
   decode — same CAS discipline as %BORROW-SIM, and for the identical
   reason: the compiled regex is globally memoised, so this string is
   shared by every caller in the image. A plain read-modify-write
   handed the SAME mutable string to two concurrent
   XPATH-REGEX-MATCH-RANGE-P calls, which then decoded into it at the
   same time — a torn buffer, and a WRONG MATCH RESULT, not merely a
   slow one. Found during the routing/threading scoping pass (2026-08-
   20): the two prior reviews of this file both scoped to the DFA and
   missed it, because this function predates the DFA by one stage.

   The loser allocates its own string rather than waiting, exactly as
   %BORROW-SIM's loser allocates its own simulation — cheap, since a
   fresh string of the right size is the whole cost, and correct is
   correct regardless of how rare the race is."
  (let ((cached (compiled-thompson-regex-scratch compiled)))
    (if (and cached (>= (length cached) needed)
             (eq cached (sb-ext:compare-and-swap
                         (compiled-thompson-regex-scratch compiled) cached nil)))
        cached
        (make-string (max needed 64)))))

(defun %return-scratch (compiled scratch)
  "Release-published: the decode's stores into SCRATCH must be visible
   before the slot is — see %PUBLISH. A plain SETF here was the
   2026-08-23 torn-buffer race guard17 caught under load."
  (%publish (compiled-thompson-regex-scratch compiled) scratch))

(defun %decode-utf8-into (buffer start end scratch)
  "Decode BUFFER[START,END) into SCRATCH. Returns the character count.

   ASCII — which is every XSD date, number, name and enumeration — is
   one compare and one CODE-CHAR per byte. The multi-byte branches are
   the same arithmetic the scanner's %UTF8-CHAR does; they are repeated
   rather than shared because /regex must not depend on /dom, whose
   copy lives there. A dependency edge in that direction would put the
   regex engine downstream of the XML tree, which is backwards."
  (declare (type fixnum start end) (type simple-string scratch))
  ;; The usual buffer is a simple octet vector: decode it with its type
  ;; known, so each AREF is a load and not a generic dispatch — 2 KB of CJK
  ;; decoded in ~4 µs, about what matching it took (2026-10-09). Any other
  ;; vector of octets takes the generic loop below.
  (when (typep buffer '(simple-array (unsigned-byte 8) (*)))
    (return-from %decode-utf8-into (%decode-utf8-octets buffer start end scratch)))
  (let ((i start) (n 0))
    (declare (type fixnum i n))
    (loop while (< i end)
          do (let ((b (aref buffer i)))
               (declare (type (unsigned-byte 8) b))
               (multiple-value-bind (code width)
                   (cond ((< b #x80) (values b 1))
                         ((< b #xE0) (values (logior (ash (logand b #x1F) 6)
                                                     (logand (aref buffer (+ i 1)) #x3F))
                                             2))
                         ((< b #xF0) (values (logior (ash (logand b #x0F) 12)
                                                     (ash (logand (aref buffer (+ i 1)) #x3F) 6)
                                                     (logand (aref buffer (+ i 2)) #x3F))
                                             3))
                         (t (values (logior (ash (logand b #x07) 18)
                                            (ash (logand (aref buffer (+ i 1)) #x3F) 12)
                                            (ash (logand (aref buffer (+ i 2)) #x3F) 6)
                                            (logand (aref buffer (+ i 3)) #x3F))
                                    4)))
                 (setf (schar scratch n) (code-char code))
                 (incf n)
                 (incf i width))))
    n))

(defun %decode-utf8-octets (buffer start end scratch)
  "%DECODE-UTF8-INTO for a simple octet vector, its type declared."
  (declare (type (simple-array (unsigned-byte 8) (*)) buffer)
           (type fixnum start end) (type simple-string scratch)
           (optimize speed))
  (let ((i start) (n 0))
    (declare (type fixnum i n))
    (loop while (< i end)
          do (let ((b (aref buffer i)))
               (cond ((< b #x80)
                      (setf (schar scratch n) (code-char b))
                      (incf i))
                     ((< b #xE0)
                      (setf (schar scratch n)
                            (code-char (logior (ash (logand b #x1F) 6) (logand (aref buffer (+ i 1)) #x3F))))
                      (incf i 2))
                     ((< b #xF0)
                      (setf (schar scratch n)
                            (code-char (logior (ash (logand b #x0F) 12)
                                               (ash (logand (aref buffer (+ i 1)) #x3F) 6)
                                               (logand (aref buffer (+ i 2)) #x3F))))
                      (incf i 3))
                     (t
                      (setf (schar scratch n)
                            (code-char (logior (ash (logand b #x07) 18)
                                               (ash (logand (aref buffer (+ i 1)) #x3F) 12)
                                               (ash (logand (aref buffer (+ i 2)) #x3F) 6)
                                               (logand (aref buffer (+ i 3)) #x3F))))
                      (incf i 4)))
               (incf n)))
    n))

(defun %match-range-decoded (cr buffer start end)
  "Whether CR matches anywhere in the UTF-8 octets BUFFER[START, END), by
   decoding them into CR's scratch string and asking as a string is asked
   (%MATCH-P-SPAN): the range entry's answer, and the range matcher's,
   for what cannot be read where it lies."
  (let* ((span (- end start))
         (scratch (%borrow-scratch cr span))
         (count (%decode-utf8-into buffer start end scratch)))
    ;; The scratch is longer than the decoded text whenever multi-byte
    ;; sequences collapsed, so the match is bounded by COUNT rather than
    ;; by the buffer's length — matching past it would see stale
    ;; characters from an earlier, longer value.
    ;;
    ;; The same path a string takes (%MATCH-P-SPAN): this entry ran the
    ;; Pike VM whatever the pattern, so an XSD date facet over octets took
    ;; 311 ns where the same facet over a string took the anchored DFA's
    ;; 59 (2026-10-09).
    (let ((hit (%match-p-span cr scratch count)))
      ;; Returned AFTER the last read of SCRATCH, not before — the same
      ;; return-then-read hazard fixed in %DFA-TRANSITION applies here,
      ;; and applies to every borrowed resource in this file:
      ;; visible-to-others-while-still-being-read is the shape,
      ;; regardless of which function does the reading.
      (%return-scratch cr scratch)
      hit)))

(defmethod xpath-regex-match-range-p ((cr compiled-thompson-regex) buffer start end)
  ;; The octets where they lie, when that can answer (%MATCH-P-OCTETS,
  ;; search-dfa.lisp): no string decoded at all. Else by the regex's
  ;; scratch string (%MATCH-RANGE-DECODED).
  (multiple-value-bind (hit handled) (%match-p-octets cr buffer start end)
    (if handled
        hit
        (%match-range-decoded cr buffer start end))))

(defmethod xpath-regex-reads-octets-p ((cr compiled-thompson-regex))
  ;; in place once warm (%MATCH-P-OCTETS), and through its own scratch
  ;; before that: never a string made for the call
  t)

;;; ===================================================================
;;; The stepper — incremental matching over a stream
;;; ===================================================================
;;;
;;; The reason this arc exists. Feed units one at a time and ask what
;;; is still possible: :dead is a DEFINITIVE no at the earliest point
;;; it can be known, which is the earliest-mismatch property David
;;; asked about on 2026-08-20 and which no other backend has — :pcre2
;;; needs a foreign buffer, :ppcre a string, and :native backtracks and
;;; so must be able to look backwards.
;;;
;;; ANCHORED AT THE START of the fed sequence, deliberately. An
;;; unanchored stepper can never say :dead, because a match might still
;;; begin at the next unit; the verdict that carries information is the
;;; one about THIS sequence. That is also what validation wants — the
;;; whole value must match — and validation is the use case.
;;;
;;; WHY TWO LISTS ARE KEPT. RAW holds the successors as they were
;;; before epsilon-closure; CLOSED is that set closed at the current
;;; position. The distinction is not bookkeeping: an end-of-input
;;; assertion (`$`) can only be evaluated once the end is KNOWN, and a
;;; stream does not know it while being fed. So feeds close with the
;;; end held at infinity, and FINISH re-closes RAW with the end at the
;;; real position — which is why `$` works here at all.

(defstruct (regex-stepper (:constructor %make-regex-stepper))
  (compiled nil)
  (sim nil)
  (raw #() :type (simple-array fixnum (*)))
  (raw-count 0 :type fixnum)
  (closed #() :type (simple-array fixnum (*)))
  (closed-count 0 :type fixnum)
  (pos 0 :type fixnum)
  (dead nil :type boolean)
  ;; Lazy DFA (docs/lazy-dfa-scope.md). USE-DFA-P is fixed at
  ;; construction — the compiled regex's eligibility (anchored,
  ;; non-multiline, *DFA-ENABLED*) does not change mid-life — and
  ;; DFA-STATE tracks the current interned state when it is set. When
  ;; it is NIL the RAW/CLOSED arrays above drive everything, exactly
  ;; as before the DFA existed.
  (use-dfa-p nil :type boolean)
  (dfa-state nil)
  ;; The thread that created this stepper — see %CHECK-STEPPER-OWNER.
  ;; A stepper is inherently single-owner (POS, DEAD and the RAW/
  ;; CLOSED/DFA-STATE fields all mutate in place with no synchronis-
  ;; ation), so cross-thread use is REFUSED rather than made safe: a
  ;; lock here would serialise a per-character hot loop to protect a
  ;; usage pattern nothing in this codebase has. Refusing is cheaper
  ;; than a lock and honest about the limit, per docs/regex-auto-
  ;; routing-scope.md W2(b).
  (owner nil))

(defparameter +stepper-open-end+ most-positive-fixnum
  "The `end` handed to assertions during a FEED. A stream has not
   ended, so an end-anchor must not fire; FINISH re-closes with the
   real position.")

(defun make-regex-stepper (compiled)
  "An incremental matcher over COMPILED. Only the :thompson backend can
   provide one — see the file header for why the others structurally
   cannot."
  (unless (compiled-thompson-regex-p compiled)
    (error "regex stepper: only the :thompson backend supports ~
            incremental matching; got ~S" (type-of compiled)))
  ;; A stepper closes with no input in hand, and an anchor that reads the
  ;; character beside it — multiline `^`, `\\b` — has none to read.
  (when (tp-context-asserts (compiled-thompson-regex-program compiled))
    (error "regex stepper: ~S has an anchor that reads neighbouring ~
            characters (multiline ^/$, a word boundary), which a stepper ~
            cannot see" (compiled-thompson-regex-pattern compiled)))
  (let* ((program (compiled-thompson-regex-program compiled))
         (n (max (tp-n program) 1))
         (s (%make-regex-stepper
             :compiled compiled
             :sim (make-simulation program)
             :raw (make-array n :element-type 'fixnum)
             :closed (make-array n :element-type 'fixnum)
             :use-dfa-p (%dfa-eligible-p compiled)
             :owner sb-thread:*current-thread*)))
    (stepper-reset s)
    s))

(defun %check-stepper-owner (s who)
  "One EQ compare — the whole cost of refusing cross-thread use rather
   than making it safe. See the OWNER slot's comment for why a lock is
   the wrong trade here."
  (unless (eq sb-thread:*current-thread* (regex-stepper-owner s))
    (error "~A: this regex stepper was created by thread ~A and may ~
            not be fed, reset or finished from ~A — steppers are ~
            single-owner; make a separate one per thread"
           who (regex-stepper-owner s) sb-thread:*current-thread*)))

(defun stepper-reset (s)
  "Return S to the state before any input. The simulation is kept, so
   resetting between values costs nothing — which is the point when
   validating a million of them."
  (%check-stepper-owner s 'stepper-reset)
  (let* ((compiled (regex-stepper-compiled s))
         (program (compiled-thompson-regex-program compiled)))
    (setf (regex-stepper-pos s) 0
          (regex-stepper-dead s) nil)
    (if (regex-stepper-use-dfa-p s)
        (setf (regex-stepper-dfa-state s)
              (%dfa-start-state compiled program))
        (progn
          (setf (aref (regex-stepper-raw s) 0) (tp-start program)
                (regex-stepper-raw-count s) 1)
          (%stepper-close s)))
    s))

(defun %stepper-close (s)
  "Close RAW at the current position with the end held open, into
   CLOSED. Returns the verdict for the state now reached."
  (let* ((sim (regex-stepper-sim s))
         (compiled (regex-stepper-compiled s))
         (program (compiled-thompson-regex-program compiled))
         (multiline (compiled-thompson-regex-multiline compiled))
         (closed (regex-stepper-closed s))
         (pos (regex-stepper-pos s))
         (count 0))
    (incf (ts-gen sim))
    (dotimes (k (regex-stepper-raw-count s))
      (setf count (%add-thread-fn sim closed nil count (aref (regex-stepper-raw s) k)
                                  0 pos "" +stepper-open-end+ multiline 0)))
    (setf (regex-stepper-closed-count s) count)
    ;; AN EMPTY CLOSED LIST IS NOT DEATH. The successors may all be
    ;; blocked behind an end-of-input assertion, which cannot fire
    ;; while input is still arriving — `^(?:[0-9]{4}-...)$` fed its own
    ;; last digit has exactly one live continuation and it is `$`. The
    ;; first cut of this reported :dead there, killing every VALID
    ;; value on its final unit. Death is RAW being empty, tested in
    ;; STEPPER-FEED; this function only distinguishes matched from
    ;; still-possible.
    (if (%accept-in-p program closed count) :matched :alive)))

(defun %accept-in-p (program list count)
  (let ((kinds (tp-kinds program)))
    (dotimes (k count nil)
      (when (eq (svref kinds (aref list k)) :accept) (return t)))))

(defun stepper-feed (s char)
  "Consume CHAR. Returns :DEAD, :MATCHED or :ALIVE.

   :DEAD is the valuable one — it is a definitive no, delivered at the
   first unit that makes a match impossible, with no further input read
   and nothing retained."
  (%check-stepper-owner s 'stepper-feed)
  (cond
    ((regex-stepper-dead s) :dead)
    ((regex-stepper-use-dfa-p s)
     ;; The DFA path: one cached transition instead of an epsilon
     ;; closure plus a char-test loop. This is what took B4b (the
     ;; narrowing-set benchmark) from a loss against N separate
     ;; steppers to competitive — see docs/lazy-dfa-scope.md stage D.
     (let* ((compiled (regex-stepper-compiled s))
            (program (compiled-thompson-regex-program compiled))
            (next (%dfa-transition compiled program
                                   (regex-stepper-dfa-state s) char)))
       (incf (regex-stepper-pos s))
       (if (eq next :dead)
           (progn (setf (regex-stepper-dead s) t) :dead)
           (progn (setf (regex-stepper-dfa-state s) next)
                  (if (dfas-accept-open-p next) :matched :alive)))))
    (t
     (let* ((compiled (regex-stepper-compiled s))
            (program (compiled-thompson-regex-program compiled))
            (kinds (tp-kinds program))
            (tests (tp-tests program))
            (next1 (tp-next1 program))
            (closed (regex-stepper-closed s))
            (raw (regex-stepper-raw s))
            (count 0))
       (dotimes (k (regex-stepper-closed-count s))
         (let ((id (aref closed k)))
           (when (and (eq (svref kinds id) :match)
                      (funcall (svref tests id) char))
             (setf (aref raw count) (aref next1 id))
             (incf count))))
       (setf (regex-stepper-raw-count s) count)
       (incf (regex-stepper-pos s))
       (if (zerop count)
           (progn (setf (regex-stepper-dead s) t) :dead)
           (%stepper-close s))))))

(defun stepper-finish (s)
  "Declare end of input. Returns :MATCHED or :DEAD.

   Re-closes the pre-closure successor set with the end at the CURRENT
   position, so `$` and `\\z` can finally be evaluated. Without this
   step an end-anchored pattern could never match a stream, because
   during feeding the end is by definition not yet known."
  (%check-stepper-owner s 'stepper-finish)
  (cond
    ((regex-stepper-dead s) :dead)
    ((regex-stepper-use-dfa-p s)
     ;; Both booleans are already sitting on the interned state — see
     ;; %DFA-COMPUTE-STATE's derivation of why a FIXED nonzero
     ;; (pos . len) pair is enough to answer "is `$` satisfied here"
     ;; without knowing the stream's true length in advance.
     (let ((st (regex-stepper-dfa-state s)))
       (if (or (dfas-accept-open-p st) (dfas-accept-real-end-p st))
           :matched :dead)))
    (t
     (let* ((sim (regex-stepper-sim s))
            (compiled (regex-stepper-compiled s))
            (program (compiled-thompson-regex-program compiled))
            (multiline (compiled-thompson-regex-multiline compiled))
            (closed (regex-stepper-closed s))
            (pos (regex-stepper-pos s))
            (count 0))
       (incf (ts-gen sim))
       (dotimes (k (regex-stepper-raw-count s))
         (setf count (%add-thread-fn sim closed nil count
                                     (aref (regex-stepper-raw s) k)
                                     0 pos "" pos multiline 0)))
       (if (%accept-in-p program closed count) :matched :dead)))))

;;; ===================================================================
;;; Lazy DFA — subset construction on demand
;;; ===================================================================
;;;
;;; docs/lazy-dfa-scope.md. The classifier's 10-30x win over every
;;; general strategy tried in the tagged-alternation arc turned out to
;;; be mechanism, not specialisation: it is effectively a DFA, and
;;; every general strategy was an NFA simulation (epsilon closure +
;;; char tests, every character, forever). This gives the general
;;; engine DFA steady-state cost — one cached lookup per character —
;;; by building states LAZILY, from exactly the state-sets the NFA
;;; simulation already computes, and caching them. Input never seen
;;; never builds a state, which is what keeps XSD's `{1000}`
;;; quantifiers safe: their EAGER DFA is enormous, but a date value
;;; only ever visits the ~11 states its own characters touch.
;;;
;;; A TRANSPARENT ACCELERATOR, not a fifth backend: a cache slot on
;;; COMPILED-THOMPSON-REGEX, consulted inside XPATH-REGEX-MATCH-P,
;;; MATCH-TAGGED-ALL and the stepper. No new protocol method, so
;;; guards 10-13 and every benchmark cover it automatically, against
;;; baselines (docs/lazy-dfa-baseline.md) measured before it existed.
;;; The obligation that comes with transparency — never change an
;;; answer, only a latency — is what guard 14 exists to police, via
;;; *DFA-ENABLED* below.
;;;
;;; RAW, NOT CLOSED STATE-SETS. A DFA state identifies a set of
;;; pre-closure NFA ids — exactly what the stepper already calls RAW —
;;; because an end-of-input assertion cannot be evaluated until the
;;; end is known, and different callers (a fixed string vs. a live
;;; stream) know it at different times. Each interned state is closed
;;; TWICE, once at construction: with the end held open
;;; (ACCEPT-OPEN-P/-MASK — "matched already, whatever comes next"),
;;; and once at a stand-in true end (ACCEPT-REAL-END-P/-MASK — "matched
;;; if input stops HERE").
;;;
;;; WHY A FIXED STAND-IN POSITION IS ENOUGH, without knowing where in
;;; a real string this state will be used: `:start` tests (ZEROP POS)
;;; and is true only for the genuine initial state (AT-START-P), which
;;; is the only state reached by zero characters — every DERIVED state
;;; uses POS=1, and any nonzero value behaves identically for a ZEROP
;;; test. `:end` tests (= POS LEN); passing the SAME nonzero value for
;;; both POS and LEN makes it unconditionally true, which is correct
;;; because the real-end closure is BY DEFINITION only ever consulted
;;; at the position where the input has actually ended — the numeric
;;; value never matters, only that POS and LEN agree. This is the
;;; identical trick the stepper's RAW/CLOSED split already relies on;
;;; it is just precomputed once instead of on every FINISH call.
;;;
;;; SCOPE, matching D3 of the brief: MULTILINE programs never build a
;;; DFA — `:line-start`/`:line-end` depend on the PREVIOUS character,
;;; which would double state identity for a feature no XSD pattern
;;; uses, so multiline-compiled regexes simply keep running the NFA
;;; simulation. UNANCHORED patterns are excluded too: SCAN/SCAN-ALL's
;;; cross-start-position thread priority is not reproduced here, so
;;; they always use THOMPSON-RUN. Both exclusions are silent and safe
;;; — a bypass, never a wrong answer.

(defvar *dfa-enabled* t
  "Guard 14's contract: bind to NIL to force the plain NFA simulation
   even where a DFA cache would otherwise be consulted. Exists so the
   cache's only visible effect — latency, never the answer — is
   testable by comparing both paths against identical input.")

(defstruct (dfa-state (:conc-name dfas-))
  "One subset-construction state. RAW-IDS names it; everything else is
   computed ONCE at intern time (see %DFA-COMPUTE-STATE) so the hot
   transition path (%DFA-TRANSITION) never recomputes it."
  (raw-ids nil :type list)
  ;; True only for the genuine initial state (zero characters
  ;; consumed). %DFA-TRANSITION reads this to close RAW-IDS at the
  ;; right position — see the file header's derivation of why POS=0
  ;; vs POS=1 is the whole of what `:start` needs to know, and the bug
  ;; note below for what happens when a transition ignores it.
  (at-start-p nil :type boolean)
  (accept-open-p nil :type boolean)
  (accept-real-end-p nil :type boolean)
  ;; Tag bitmasks — 0 and unconsulted for an untagged (plain) regex.
  ;; One bit PER TAG, so an integer: a fixnum refused the 63rd tag with a
  ;; TYPE-ERROR at intern time (2026-09-28, a 100-key alternation).
  (accept-open-mask 0 :type (integer 0))
  (accept-real-end-mask 0 :type (integer 0))
  ;; D5: OR of TP-REACH over RAW-IDS — a slot read at query time
  ;; instead of the scan STEPPER-LIVE-TAGS used to do.
  (reach-mask 0 :type (integer 0))
  ;; Per-character transition cache: a dense ASCII array, and past it
  ;; a radix of vectors by code point (%EXTRA-REF, %EXTRA-SET), built a
  ;; level at a time as characters arrive. It was a property list read
  ;; by GETF, on the view that XSD lexical spaces are almost entirely
  ;; ASCII (D1); but LEX-TOKEN's DFA pass (%DFA-LONGEST-PREFIX) counts
  ;; no work toward warming, so a lexer's states can stay keyed by
  ;; character for life, and one inside a
  ;; string literal met every distinct non-ASCII character of every
  ;; text read since — GETF was 94% of cl-xml-vocabularies' XPath
  ;; reader's time on its 212 slowest texts, 454 ms for one CJK list
  ;; (plan-0386, 2026-11-19).
  (ascii nil)
  (extra nil)
  ;; Keyed by ALPHABET's classes when it has one (charset.lisp): TRANS
  ;; then, and no ASCII array; by character otherwise.
  (alphabet nil)
  (trans nil)
  ;; With an alphabet, what %DFA-MATCH-P walks (%DFA-MAKE-VEC): per class
  ;; the next state's VEC (NIL until cached, or :DEAD), then the state and
  ;; its ACCEPT-OPEN-P — one load a step, where TRANS was two
  (vec nil))

(defun %dfa-state-key (program raw-ids)
  "A canonical, EQUAL-comparable identity for RAW-IDS: a bit-vector
   over the program's state ids. Two different lists naming the same
   SET intern to the same DFA state, which is the point of interning —
   CL's EQUAL descends bit-vectors structurally, so no custom hash is
   needed."
  (let ((v (make-array (tp-n program) :element-type 'bit :initial-element 0)))
    (dolist (id raw-ids v) (setf (sbit v id) 1))))

(defun %borrow-sim (compiled program)
  "Shared discipline with THOMPSON-RUN's borrow (see there for the CAS
   rationale). Interning happens off the hottest path — once per
   DISTINCT state, bounded by the budget — but can still race a
   concurrent match, so it needs the same guarantee."
  (let ((cached (compiled-thompson-regex-sim compiled)))
    (if (and cached
             (eq cached (sb-ext:compare-and-swap
                         (compiled-thompson-regex-sim compiled) cached nil)))
        cached
        (make-simulation program))))

(defun %return-sim (compiled sim)
  (%publish (compiled-thompson-regex-sim compiled) sim))

(defun %dfa-close (sim program raw-ids pos len)
  "RAW-IDS epsilon-closed at (POS, LEN). Returns (values dense count).
   MULTILINE is always NIL here — DFA-eligible programs never are, so
   :LINE-START/:LINE-END never appear and CHECK-ASSERT never
   dereferences the dummy empty-string INPUT this passes."
  (incf (ts-gen sim))
  (let ((dense (ts-dense-a sim)) (count 0))
    (dolist (id raw-ids)
      (setf count (%add-thread-fn sim dense nil count id 0 pos "" len nil 0)))
    (values dense count)))

(defun %dfa-make-vec (state)
  "STATE with its VEC, when it is keyed by an alphabet's classes: NC entries
   (NIL until %DFA-TRANSITION caches the class), then STATE itself and its
   ACCEPT-OPEN-P, so %DFA-MATCH-P reads a step from the one vector. As the
   search DFAs' SDS-VEC (aeaebc7): the step through TRANS was two dependent
   loads, 1.8 ns a character of a date's facet (2026-10-10)."
  (let ((alpha (dfas-alphabet state)))
    (when (and alpha (dfas-trans state))
      (let* ((nc (alpha-count alpha))
             (vec (make-array (+ nc 2) :initial-element nil)))
        (setf (svref vec nc) state
              (svref vec (+ nc 1)) (dfas-accept-open-p state)
              (dfas-vec state) vec)))
    state))

(defun %dfa-compute-state (compiled program raw-ids at-start-p)
  "Build a fresh DFA-STATE for RAW-IDS. See the file header for why
   AT-START-P (true only for the genuine initial state) is all the
   position information either assertion kind needs."
  (let* ((sim (%borrow-sim compiled program))
         (kinds (tp-kinds program))
         (tags (tp-tags program))
         (pos (if at-start-p 0 1)))
    (multiple-value-bind (closed-open n-open)
        (%dfa-close sim program raw-ids pos +stepper-open-end+)
      (let ((accept-open nil) (mask-open 0))
        (dotimes (k n-open)
          (let ((id (aref closed-open k)))
            (when (eq (svref kinds id) :accept)
              (setf accept-open t)
              (when tags
                (let ((hit (svref tags id)))
                  (when hit (setf mask-open (logior mask-open (ash 1 (cdr hit))))))))))
        (multiple-value-bind (closed-real n-real)
            (%dfa-close sim program raw-ids pos pos)
          (let ((accept-real nil) (mask-real 0))
            (dotimes (k n-real)
              (let ((id (aref closed-real k)))
                (when (eq (svref kinds id) :accept)
                  (setf accept-real t)
                  (when tags
                    (let ((hit (svref tags id)))
                      (when hit
                        (setf mask-real (logior mask-real (ash 1 (cdr hit))))))))))
            (%return-sim compiled sim)
            (let ((reach 0))
              (when tags
                (let ((r (tp-reach program)))
                  (dolist (id raw-ids) (setf reach (logior reach (aref r id))))))
              (%dfa-make-vec
               (make-dfa-state :alphabet (%alphabet-for compiled)
                               :trans (let ((alpha (%alphabet-for compiled)))
                                        (and alpha (make-array (alpha-count alpha) :initial-element :unbuilt)))
                               :ascii (and (null (%alphabet-for compiled))
                                           (make-array 128 :initial-element :unbuilt))
                               :raw-ids raw-ids
                               :at-start-p at-start-p
                               :accept-open-p accept-open
                               :accept-real-end-p accept-real
                               :accept-open-mask mask-open
                               :accept-real-end-mask mask-real
                               :reach-mask reach)))))))))

(defun %dfa-table (compiled)
  "The intern table, created ONCE per compiled regex — CAS-guarded like
   every other lazily-built shared resource in this file, so two
   threads racing to intern the very first state cannot each build
   their own table and silently strand the other's work behind a slot
   that now points elsewhere.

   :SYNCHRONIZED T is the actual fix for the crash-class half of
   review F1: concurrent unsynchronized SETF GETHASH on one SBCL hash
   table is undefined behaviour, not merely lossy. A synchronized
   table serializes ALL access including reads, so contention here is
   real — but it is confined to interning, which is budget-bounded and
   front-loaded; the per-state transition caches below (DFAS-ASCII /
   DFAS-EXTRA) carry the actual steady-state read traffic and are
   deliberately NOT behind this lock (see their own comment)."
  (or (compiled-thompson-regex-dfa-states compiled)
      (let ((fresh (make-hash-table :test 'equal :synchronized t)))
        ;; COMPARE-AND-SWAP returns the OLD value, not a boolean, which
        ;; makes this one-liner exactly the get-or-set it looks like:
        ;; if the slot was NIL the swap took (old=NIL, so the OR falls
        ;; through to FRESH — which is now what the slot holds); if
        ;; another thread already won, the swap is a no-op and the
        ;; returned old value IS that thread's table.
        (or (sb-ext:compare-and-swap
             (compiled-thompson-regex-dfa-states compiled) nil fresh)
            fresh))))

(defun %dfa-intern (compiled program raw-ids &optional at-start-p)
  "The cached DFA-STATE naming the SET RAW-IDS, building and interning
   it on first sight. See +DFA-STATE-BUDGET+ for the cap."
  (let* ((table (%dfa-table compiled))
         (key (%dfa-state-key program raw-ids)))
    (or (gethash key table)
        ;; Two threads can both miss on KEY and both build a
        ;; DFA-STATE for it — %DFA-COMPUTE-STATE is a pure function of
        ;; (PROGRAM, RAW-IDS), so both builds produce EQUAL content
        ;; and whichever SETF lands last simply wins; no lock is worth
        ;; taking to avoid recomputing an idempotent value.
        (let ((built (%dfa-compute-state compiled program raw-ids at-start-p)))
          (when (>= (hash-table-count table)
                    (compiled-thompson-regex-dfa-budget compiled))
            ;; CLEAR AND CONTINUE LAZILY (D4, RE2's move) rather than
            ;; refuse: a pattern whose working set exceeds the cap
            ;; degrades toward NFA speed instead of failing or
            ;; growing without bound.
            (clrhash table)
            ;; DROPPING THE CACHED ROOT IS PART OF THE CLEAR, and
            ;; leaving it out made the budget bound NOTHING. Measured
            ;; 2026-08-20 on ^(?:[ab]*a[ab]{11})$: table 493 (under the
            ;; 512 cap, so CLRHASH was firing exactly as designed) while
            ;; 62,445 states stayed live and 140 MB was retained — 122x
            ;; the cap. Every state's transition cache points at its
            ;; successors, so a pinned root keeps the WHOLE walked graph
            ;; reachable and CLRHASH frees only what the root cannot
            ;; reach, which is almost nothing. Re-rooting here restores
            ;; the property D4 claims: same pattern, same drive, 100
            ;; reachable states.
            ;;
            ;; This is the D4-vs-F2 interaction: F2 cached the root to
            ;; kill a per-call allocation (correct, and kept — the
            ;; re-intern now happens once per CLEAR, not once per call),
            ;; but a cached root outlives the clear it must not outlive.
            (setf (compiled-thompson-regex-dfa-start compiled) nil))
          (setf (gethash key table) built)))))

(declaim (inline %dfa-start-state))

(defun %dfa-start-state (compiled program)
  "The interned start state, computed once per compiled regex. A
   concurrent double-compute writes equal content, last wins — the
   same benign race family as the transition caches, and covered by
   the same single-thread-only caveat D6 now states honestly."
  (or (compiled-thompson-regex-dfa-start compiled)
      (%publish (compiled-thompson-regex-dfa-start compiled)
                (%dfa-intern compiled program (list (tp-start program)) t))))

(declaim (inline %extra-ref))

(defun %extra-ref (extra code)
  "The transition EXTRA, a DFA state's cache past ASCII (%EXTRA-SET),
   holds for CODE, or :UNBUILT. Three loads, whatever the characters met."
  (declare (type (integer 0 (#.char-code-limit)) code))
  (let* ((mid (and extra (svref extra (ash code -14))))
         (page (and mid (svref mid (ldb (byte 7 7) code)))))
    (if page (svref page (ldb (byte 7 0) code)) :unbuilt)))

(defun %extra-set (state code value)
  "Cache VALUE as STATE's transition on CODE, a character past ASCII. The
   cache (DFAS-EXTRA) is a radix by code point: a vector by bits 20-14 of
   CODE, of vectors by bits 13-7, of pages by bits 6-0 holding :UNBUILT
   until a transition is cached; each level made when first needed and
   installed by COMPARE-AND-SWAP, so two threads building the same one keep
   one, and VALUE published as the ASCII array's entries are."
  (declare (type (integer 0 (#.char-code-limit)) code))
  (macrolet ((level (place size initial)
               `(or ,place
                    (let ((new (make-array ,size :initial-element ,initial)))
                      (or (sb-ext:compare-and-swap ,place nil new) new)))))
    (let* ((top (level (dfas-extra state) #.(ceiling char-code-limit 16384) nil))
           (mid (level (svref top (ash code -14)) 128 nil))
           (page (level (svref mid (ldb (byte 7 7) code)) 128 :unbuilt)))
      (%publish (svref page (ldb (byte 7 0) code)) value))))

(defun %dfa-transition (compiled program state char)
  "The DFA-STATE reached from STATE on CHAR, or :DEAD. Cached ON
   STATE — a per-state table rather than one global one, because that
   is exactly the transition function subset construction defines:
   NEXT depends on (STATE . CHAR), and a state never revisited never
   grows an entry for a character it never saw.

   BUG, found by the four-way differential the moment this landed:
   this closure used to hardcode POS=1, which is correct for every
   state EXCEPT the genuine start state — transitioning out of it on
   the FIRST character must close with POS=0 or `:start` (ZEROP POS)
   evaluates false and a bare `^(?:a)$` against \"a\" dies for no
   reason. STATE now carries AT-START-P precisely so this call can get
   it right without the caller having to know."
  (let* ((code (char-code char))
         (trans (dfas-trans state))
         (class (and trans (char-class-id (dfas-alphabet state) char)))
         (cached (cond (class (svref trans class))
                       ((< code 128) (svref (dfas-ascii state) code))
                       (t (%extra-ref (dfas-extra state) code)))))
    (if (not (eq cached :unbuilt))
        cached
        (let ((sim (%borrow-sim compiled program))
              (kinds (tp-kinds program))
              (tests (tp-tests program))
              (next1 (tp-next1 program))
              (pos (if (dfas-at-start-p state) 0 1)))
          (multiple-value-bind (closed n)
              (%dfa-close sim program (dfas-raw-ids state) pos +stepper-open-end+)
            ;; RETURN-THEN-READ, found by the same threading scoping
            ;; pass that found the scratch-string race. CLOSED is
            ;; (TS-DENSE-A SIM) — the sim's OWN buffer, not a copy —
            ;; so returning SIM here and then reading CLOSED below let
            ;; another thread borrow the sim and start overwriting the
            ;; same array while this dotimes was still reading it. The
            ;; return now happens after the last read, matching
            ;; %DFA-COMPUTE-STATE, which already got this right.
            (let ((new-raw '()))
              (dotimes (k n)
                (let ((id (aref closed k)))
                  (when (and (not (eq (svref kinds id) :accept))
                             (funcall (svref tests id) char))
                    (push (aref next1 id) new-raw))))
              (%return-sim compiled sim)
              (let ((result (if (null new-raw)
                                 :dead
                                 (%dfa-intern compiled program new-raw nil))))
                ;; Published with a release barrier: RESULT may be a
                ;; DFA-STATE built moments ago on this core, and its
                ;; slots must be visible before its pointer is.
                (cond (class (%publish (svref trans class) result)
                             ;; and the vector %DFA-MATCH-P walks: the next
                             ;; state's VEC (built with it, so published)
                             (let ((vec (dfas-vec state)))
                               (when vec
                                 (%publish (svref vec class)
                                           (if (eq result :dead) :dead (dfas-vec result))))))
                      ((< code 128) (%publish (svref (dfas-ascii state) code) result))
                      (t (%extra-set state code result)))
                result)))))))

(declaim (inline %dfa-step))

(defun %dfa-step (compiled program state char)
  "%DFA-TRANSITION when the transition is cached: read inline, its types
   declared, and computed out of line only when it is not. Called out of
   line every character, the step was 44 of a facet match-p's 54 ns —
   ^\\d{4}-\\d{2}-\\d{2}$ on a date, 4.4 ns a character where the loop
   reading the characters took 0.5 (2026-10-09)."
  (declare (type dfa-state state) (type character char) (optimize speed))
  (let* ((trans (dfas-trans state))
         (cached (if trans
                     (svref (the simple-vector trans)
                            (char-class-id (the alphabet (dfas-alphabet state)) char))
                     (let ((code (char-code char)) (ascii (dfas-ascii state)))
                       (if (and ascii (< code 128))
                           (svref (the simple-vector ascii) code)
                           :unbuilt)))))
    (if (eq cached :unbuilt)
        (%dfa-transition compiled program state char)
        cached)))

;; its expansion kept, for XPATH-REGEX-MATCH-P to inline (below); the
;; callers compiled before it keep calling it
(declaim (sb-ext:maybe-inline %dfa-eligible-p))

(defun %dfa-eligible-p (compiled)
  "See the file header's SCOPE paragraph for why MULTILINE and
   unanchored programs are excluded."
  (and *dfa-enabled*
       (compiled-thompson-regex-anchored compiled)
       (not (compiled-thompson-regex-multiline compiled))
       (not (tp-context-asserts (compiled-thompson-regex-program compiled)))))

(defun %dfa-match-p (compiled s &optional (end (length s)))
  "XPATH-REGEX-MATCH-P over the DFA, on S[0, END). Checks ACCEPT-OPEN-P at
   every step (catches a match with no `$`, reached before the string ends)
   and the REAL-END booleans only at the very end (catches one that
   needs `$` to fire) — see the file header for why open-end alone
   would miss the second case and real-end alone would miss the first.
   END is the range entry's decoded length: its scratch string is longer.
   With an alphabet the loop walks the states' vectors (%DFA-MAKE-VEC), one
   load a step; else the step is %DFA-STEP, inline, over the string as the
   kind it is."
  (declare (type simple-string s) (type fixnum end))
  (let* ((program (compiled-thompson-regex-program compiled))
         (state (%dfa-start-state compiled program))
         (v (dfas-vec state))
         (stepped nil)
         (i 0))
    (declare (type fixnum i))
    (%string-cases (s)
      (when v
        (let* ((alphabet (dfas-alphabet state))
               (ascii (alpha-ascii alphabet))
               (nc (alpha-count alphabet)))
          ;; unchecked: a class is below NC, and a VEC holds NC + 2
          (declare (type simple-vector v) (type alphabet alphabet)
                   (type (simple-array fixnum (*)) ascii) (type fixnum nc)
                   (optimize speed (safety 0)))
          (loop
            (when (svref v (1+ nc)) (return-from %dfa-match-p t))
            (when (>= i end) (setf state (svref v nc)) (return))
            (let* ((ch (schar s i))
                   (code (char-code ch))
                   (k (if (< code 128) (aref ascii code) (char-class-id alphabet ch)))
                   (next (svref v k)))
              (declare (type fixnum k))
              (incf i)
              (cond ((eq next :dead) (return-from %dfa-match-p nil))
                    (next (setf v next))
                    ;; not cached yet: computed (and cached), then on from
                    ;; the state's vector, or by %DFA-STEP if it has none
                    (t (let ((st (%dfa-transition compiled program (svref v nc) ch)))
                         (when (eq st :dead) (return-from %dfa-match-p nil))
                         (setf state st)
                         (if (dfas-vec st)
                             (setf v (dfas-vec st))
                             (progn (setf stepped t) (return)))))))))
        ;; at the end; or, from a state with no vector, on by %DFA-STEP
        (unless stepped
          (return-from %dfa-match-p
            (or (dfas-accept-open-p state) (dfas-accept-real-end-p state)))))
      (loop for j of-type fixnum from i below end
            do (when (dfas-accept-open-p state) (return-from %dfa-match-p t))
               (setf state (%dfa-step compiled program state (schar s j)))
               (when (eq state :dead) (return-from %dfa-match-p nil))))
    (or (dfas-accept-open-p state) (dfas-accept-real-end-p state))))

(defmethod xpath-regex-match-p ((cr compiled-thompson-regex) input)
  "Whether CR matches anywhere in INPUT: the anchored DFA asked from here
   where it serves, else %MATCH-P-SPAN, which the range entry shares.
   Through %MATCH-P-SPAN and a call to %DFA-ELIGIBLE-P, a date's facet
   (R11) took 20 ns where this takes 17 (2026-10-10). An anchored regex has
   no literal set, but %MATCH-P-SPAN asks for one first, so this does."
  (declare (inline %dfa-eligible-p))
  (let* ((s (coerce input 'simple-string))
         (end (length s)))
    (declare (type fixnum end))
    (if (and (%dfa-eligible-p cr) (null (compiled-thompson-regex-literal-set cr)))
        (progn (%note-work cr end)
               (%dfa-match-p cr s end))
        (%match-p-span cr s end))))

(defun %dfa-match-tagged-all (compiled s)
  "MATCH-TAGGED-ALL over the DFA — the same walk as %DFA-MATCH-P, but
   accumulating the tag mask at every step instead of stopping at the
   first accept, since a tagged query wants every pattern that
   matched (matching %THOMPSON-COLLECT-ACCEPTS' semantics exactly)."
  (let* ((program (compiled-thompson-regex-program compiled))
         (len (length s))
         (state (%dfa-start-state compiled program))
         (mask 0))
    (dotimes (i len)
      (setf mask (logior mask (dfas-accept-open-mask state)))
      (setf state (%dfa-step compiled program state (char s i)))
      (when (eq state :dead)
        (return-from %dfa-match-tagged-all (%decode-tag-mask program mask))))
    (setf mask (logior mask (dfas-accept-open-mask state)
                       (dfas-accept-real-end-mask state)))
    (%decode-tag-mask program mask)))

;;; ===================================================================
;;; Tagged alternation — value-backed enums
;;; ===================================================================
;;;
;;; N named patterns fused into ONE program whose accept states carry
;;; their pattern's name. See docs/tagged-alternation-scope.md.
;;;
;;; This is not a new mechanism: ordinary alternation already runs its
;;; branches simultaneously, and MAKE-ALTERNATION-FRAGMENT merges their
;;; accepts into one. The tagged fuser does everything that does except
;;; the merge — it NAMES each accept instead. That is the whole idea,
;;; and it is why no parser or compiler change was needed.
;;;
;;; The split chain is built in declaration order with each pattern on
;;; NEXT1 and the remainder on NEXT2, so the existing priority walk
;;; (next1 before next2) makes declaration order the tag priority for
;;; free — the same machinery that gives Perl leftmost-first semantics.

(defun %claim-fragment-states (start table claims tag)
  "Map every NFA state reachable from START (one tagged pattern's fragment,
   its accept included) to TABLE in CLAIMS. The rows of different tags
   share cells (N7), which is sound only while no state belongs to two
   tags' branches — so a state already claimed for another tag is REFUSED
   here, at compile time, rather than trusted (regex-engine-scope open
   item 6)."
  (let ((seen (make-hash-table :test 'eq))
        (stack (list start)))
    (loop while stack
          do (let ((s (pop stack)))
               (when (and s (not (gethash s seen)))
                 (setf (gethash s seen) t)
                 (multiple-value-bind (owner present) (gethash s claims)
                   (when (and present (not (eq (car owner) tag)))
                     (error "tagged alternation: a state of ~S is also in ~S's ~
                             branch, so their capture rows cannot overlap"
                            tag (car owner))))
                 (setf (gethash s claims) (cons tag table))
                 (push (nfa-state-next1 s) stack)
                 (push (nfa-state-next2 s) stack))))
    claims))

(defun %claims->tables (claims)
  "The state → capture-table hash NFA->THOMPSON-PROGRAM reads, from CLAIMS'
   (tag . table) entries; states of group-free tags are left out."
  (let ((tables (make-hash-table :test 'eq)))
    (maphash (lambda (s owner) (when (cdr owner) (setf (gethash s tables) (cdr owner))))
             claims)
    (and (plusp (hash-table-count tables)) tables)))

(defun compile-tagged-alternation (pairs &key case-insensitive multiline
                                              single-line extended)
  "PAIRS is an ordered list of (TAG . PATTERN): an XPath-dialect string, or
   a cl-ppcre-style s-expression tree (PARSE-SEXP-REGEX — its own modes and
   names; the keyword flags apply to strings only). Returns a
   COMPILED-THOMPSON-REGEX carrying tags, usable with every ordinary
   protocol method as well as the tagged queries below.

   Order is significant: it is the tag priority, which MATCH-TAGGED
   resolves ties by."
  (when (null pairs)
    (error "compile-tagged-alternation: no patterns"))
  (let ((tag-table (make-hash-table :test 'eq))
        (claims (make-hash-table :test 'eq))
        (fragments '())
        (anchored t)
        (index 0))
    (dolist (pair pairs)
      (destructuring-bind (tag . pattern) pair
        (multiple-value-bind (ast group-count fold)
            (parse-pattern pattern :case-insensitive case-insensitive
                                   :single-line single-line
                                   :extended extended :quote nil)
          (when (ast-has-backrefs ast)
            (error "tagged alternation: pattern ~S for tag ~S uses a ~
                    backreference, which no state-set engine can express"
                   pattern tag))
          (check-nfa-size ast pattern)
          (when (and multiline (stringp pattern)) (transform-anchors-multiline ast))
          ;; The FUSED program can skip seeding at later positions only
          ;; if EVERY branch is start-anchored; one unanchored branch
          ;; means a match could begin anywhere.
          (unless (ast-start-anchored-p ast) (setf anchored nil))
          (let* ((frag (compile-ast ast fold (and (stringp pattern) single-line)))
                 (accept (make-nfa-state :kind :accept)))
            (setf (nfa-state-next1 (nfa-fragment-accept frag)) accept)
            ;; (tag . index): the index is the bit position in REACH,
            ;; and its ORDER is the declaration order used for priority.
            (setf (gethash accept tag-table) (cons tag index))
            ;; Each pattern keeps its OWN numbering (groups 1..G of its
            ;; parse); its table rides on its states. A group-free
            ;; pattern's states are claimed with NIL, still checked.
            (%claim-fragment-states (nfa-fragment-start frag)
                                    (and (plusp group-count)
                                         (build-capture-table ast group-count))
                                    claims tag)
            (push (nfa-fragment-start frag) fragments)
            (incf index)))))
    (let* ((ordered (nreverse fragments))
           (start (reduce (lambda (branch rest)
                            (make-nfa-state :kind :split :next1 branch :next2 rest))
                          ordered
                          :from-end t)))
      (let ((compiled
              (make-compiled-thompson-regex
                :program (nfa->thompson-program start tag-table index (%claims->tables claims)
                                                ordered)
                :multiline multiline
                :anchored anchored
                :pattern (format nil "~{~a~^|~}" (mapcar #'car pairs)))))
        ;; The literal half, for the tagged queries (literal-trie.lisp).
        ;; The program above stays whole: every other entry point uses it.
        (setf (compiled-thompson-regex-literals compiled)
              (%split-literals pairs case-insensitive multiline single-line extended))
        compiled))))

(defun %decode-tag-mask (program mask)
  "Tag names for the set bits of MASK, in declaration order. O(tags),
   with no scan over states."
  (let ((v (tp-tag-vector program)))
    (loop for i of-type fixnum from 0 below (tp-tag-count program)
          when (logbitp i mask) collect (svref v i))))

(defun tagged-p (compiled)
  (and (compiled-thompson-regex-p compiled)
       (tp-tags (compiled-thompson-regex-program compiled))
       t))

(defun %check-tagged (compiled who)
  (unless (tagged-p compiled)
    (error "~a: this compiled regex carries no tags; build it with ~
            COMPILE-TAGGED-ALTERNATION" who)))

(defun match-tagged-all (compiled input)
  "Every tag whose pattern matches INPUT, in DECLARATION order.

   The set is the honest answer — overlapping patterns genuinely both
   match, `2026` being both an :integer and a :gYear — and it is also
   the entropy: one element means the value is determined, several mean
   the type system has not distinguished them, none means no."
  (%check-tagged compiled "match-tagged-all")
  (let ((s (coerce input 'simple-string))
        (tl (and *literal-trie-enabled* (compiled-thompson-regex-literals compiled))))
    (when tl
      (return-from match-tagged-all (%tagged-literals-all compiled tl s)))
    (if (%dfa-eligible-p compiled)
        (%dfa-match-tagged-all compiled s)
        (let* ((program (compiled-thompson-regex-program compiled))
               (tags (tp-tags program))
               (mask 0))
          ;; A BITMASK rather than a list: dedupe is a bit test, and
          ;; declaration order falls out of decoding low bit first, so
          ;; neither MEMBER nor SORT is needed per call.
          (%thompson-collect-accepts
           compiled s 0 (length s)
           (lambda (id)
             (let ((hit (svref tags id)))
               (when hit (setf mask (logior mask (ash 1 (cdr hit))))))))
          (%decode-tag-mask program mask)))))

(defun match-tagged (compiled input)
  "The first tag, in declaration order, whose pattern matches INPUT —
   or NIL. The value-backed-enum entry point: the result is a keyword,
   so a consumer dispatches with CASE or ECASE rather than re-parsing."
  (let ((tl (and *literal-trie-enabled*
                 (compiled-thompson-regex-p compiled)
                 (compiled-thompson-regex-literals compiled))))
    (if tl
        (%tagged-literals-first compiled tl (coerce input 'simple-string))
        (first (match-tagged-all compiled input)))))

(defun %thompson-collect-accepts (compiled input start end visit)
  "Run the simulation start-to-end calling VISIT on every accept state
   that becomes live. Unlike THOMPSON-RUN this does NOT cut at the
   first accept — a tagged query wants every pattern that matched, not
   the highest-priority one, and the priority resolution happens after
   by sorting on declaration index."
  (declare (type simple-string input) (type fixnum start end))
  (let* ((program (compiled-thompson-regex-program compiled))
         (multiline (compiled-thompson-regex-multiline compiled))
         (anchored (compiled-thompson-regex-anchored compiled))
         ;; BORROW, exactly as THOMPSON-RUN does. The first cut of this
         ;; function called MAKE-SIMULATION per query — the identical
         ;; omission fixed in THOMPSON-RUN earlier the same day, and
         ;; repeated here within hours by writing a second entry point
         ;; and not carrying its lesson across.
         (sim (let ((cached (compiled-thompson-regex-sim compiled)))
                (if (and cached
                         (eq cached (sb-ext:compare-and-swap
                                     (compiled-thompson-regex-sim compiled)
                                     cached nil)))
                    cached
                    (make-simulation program))))
         (kinds (tp-kinds program))
         (tests (tp-tests program))
         (next1 (tp-next1 program))
         (pos start))
    (declare (type fixnum pos))
    (let ((clist (ts-dense-a sim)) (ccount 0)
          (nlist (ts-dense-b sim)) (ncount 0))
      (declare (type fixnum ccount ncount))
      (loop
        (when (or (not anchored) (= pos start))
          (incf (ts-gen sim))
          (let ((g (ts-gen sim)) (marks (ts-marks sim))
                (stride (tp-mark-stride program)))
            (dotimes (k ccount) (setf (aref marks (* stride (aref clist k))) g)))
          (setf ccount (%add-thread-fn sim clist nil ccount (tp-start program)
                                       pos pos input end multiline 0)))
        (incf (ts-gen sim))
        (setf ncount 0)
        (dotimes (k ccount)
          (let ((id (aref clist k)))
            (if (eq (svref kinds id) :accept)
                (funcall visit id)
                (when (and (< pos end) (funcall (svref tests id) (char input pos)))
                  (setf ncount (%add-thread-fn sim nlist nil ncount (aref next1 id)
                                               0 (1+ pos) input end multiline 0))))))
        (when (>= pos end) (return))
        (incf pos)
        (rotatef clist nlist)
        (setf ccount ncount)))
    (%publish (compiled-thompson-regex-sim compiled) sim)))

(defun stepper-live-tags (s)
  "The tags STILL REACHABLE from the stepper's live states — the
   narrowing candidate set, not the set that has already accepted.

   This is the transformer of the typed-stream conversation made
   literal: feed `2`, and :date :datetime :integer :decimal :gyear are
   all still possible; feed on to `2026-`, and only :date and :datetime
   are; feed a letter, and the set is empty before the value ends.
   Computed from the compile-time REACH masks, so a query costs one OR
   per live state rather than a search."
  (%check-stepper-owner s 'stepper-live-tags)
  (let* ((compiled (regex-stepper-compiled s))
         (program (compiled-thompson-regex-program compiled)))
    (%check-tagged compiled "stepper-live-tags")
    (cond
      ((regex-stepper-dead s) '())
      ((regex-stepper-use-dfa-p s)
       ;; A slot read: REACH-MASK was computed ONCE at intern time (D5)
       ;; instead of the OR-loop below running on every query. This is
       ;; what closed the gap in the deciding comparison (B4b) from a
       ;; 1.6-3.3x loss to competitive — see docs/lazy-dfa-scope.md.
       (%decode-tag-mask program (dfas-reach-mask (regex-stepper-dfa-state s))))
      (t
       (let ((reach (tp-reach program))
             (mask 0))
         ;; RAW, not CLOSED: a successor blocked behind an end-anchor
         ;; is still reachable, and excluding it would drop :date from
         ;; the live set on the very last character of a date.
         (dotimes (k (regex-stepper-raw-count s))
           (setf mask (logior mask (aref reach (aref (regex-stepper-raw s) k)))))
         (%decode-tag-mask program mask))))))

;;; ===================================================================
;;; The lexer door — longest prefix, then captures over exactly the span
;;; ===================================================================
;;;
;;; docs/pike-vm-scope.md D7/D8, docs/regex-engine-scope.md C3/N7/N8.
;;; A lexer asks a different question from fn:matches: not "is there a
;;; match" or "where is the leftmost-first one", but "how long is the
;;; token starting HERE, which pattern is it, and what are its parts".
;;;
;;; THE CONTRACT. [START, END) is the token's whole input: `^` holds at
;;; START and `$` only at END. The token's end is the LONGEST position at
;;; which the machine accepts — maximal munch, what lex, flex and re2c do,
;;; so `if` against "iffy" is the identifier — and its tag is the pattern
;;; declared FIRST among those accepting there. An untagged regex answers
;;; tag T. An empty token (end = START) is a legitimate answer; what a
;;; lexer does with it is the lexer's business.
;;;
;;; TWO PASSES, RE2's split. A DFA state is a set with no priority in it,
;;; so the DFA can answer the END and the tag but not the groups. The span
;;; pass walks the lazy DFA; the capture pass runs the Pike VM over exactly
;;; the token, and only when the chosen pattern has groups. Group-free
;;; tokens therefore cost one DFA walk and allocate nothing.
;;;
;;; The capture pass is `^(?:P)$` on the token — PCRE's groups for it are
;;; the oracle — with two details that make it so. (1) `$` still means END,
;;; not the token's end: the run's length is the token's when the token
;;; reaches END and one more otherwise. Over the token alone, `(a$)|(a)` on
;;; "ab" would let branch 1 accept at 1 and report group 1. (2) An accept
;;; BEFORE the token's end is ignored, never a cut: in `a|ab` on "ab" the
;;; `a` thread accepts first and outranks `ab`, and cutting there would
;;; discard the only thread that reaches 2.
;;;
;;; MULTILINE is refused: `:line-start`/`:line-end` read the characters
;;; around a position, which at a token's edges lie outside it, and no
;;; lexer has asked for them.

(defun %check-lexable (compiled who)
  (unless (compiled-thompson-regex-p compiled)
    (error "~a: needs a :thompson regex or a tagged machine, not ~S" who compiled))
  (when (or (compiled-thompson-regex-multiline compiled)
            (tp-context-asserts (compiled-thompson-regex-program compiled)))
    (error "~a: an anchor that reads neighbouring characters (multiline ~
            `^`/`$`, a word boundary) cannot lex — it would read characters ~
            outside the token" who)))

(declaim (inline %dfa-accept-mask))

(defun %dfa-accept-mask (state tagged at-end)
  "The accepting tags of STATE as a bitmask — for an untagged program, 1
   when it accepts — counting the `$`-dependent accepts only AT-END."
  (if tagged
      (logior (dfas-accept-open-mask state)
              (if at-end (dfas-accept-real-end-mask state) 0))
      (if (or (dfas-accept-open-p state)
              (and at-end (dfas-accept-real-end-p state)))
          1 0)))

(defun %dfa-longest-prefix (compiled s start end)
  "Span pass over the characters of S: (values token-end mask), or NIL.
   Walks from the interned start state, whose AT-START-P closure puts `^`
   at START; stops at :DEAD or END."
  (declare (type simple-string s) (type fixnum start end))
  (let* ((program (compiled-thompson-regex-program compiled))
         (tagged (tp-tags program))
         (state (%dfa-start-state compiled program))
         (best-end nil) (best-mask 0) (i start))
    (declare (type fixnum i) (type (integer 0) best-mask))
    (loop
      (let ((mask (%dfa-accept-mask state tagged (= i end))))
        (when (plusp mask) (setf best-end i best-mask mask)))
      (when (= i end) (return))
      (setf state (%dfa-step compiled program state (schar s i)))
      (when (eq state :dead) (return))
      (incf i))
    (values best-end best-mask)))

(declaim (inline %utf8-char-at))

(defun %utf8-char-at (buffer i)
  "The character whose UTF-8 encoding starts at BUFFER[I], and its width —
   %DECODE-UTF8-INTO's arithmetic, one character at a time."
  (declare (type (simple-array (unsigned-byte 8) (*)) buffer) (type fixnum i))
  (let ((b (aref buffer i)))
    (cond ((< b #x80) (values (code-char b) 1))
          ((< b #xE0) (values (code-char (logior (ash (logand b #x1F) 6)
                                                 (logand (aref buffer (+ i 1)) #x3F)))
                              2))
          ((< b #xF0) (values (code-char (logior (ash (logand b #x0F) 12)
                                                 (ash (logand (aref buffer (+ i 1)) #x3F) 6)
                                                 (logand (aref buffer (+ i 2)) #x3F)))
                              3))
          (t (values (code-char (logior (ash (logand b #x07) 18)
                                        (ash (logand (aref buffer (+ i 1)) #x3F) 12)
                                        (ash (logand (aref buffer (+ i 2)) #x3F) 6)
                                        (logand (aref buffer (+ i 3)) #x3F)))
                     4)))))

(defun %dfa-longest-prefix-octets (compiled buffer start end)
  "Span pass over UTF-8 BUFFER[START, END): (values byte-end char-count
   mask), or NIL. Decodes ONE character per DFA step — decoding the rest of
   the range per token would make a lexer over a large buffer quadratic."
  (declare (type (simple-array (unsigned-byte 8) (*)) buffer) (type fixnum start end))
  (let* ((program (compiled-thompson-regex-program compiled))
         (tagged (tp-tags program))
         (state (%dfa-start-state compiled program))
         (best-end nil) (best-chars 0) (best-mask 0) (i start) (chars 0))
    (declare (type fixnum i chars best-chars) (type (integer 0) best-mask))
    (loop
      (let ((mask (%dfa-accept-mask state tagged (>= i end))))
        (when (plusp mask) (setf best-end i best-chars chars best-mask mask)))
      (when (>= i end) (return))
      (multiple-value-bind (char width) (%utf8-char-at buffer i)
        (setf state (%dfa-transition compiled program state char))
        (when (eq state :dead) (return))
        (incf i width)
        (incf chars)))
    (values best-end best-chars best-mask)))

(defmacro %dfa-walk-octets (compiled program buffer end vec from alphabet)
  "The anchored DFA's walk over the UTF-8 octets BUFFER[FROM, END), begun in
   the state whose vector VEC is: (values match-p handled-p), HANDLED-P NIL
   when a state reached has no vector or a sequence runs past END. The
   loop of %DFA-MATCH-P-OCTETS, which begins it at the start state, and of
   %DFA-MATCH-P-OCTETS-FROM, which the range matcher begins where its own
   loop stopped; written once here and compiled into each, so the first
   is the code it was before the second existed. COMPILED, PROGRAM, BUFFER
   and END are variables of the caller's; ALPHABET is the states'."
  `(let* ((alphabet ,alphabet)
          (ascii (alpha-ascii alphabet))
          (nc (alpha-count alphabet))
          (v ,vec)
          (i ,from))
     ;; unchecked: END is within BUFFER (the caller checks), a class is
     ;; below NC, and a VEC holds NC + 2
     (declare (type simple-vector v) (type alphabet alphabet)
              (type (simple-array fixnum (*)) ascii) (type fixnum nc i)
              (optimize speed (safety 0)))
     (loop
       (when (svref v (1+ nc)) (return (values t t)))
       (when (>= i ,end)
         (let ((state (svref v nc)))
           (declare (type dfa-state state))
           (return (values (or (dfas-accept-open-p state) (dfas-accept-real-end-p state)) t))))
       (let ((b (aref ,buffer i)) (width 1) (ch nil) (k 0))
         (declare (type (unsigned-byte 8) b) (type fixnum width k))
         (if (< b 128)
             (setf k (aref ascii b))
             (progn
               (setf width (cond ((< b #xE0) 2) ((< b #xF0) 3) (t 4)))
               ;; a sequence cut short by END: the decoder's to answer
               (when (> (+ i width) ,end) (return (values nil nil)))
               (setf ch (%utf8-char-at ,buffer i)
                     k (char-class-id alphabet ch))))
         (let ((next (svref v k)))
           (incf i width)
           (cond ((eq next :dead) (return (values nil t)))
                 (next (setf v next))
                 ;; not cached yet: computed (and cached), then on from
                 ;; that state's vector
                 (t (let ((st (%dfa-transition ,compiled ,program (svref v nc)
                                               (or ch (code-char b)))))
                      (when (eq st :dead) (return (values nil t)))
                      (let ((nv (dfas-vec st)))
                        (if nv (setf v nv) (return (values nil nil))))))))))))

(defun %dfa-match-p-octets (compiled buffer start end)
  "(values match-p handled-p): %DFA-MATCH-P over the UTF-8 octets
   BUFFER[START, END) where they lie, no string made. It walks the states'
   vectors (%DFA-MAKE-VEC) as %DFA-MATCH-P does: an octet under 128 is its
   own code, so its class is the ASCII table's; a longer sequence is
   decoded by %UTF8-CHAR-AT and classed by CHAR-CLASS-ID. HANDLED-P is NIL,
   and the caller decodes into its scratch string as before, when the
   start state has no vector (a cold regex, or no alphabet), a state
   reached has none, or a sequence runs past END."
  (declare (type (simple-array (unsigned-byte 8) (*)) buffer) (type fixnum start end))
  (let* ((program (compiled-thompson-regex-program compiled))
         (state (%dfa-start-state compiled program))
         (v (dfas-vec state)))
    (if (null v)
        (values nil nil)
        (%dfa-walk-octets compiled program buffer end v start (dfas-alphabet state)))))

(defun %dfa-match-p-octets-from (compiled buffer end vec from)
  "(values match-p handled-p): %DFA-MATCH-P-OCTETS' walk begun at octet
   FROM in the state whose vector VEC is, for the range matcher
   (XPATH-REGEX-RANGE-MATCHER), which walked the octets before FROM itself.
   A state has a vector only when it is keyed by the program's alphabet
   (%DFA-MAKE-VEC), so with VEC in hand that alphabet is there."
  (declare (type (simple-array (unsigned-byte 8) (*)) buffer) (type fixnum end from)
           (type simple-vector vec))
  (let ((program (compiled-thompson-regex-program compiled)))
    (%dfa-walk-octets compiled program buffer end vec from (program-alphabet program))))

(defun %range-matcher-rest (cr buffer start end vec from)
  "The range matcher's answer for BUFFER[START, END) once its own loop has
   stopped at octet FROM, in the state whose vector VEC is: the anchored
   walk on from there (%DFA-MATCH-P-OCTETS-FROM), and the decoded string
   (%MATCH-RANGE-DECODED) for what that leaves unanswered."
  (declare (type (simple-array (unsigned-byte 8) (*)) buffer) (type fixnum start end from))
  (multiple-value-bind (hit handled) (%dfa-match-p-octets-from cr buffer end vec from)
    (if handled
        hit
        (%match-range-decoded cr buffer start end))))

(defun %nfa-longest-prefix (compiled char-at start end)
  "The span pass without the DFA — guard 14's other path, for
   *DFA-ENABLED* NIL. CHAR-AT maps a source index to (values char
   next-index). (values token-end char-count mask), or NIL.

   The stepper's RAW/CLOSED discipline: close the raw successors at each
   position with the end held open, or at the true end once END is
   reached, read the accepts there, then step the closed set over one
   character into the next raw set."
  (declare (type function char-at) (type fixnum start end))
  (let* ((program (compiled-thompson-regex-program compiled))
         (kinds (tp-kinds program))
         (tests (tp-tests program))
         (next1 (tp-next1 program))
         (tags (tp-tags program))
         (sim (%borrow-sim compiled program))
         (closed (ts-dense-a sim))
         (raw (ts-dense-b sim))
         (raw-count 1) (i start) (p 0)
         (best-end nil) (best-chars 0) (best-mask 0))
    (declare (type fixnum raw-count i p best-chars) (type (integer 0) best-mask))
    (setf (aref raw 0) (tp-start program))
    (loop
      (let ((at-end (>= i end)) (count 0) (mask 0))
        (declare (type fixnum count) (type (integer 0) mask))
        (incf (ts-gen sim))
        (dotimes (k raw-count)
          (setf count (%add-thread-fn sim closed nil count (aref raw k) 0 p ""
                                      (if at-end p +stepper-open-end+) nil 0)))
        (dotimes (k count)
          (let ((id (aref closed k)))
            (when (eq (svref kinds id) :accept)
              (setf mask (logior mask (if tags (ash 1 (cdr (svref tags id))) 1))))))
        (when (plusp mask) (setf best-end i best-chars p best-mask mask))
        (when at-end (return))
        (multiple-value-bind (char next-i) (funcall char-at i)
          (setf raw-count 0)
          (dotimes (k count)
            (let ((id (aref closed k)))
              (when (and (not (eq (svref kinds id) :accept))
                         (funcall (svref tests id) char))
                (setf (aref raw raw-count) (aref next1 id))
                (incf raw-count))))
          (when (zerop raw-count) (return))
          (setf i next-i)
          (incf p))))
    (%return-sim compiled sim)
    (values best-end best-chars best-mask)))

(defun %capture-span (compiled input count len wanted offset)
  "The capture pass: the Pike VM over INPUT[0, COUNT) — the token, copied
   or decoded — with LEN as the assertions' end (COUNT when the token
   reaches END, COUNT + 1 when input follows it). Returns the row of the
   first thread, in priority order, that accepts at COUNT for the tag of
   declaration index WANTED (any accept, untagged), as the groups vector of
   that tag's table with OFFSET added to every position. Accepts before
   COUNT are ignored, not cut — see the section header."
  (declare (type simple-string input) (type fixnum count len wanted offset))
  (let* ((program (compiled-thompson-regex-program compiled))
         (kinds (tp-kinds program))
         (tests (tp-tests program))
         (next1 (tp-next1 program))
         (tags (tp-tags program))
         (table (if tags
                    (svref (tp-tag-tables program) wanted)
                    (tp-capture-table program)))
         (w (tp-row-width program))
         (sim (%borrow-sim compiled program))
         (row (ts-row sim))
         (clist (ts-dense-a sim)) (ccaps (ts-caps-a sim))
         (nlist (ts-dense-b sim)) (ncaps (ts-caps-b sim))
         (ccount 0) (found nil))
    (declare (type fixnum w ccount))
    (setf (ts-carry sim) row)
    (setf ccount (%seed-thread sim program clist nil ccaps row 0 0 input len nil
                               (if tags (aref (tp-tag-starts program) wanted) (tp-start program))))
    (loop for pos of-type fixnum from 0
          do (let ((ncount 0))
               (declare (type fixnum ncount))
               (incf (ts-gen sim))
               (setf (ts-emit-caps sim) ncaps)
               (dotimes (k ccount)
                 (let ((id (aref clist k)))
                   (cond ((eq (svref kinds id) :accept)
                          (when (and (= pos count)
                                     (or (null tags) (= (cdr (svref tags id)) wanted)))
                            (replace row ccaps :start2 (* k w) :end2 (* (1+ k) w))
                            (setf found t)
                            (return)))
                         ((and (< pos count) (funcall (svref tests id) (schar input pos)))
                          (replace row ccaps :start2 (* k w) :end2 (* (1+ k) w))
                          (setf ncount (%add-thread-fn sim nlist nil ncount (aref next1 id)
                                                       0 (1+ pos) input len nil 0))))))
               (when (or found (>= pos count)) (return))
               (rotatef clist nlist)
               (rotatef ccaps ncaps)
               (setf ccount ncount)))
    (let ((groups (and found (%row-groups program table row offset))))
      (setf (ts-carry sim) nil (ts-emit-caps sim) nil)
      (%publish (compiled-thompson-regex-sim compiled) sim)
      (unless found
        (error "lex: the capture pass found no accept at the token end the ~
                span pass chose (length ~d, tag index ~d) — the two passes ~
                disagree" count wanted))
      groups)))

(defun %lex-table (program index)
  "The capture table the token of declaration INDEX is read through, or NIL
   when that pattern has no groups."
  (let ((table (if (tp-tags program)
                   (let ((tables (tp-tag-tables program)))
                     (and tables (svref tables index)))
                   (tp-capture-table program))))
    (and table (plusp (capture-table-group-count table)) table)))

(defun %lowest-tag (program mask)
  "(values tag index) for the lowest set bit of MASK — declaration order
   breaks the tie — or T and 0 for an untagged program."
  (declare (type (integer 0) mask))
  (let ((index (1- (integer-length (logand mask (- mask))))))
    (if (tp-tags program)
        (values (svref (tp-tag-vector program) index) index)
        (values t 0))))

(defun lex-token (compiled input &key (start 0) end (captures t))
  "The token starting at START in INPUT: (values TAG TOKEN-END GROUPS), or
   (values NIL NIL NIL) when nothing accepts, not even an empty token.

   TOKEN-END is the longest accepting position (a character index into
   INPUT); TAG the first-declared pattern accepting there (T for an
   untagged regex). GROUPS is that pattern's numbered group vector —
   index N is group N's (start . end) in INPUT, or NIL — when CAPTURES is
   true and the pattern has groups, and NIL otherwise. `^` holds at START,
   `$` at END (default the length of INPUT). See the section header for
   the contract and the two passes."
  (%check-lexable compiled "lex-token")
  (let* ((s (coerce input 'simple-string))
         (end (or end (length s)))
         (program (compiled-thompson-regex-program compiled)))
    (declare (type fixnum start end))
    (let ((tl (and *literal-trie-enabled* (compiled-thompson-regex-literals compiled))))
      (when tl
        (return-from lex-token (%lex-token-literals compiled tl s start end captures))))
    (multiple-value-bind (token-end mask)
        (if *dfa-enabled*
            (%dfa-longest-prefix compiled s start end)
            (multiple-value-bind (e c m)
                (%nfa-longest-prefix compiled
                                     (lambda (i) (values (schar s i) (1+ i)))
                                     start end)
              (declare (ignore c))
              (values e m)))
      (if (null token-end)
          (values nil nil nil)
          (multiple-value-bind (tag index) (%lowest-tag program mask)
            (let ((table (and captures (%lex-table program index))))
              (values tag token-end
                      (and table
                           (let* ((count (- token-end start))
                                  (scratch (%borrow-scratch compiled count)))
                             (replace scratch s :start2 start :end2 token-end)
                             (prog1 (%capture-span compiled scratch count
                                                   (if (= token-end end) count (1+ count))
                                                   index start)
                               (%return-scratch compiled scratch)))))))))))

(defun lex-token-range (compiled buffer start end &key (captures t))
  "The token starting at byte START of the UTF-8 octets BUFFER[START, END):
   (values TAG BYTE-END CHAR-LENGTH GROUPS), or four NILs.

   BYTE-END is the token's end as a byte index into BUFFER, CHAR-LENGTH
   its length in characters (David, 2026-09-14: a lexer over bytes wants
   both). GROUPS is as LEX-TOKEN's, with each (start . end) in CHARACTERS
   counted from START — a byte buffer has no character origin of its own.
   No string is built for the span pass; the capture pass decodes the token
   alone into the borrowed scratch."
  (%check-lexable compiled "lex-token-range")
  ;; A TYPEP test, not CHECK-TYPE: CHECK-TYPE may assign BUFFER, and the
  ;; NFA path's closure captures it, so SBCL boxed BUFFER in a value cell —
  ;; 16 bytes on every call, DFA path included (guard 15, 2026-09-15).
  (unless (typep buffer '(simple-array (unsigned-byte 8) (*)))
    (error 'type-error :datum buffer :expected-type '(simple-array (unsigned-byte 8) (*))))
  (let ((program (compiled-thompson-regex-program compiled)))
    (declare (type fixnum start end))
    (multiple-value-bind (byte-end chars mask)
        (if *dfa-enabled*
            (%dfa-longest-prefix-octets compiled buffer start end)
            (%nfa-longest-prefix compiled
                                 (lambda (i)
                                   (multiple-value-bind (char width) (%utf8-char-at buffer i)
                                     (values char (+ i width))))
                                 start end))
      (if (null byte-end)
          (values nil nil nil nil)
          (multiple-value-bind (tag index) (%lowest-tag program mask)
            (let ((table (and captures (%lex-table program index))))
              (values tag byte-end chars
                      (and table
                           (let ((scratch (%borrow-scratch compiled chars)))
                             (%decode-utf8-into buffer start byte-end scratch)
                             (prog1 (%capture-span compiled scratch chars
                                                   (if (= byte-end end) chars (1+ chars))
                                                   index 0)
                               (%return-scratch compiled scratch)))))))))))

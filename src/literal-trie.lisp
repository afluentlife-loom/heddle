;;;; literal-trie.lisp — the literal half of a tagged alternation.
;;;;
;;;; WHY. A tagged alternation of many plain literals — a keyword table, an
;;;; enumeration, a vocabulary of names — is the case the state-set engines
;;;; are worst at. The simulation carries one live thread per literal that
;;;; still agrees with the input, and the lazy DFA, which would collapse them
;;;; into what is in effect a trie, discovers that trie one state at a time
;;;; under a budget sized for subset construction's worst case
;;;; (+DFA-STATE-BUDGET+, 512). A literal set's automaton is not a worst
;;;; case: it is known exactly at compile time and its size is the total
;;;; length of the literals. Measured 2026-09-28 (8-letter random keys):
;;;; lex-token 50 ns at 60 tags, 1.2 µs at 100, 166 µs at 10,000 — the
;;;; budget clearing and rebuilding — against gethash's flat 17 ns.
;;;;
;;;; WHAT. COMPILE-TAGGED-ALTERNATION splits its patterns in two: the plain
;;;; literals (an XPath-dialect string with no metacharacter, optionally
;;;; led by `^` and/or ended by `$`) go into a trie built here, eagerly,
;;;; with no budget; everything else compiles to a RESIDUAL tagged machine
;;;; whose tags are the patterns' original indices. The tagged queries ask
;;;; both and merge by declaration index, so priority is exactly what a
;;;; single machine would give. The full program is still built, and every
;;;; other entry point (the stepper, the range lexer, match-p, scan) uses it
;;;; unchanged; *LITERAL-TRIE-ENABLED* NIL sends the tagged queries back to
;;;; it too, which is how the two are compared.
;;;;
;;;; A literal's ANCHOR KIND says where it may match: :exact (`^lit$`) only
;;;; as the whole input, :start (`^lit`) at its start, :end (`lit$`) ending
;;;; at its end, :none anywhere. A lexer's token always starts at START, so
;;;; for LEX-TOKEN :start and :none are the same and :exact and :end both
;;;; need the token to reach END.

(in-package #:heddle)

(defvar *literal-trie-enabled* t
  "When true, the tagged queries (MATCH-TAGGED, MATCH-TAGGED-ALL, LEX-TOKEN)
   answer a tagged alternation's plain literals from a trie built at compile
   time. NIL sends them through the state-set program, as before the trie;
   the answers must be the same, and the differential tests compare them.")

(defvar *literal-trie-min-nodes* 256
  "Build the trie only when the literals make at least this many nodes.
   Below it the lazy DFA holds the same automaton inside its budget
   (+DFA-STATE-BUDGET+, 512 — a literal set's DFA has about one state per
   trie node) and one machine is cheaper than a trie plus a residual one:
   measured 2026-09-28, the XPath lexer's 36 rules ran 88 ns/token as one
   machine and 107 split. Half the budget is where it starts to thrash —
   60 eight-letter keys interned 443 states. The tests bind it to 0.")

(defstruct (trie-node (:constructor %make-trie-node))
  ;; (INDEX . KIND) for each literal ending here, ascending by INDEX.
  (ends '() :type list)
  ;; Children: KEYS[i] leads to KIDS[i]. Always complete; DENSE is only an
  ;; accelerator over the ASCII ones, built when the fan-out is wide.
  (keys "" :type simple-string)
  (kids #() :type simple-vector)
  (dense nil :type (or null simple-vector))
  ;; While building: an alist (char . node), frozen into KEYS/KIDS.
  (building '() :type list))

(defconstant +trie-dense-fanout+ 6
  "A node with more children than this gets a 128-slot ASCII index.")

(defstruct (tagged-literals (:conc-name tl-))
  "The literal half of a tagged alternation, and the machine for the rest."
  (root nil)
  ;; Does any literal match away from the start? Then a search must walk
  ;; from every position, not just the first.
  (unanchored-p nil :type boolean)
  ;; A COMPILED-THOMPSON-REGEX for the non-literal patterns, tagged by their
  ;; original indices, or NIL when every pattern was a literal.
  (residual nil))

(declaim (inline %trie-child))
(defun %trie-child (node ch)
  (declare (type trie-node node) (type character ch)
           (optimize (speed 3) (safety 0)))
  (let ((dense (trie-node-dense node))
        (code (char-code ch)))
    (if (and dense (< code 128))
        (svref dense code)
        (let ((p (position ch (trie-node-keys node))))
          (and p (svref (trie-node-kids node) p))))))

(defun %trie-insert (root literal index kind)
  (let ((node root))
    (loop for ch across literal
          do (let ((next (cdr (assoc ch (trie-node-building node)))))
               (unless next
                 (setf next (%make-trie-node))
                 (push (cons ch next) (trie-node-building node)))
               (setf node next)))
    (push (cons index kind) (trie-node-ends node))))

(defun %trie-freeze (root)
  "Turn every node's building alist into KEYS/KIDS (and DENSE when wide),
   and order its ENDS by index. Iterative: a literal can be long. Returns
   ROOT and the number of nodes."
  (let ((stack (list root)) (count 0))
    (loop while stack
          do (incf count)
             (let* ((node (pop stack))
                    (pairs (reverse (trie-node-building node))))
               (setf (trie-node-keys node) (coerce (mapcar #'car pairs) 'simple-string)
                     (trie-node-kids node) (coerce (mapcar #'cdr pairs) 'simple-vector)
                     (trie-node-ends node) (sort (trie-node-ends node) #'< :key #'car)
                     (trie-node-building node) '())
               (when (> (length pairs) +trie-dense-fanout+)
                 (let ((dense (make-array 128 :initial-element nil)))
                   (loop for (ch . kid) in pairs
                         when (< (char-code ch) 128)
                           do (setf (svref dense (char-code ch)) kid))
                   (setf (trie-node-dense node) dense)))
               (dolist (p pairs) (push (cdr p) stack))))
    (values root count)))

(defun %escaped-at-p (pattern i floor)
  "Is PATTERN[I] escaped — preceded by an odd run of backslashes at or
   after FLOOR?"
  (oddp (loop for j downfrom (1- i) to floor
              while (char= (char pattern j) #\\)
              count t)))

(defun %plain-literal (pattern)
  "(values LITERAL KIND) when PATTERN is a plain XPath-dialect literal —
   ordinary characters and single-character escapes, optionally led by `^`
   and/or ended by `$` — or NIL for anything the regex parser must see.
   Refusal is always safe: a pattern not taken here goes to the residual
   machine, which is the engine proper."
  (when (and (stringp pattern) (plusp (length pattern)))
    (let* ((n (length pattern))
           (lead (char= (char pattern 0) #\^))
           (start (if lead 1 0))
           (trail (and (> n start)
                       (char= (char pattern (1- n)) #\$)
                       (not (%escaped-at-p pattern (1- n) start))))
           (end (if trail (1- n) n))
           (out (make-string-output-stream)))
      (loop with i = start
            while (< i end)
            do (let ((c (char pattern i)))
                 (cond ((char= c #\\)
                        (when (>= (1+ i) end) (return-from %plain-literal nil))
                        (let* ((e (char pattern (1+ i)))
                               (lit (case e
                                      (#\n #\Newline) (#\r #\Return) (#\t #\Tab)
                                      (t (and (find e "\\|.-^$?*+{}()[]") e)))))
                          (unless lit (return-from %plain-literal nil))
                          (write-char lit out)
                          (incf i 2)))
                       ((find c "|.?*+{}()[]^$") (return-from %plain-literal nil))
                       (t (write-char c out) (incf i)))))
      (let ((literal (get-output-stream-string out)))
        (and (plusp (length literal))
             (values literal (cond ((and lead trail) :exact)
                                   (lead :start)
                                   (trail :end)
                                   (t :none))))))))

(defun %literal-trie (literals)
  "LITERALS: a list of (INDEX LITERAL KIND). (values ROOT NODE-COUNT
   UNANCHORED-P)."
  (let ((root (%make-trie-node))
        (unanchored nil))
    (loop for (index literal kind) in literals
          do (%trie-insert root literal index kind)
             (when (member kind '(:none :end)) (setf unanchored t)))
    (multiple-value-bind (root count) (%trie-freeze root)
      (values root count unanchored))))

(defmacro %do-trie-ends ((index kind pos) (root s from end) &body body)
  "Walk ROOT over S from FROM, binding POS to the position after each
   character consumed and running BODY for every (INDEX . KIND) ending
   there, until the trie or the input runs out."
  (let ((node (gensym "NODE")) (entry (gensym "ENTRY")))
    `(let ((,node ,root))
       (declare (type (or null trie-node) ,node))
       (loop for ,pos of-type fixnum from (1+ ,from) to ,end
             do (setf ,node (%trie-child ,node (schar ,s (1- ,pos))))
                (unless ,node (return))
                (dolist (,entry (trie-node-ends ,node))
                  (let ((,index (car ,entry)) (,kind (cdr ,entry)))
                    (declare (ignorable ,index ,kind))
                    ,@body))))))

(defun %trie-search-min (tl s)
  "The lowest index of a literal matching S under search semantics, or NIL."
  (declare (type simple-string s))
  (let ((root (tl-root tl)) (len (length s)) (best nil))
    (declare (type fixnum len))
    (flet ((take (index) (when (or (null best) (< index best)) (setf best index))))
      (%do-trie-ends (index kind pos) (root s 0 len)
        (when (or (or (eq kind :start) (eq kind :none))
                  (= pos len))
          (take index)))
      (when (tl-unanchored-p tl)
        (loop for from from 1 below len
              do (%do-trie-ends (index kind pos) (root s from len)
                   (when (or (eq kind :none)
                             (and (eq kind :end) (= pos len)))
                     (take index))))))
    best))

(defun %trie-search-all (tl s)
  "Every index of a literal matching S under search semantics, ascending,
   without repeats."
  (declare (type simple-string s))
  (let ((root (tl-root tl)) (len (length s)) (hits '()))
    (declare (type fixnum len))
    (%do-trie-ends (index kind pos) (root s 0 len)
      (when (or (or (eq kind :start) (eq kind :none)) (= pos len))
        (push index hits)))
    (when (tl-unanchored-p tl)
      (loop for from from 1 below len
            do (%do-trie-ends (index kind pos) (root s from len)
                 (when (or (eq kind :none) (and (eq kind :end) (= pos len)))
                   (push index hits)))))
    (sort (remove-duplicates hits) #'<)))

(defun %trie-longest-prefix (tl s start end)
  "(values TOKEN-END INDEX) for the longest literal token at START — the
   lowest index among those ending there — or NIL."
  (declare (type simple-string s) (type fixnum start end))
  (let ((best-end nil) (best-index nil))
    (%do-trie-ends (index kind pos) ((tl-root tl) s start end)
      (when (or (or (eq kind :start) (eq kind :none)) (= pos end))
        ;; positions only grow, so a later accept is a longer token; the
        ;; ENDS are ascending, so the first taken at a position is lowest
        (unless (eql best-end pos)
          (setf best-end pos best-index index))))
    (values best-end best-index)))

;;; ── The glue COMPILE-TAGGED-ALTERNATION and the tagged queries call.
;;; Everything below reaches into thompson.lisp, which loads after this
;;; file; these are plain calls, resolved at run time.

(defun %split-literals (pairs case-insensitive multiline single-line extended)
  "The TAGGED-LITERALS for PAIRS, or NIL when none is a plain literal. A
   flag that changes what a literal means (case folding, multiline
   anchors, extended whitespace) keeps the whole alternation on the state-set
   path rather than teaching the trie each one."
  (unless (or case-insensitive multiline extended)
    (let ((literals '()) (others '()))
      (loop for (nil . pattern) in pairs
            for index from 0
            do (multiple-value-bind (literal kind) (%plain-literal pattern)
                 (if literal
                     (push (list index literal kind) literals)
                     (push (cons index pattern) others))))
      (when literals
        (multiple-value-bind (root count unanchored) (%literal-trie (nreverse literals))
          (when (>= count *literal-trie-min-nodes*)
            (make-tagged-literals
             :root root
             :unanchored-p unanchored
             ;; tagged by ORIGINAL index, so its answers merge by
             ;; declaration order; it has no literals, so no trie of its own
             :residual (and others (compile-tagged-alternation
                                    (nreverse others) :single-line single-line)))))))))

(defun %index-tag (compiled index)
  (svref (tp-tag-vector (compiled-thompson-regex-program compiled)) index))

(defun %tagged-literals-all (compiled tl s)
  (let ((hits (%trie-search-all tl s))
        (residual (tl-residual tl)))
    (when residual
      (setf hits (merge 'list hits (copy-list (match-tagged-all residual s)) #'<)))
    (mapcar (lambda (i) (%index-tag compiled i)) hits)))

(defun %tagged-literals-first (compiled tl s)
  (let* ((a (%trie-search-min tl s))
         (residual (tl-residual tl))
         (b (and residual (match-tagged residual s)))
         (i (if (and a b) (min a b) (or a b))))
    (and i (%index-tag compiled i))))

(defun %lex-token-literals (compiled tl s start end captures)
  "LEX-TOKEN's answer from the trie and the residual machine: the longer
   token wins, and at equal length the lower declaration index — the rule a
   single machine applies (%LOWEST-TAG)."
  (multiple-value-bind (lit-end lit-index) (%trie-longest-prefix tl s start end)
    (multiple-value-bind (res-index res-end res-groups)
        (let ((residual (tl-residual tl)))
          (if residual
              (lex-token residual s :start start :end end :captures captures)
              (values nil nil nil)))
      (cond ((and (null lit-end) (null res-end)) (values nil nil nil))
            ((or (null res-end)
                 (and lit-end (or (> lit-end res-end)
                                  (and (= lit-end res-end) (< lit-index res-index)))))
             (values (%index-tag compiled lit-index) lit-end nil))
            (t (values (%index-tag compiled res-index) res-end res-groups))))))

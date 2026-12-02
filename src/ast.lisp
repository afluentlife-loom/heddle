;;;; ast.lisp — Regex AST node types for XPath regex patterns.

(in-package #:heddle)

;;; ===================================================================
;;; AST node structs
;;; ===================================================================

(defstruct rx-literal
  "Single literal character."
  (char #\Nul :type character))

(defstruct rx-dot
  "Dot — matches any char except \\n, \\r (or all in single-line mode)."
  (single-line-p nil :type boolean))

(defstruct rx-anchor
  "Anchor: :start (^/\\A), :end ($/\\z), :line-start, :line-end."
  (kind :start :type keyword))

(defstruct rx-char-class
  "Character class [abc], [a-z], [^...], with optional subtraction [a-z-[aeiou]].
   MEMBERS is a list of items, each either:
     - a character (single char)
     - (start . end) cons (range)
     - a rx-property, rx-xml-class, or rx-shorthand struct (embedded class)"
  (members nil :type list)
  (negated-p nil :type boolean)
  (subtracted nil))  ; another rx-char-class, or nil

(defstruct rx-property
  "Unicode property: \\p{Lu}, \\P{Lu}, \\p{IsBasicLatin}, etc."
  (name "" :type string)
  (negated-p nil :type boolean))

(defstruct rx-xml-class
  "XML character class: \\i, \\I, \\c, \\C.

   NEGATION IS A BOOLEAN, not a case-distinguished KIND. CL's reader
   upcases, so :i and :I are the SAME keyword — the original
   (if (char= ch #\\i) :i :I) produced one value for both spellings and
   made \\I behave as \\i. See RX-PROPERTY, which got this right from
   the start, and the 2026-08-20 note in SHORTHAND-TEST."
  (kind :i :type keyword)
  (negated-p nil :type boolean))

(defstruct rx-shorthand
  "Shorthand class: \\d \\D \\s \\S \\w \\W.

   NEGATION IS A BOOLEAN — see RX-XML-CLASS for why a case-distinguished
   keyword cannot work in Common Lisp."
  (kind :d :type keyword)
  (negated-p nil :type boolean))

(defstruct rx-sequence
  "Concatenation of regex nodes."
  (children nil :type list))

(defstruct rx-alternation
  "Alternation: a|b|c."
  (branches nil :type list))

(defstruct rx-group
  "Capturing group: its syntactic INDEX (open-paren order, 1..G) and, when
   the pattern names it, a NAME — a symbol, compared EQ. No XPath 3.1
   pattern names a group; names reach the AST from front ends that have
   them (docs/regex-engine-scope.md N1, N6). Several groups may carry one
   name; BUILD-CAPTURE-TABLE gives them one capture."
  (index 1 :type fixnum)
  (body nil)   ; regex node
  (name nil))  ; symbol or NIL

(defstruct rx-backref
  "Backreference \\1 through \\99. FOLD, when a front end sets it, is the
   character test the captured text is compared with (the s-expression front
   end's CHAR-EQUAL under cl-ppcre's case flag); NIL leaves it to the
   compile's CASE-INSENSITIVE flag. UNSET-EMPTY is the XPath rule, which the
   XPath parser sets: a back-reference to a group that has captured nothing
   matches the zero-length string (F&O 3.1 §5.6.1.4, `If no string has been
   matched by the Nth capturing sub-expression, the back-reference is
   interpreted as matching a zero-length string'), and a capture made in an
   earlier iteration of a repetition holding both is nothing to it
   (COMPILE-QUANTIFIER, QT3 perl-tests p303). NIL is Perl's and cl-ppcre's:
   it fails, and sees the earlier iteration's capture."
  (index 1 :type fixnum)
  (fold nil)
  (unset-empty nil :type boolean))

(defstruct rx-quantifier
  "Quantifier: *, +, ?, {n,m}. Wraps a body node."
  (body nil)      ; regex node
  (min 0 :type fixnum)
  (max nil)       ; nil = unlimited
  (lazy-p nil :type boolean))

(defstruct rx-empty
  "Empty regex (matches empty string).")

(defstruct rx-char-predicate
  "One character matched by an arbitrary TEST — (char -> generalized
   boolean). The char-predicate seam of docs/regex-engine-scope.md §3: a
   front end whose classes are not the XPath dialect's (the s-expression
   front end reproduces cl-ppcre's \\d, \\w, \\s, dot and case rules) builds
   the test itself, and every engine compiles it like any other character
   test. DESCRIPTION is for printing and refusals only."
  (test nil :type (or null function))
  (description nil))

(defstruct rx-lookaround
  "A look-around assertion, XPath 4.0's (F&O 4.0 §6.1.8.3 to 6): BODY must
   match (or, NEGATED-P, must not) at the current position, AHEAD of it or,
   BEHIND-P, ending at it, and nothing is consumed. A group inside a
   positive lookahead captures, from the first evaluation that matches; one
   inside a negative lookahead is numbered and captures nothing. A
   lookbehind's body is alternatives of single-character items, each of a
   fixed length, with no group (the parser sees to it).

   Only the backtracking executor runs these (compiler.lisp, executor.lisp):
   a pattern with one is not a regular expression the automaton routes can
   read, and :AUTO sends it to :native (REGEX-ROUTING-INFO)."
  (body nil)
  (behind-p nil :type boolean)
  (negated-p nil :type boolean))

(defgeneric parse-pattern (pattern &key case-insensitive single-line extended quote)
  (:documentation
   "(values ast group-count fold) for PATTERN, by its type: a list is a
    cl-ppcre-style s-expression (sexp.lisp, in the core), a string the XPath
    dialect (api.lisp, in heddle/xpath). FOLD is the
    character fold a case-insensitive compile of it uses, or NIL. The seam
    that lets engine code — tagged fusion, the binding macros — take either
    without depending on the dialect (docs/regex-engine-scope.md D′)."))

(defun ast-start-anchored-p (node)
  "True when NODE can only match at position 0 — every path through it
   begins with a start-of-string anchor.

   Call this AFTER TRANSFORM-ANCHORS-MULTILINE, which rewrites `^` to
   :LINE-START when multiline is in force. A surviving :START therefore
   means genuine start-of-string, and `^` under multiline correctly
   answers NIL here.

   DELIBERATELY CONSERVATIVE. It answers only for an anchor, a sequence
   whose first child is anchored, and an alternation ALL of whose
   branches are — and NIL for everything else, including a group. A
   false negative costs only the optimisation; a false positive would
   make the engine skip positions where a match exists, which is a
   wrong ANSWER rather than a slow one, so the asymmetry decides the
   design. `(?:^a)*` is the case that argues for it: the repeat can
   match empty, so the pattern is not anchored even though an anchor is
   visible inside it. Guard 10 in test/discipline-guards.lisp pins each
   of those NIL rows."
  (typecase node
    (rx-anchor (eq (rx-anchor-kind node) :start))
    (rx-sequence (let ((children (rx-sequence-children node)))
                   (and children (ast-start-anchored-p (first children)))))
    (rx-alternation (let ((branches (rx-alternation-branches node)))
                      (and branches (every #'ast-start-anchored-p branches))))
    (t nil)))

(defun ast-line-anchored-p (node)
  "True when every match of NODE begins where a line can: every path
   begins with a :START, :LINE-START or :PPCRE-LINE-START anchor, so a match
   starts only at position 0 or just after a #\\Newline (#x0A only: F&O
   3.1 §5.6.2.1, CHECK-ASSERT). As
   conservative as AST-START-ANCHORED-P, and for its reason."
  (typecase node
    (rx-anchor (member (rx-anchor-kind node) '(:start :line-start :ppcre-line-start)))
    (rx-sequence (let ((children (rx-sequence-children node)))
                   (and children (ast-line-anchored-p (first children)))))
    (rx-alternation (let ((branches (rx-alternation-branches node)))
                      (and branches (every #'ast-line-anchored-p branches))))
    (t nil)))

(defun ast-nullable-p (node)
  "True when NODE can match the empty string. Conservative where it cannot
   know: an anchor and a backreference count as nullable."
  (typecase node
    ;; (a look-around consumes nothing, whatever its body would)
    ((or rx-anchor rx-empty rx-backref rx-lookaround) t)
    (rx-sequence (every #'ast-nullable-p (rx-sequence-children node)))
    (rx-alternation (some #'ast-nullable-p (rx-alternation-branches node)))
    (rx-group (ast-nullable-p (rx-group-body node)))
    (rx-quantifier (or (zerop (rx-quantifier-min node))
                       (ast-nullable-p (rx-quantifier-body node))))
    (t nil)))

(defun %ast-repeats-p (node)
  "A quantifier that lets its body match more than once."
  (and (rx-quantifier-p node)
       (let ((max (rx-quantifier-max node)))
         (or (null max) (> max 1)))))

(defun %ast-some-node-p (node predicate)
  "True when PREDICATE holds for NODE or any node below it."
  (or (funcall predicate node)
      (typecase node
        (rx-sequence (some (lambda (c) (%ast-some-node-p c predicate)) (rx-sequence-children node)))
        (rx-alternation (some (lambda (c) (%ast-some-node-p c predicate)) (rx-alternation-branches node)))
        (rx-group (%ast-some-node-p (rx-group-body node) predicate))
        (rx-quantifier (%ast-some-node-p (rx-quantifier-body node) predicate))
        (rx-lookaround (%ast-some-node-p (rx-lookaround-body node) predicate)))))

(defun ast-has-lookaround (ast)
  "True when AST holds a look-around assertion anywhere."
  (%ast-some-node-p ast #'rx-lookaround-p))

(defun ast-capture-zone-p (node)
  "True when NODE has a capturing group whose captured substring F&O 3.1
   §5.6.1.3 leaves implementation-dependent: a group inside a repeating
   construct that contains another repeating construct (nested repetition)
   or whose body can match a zero-length string. Its example is `(a*)+`
   against \"aaaa\" — either \"aaaa\" or \"\" may be captured.

   Routing keeps these off :thompson whenever another backend is the
   reference (regex-engine-scope C4), so :auto never changes an answer the
   REC permits two of."
  (%ast-some-node-p
   node
   (lambda (q)
     (and (%ast-repeats-p q)
          (let ((body (rx-quantifier-body q)))
            (and (%ast-some-node-p body #'rx-group-p)
                 (or (ast-nullable-p body)
                     (%ast-some-node-p body #'%ast-repeats-p))))))))

(defconstant +nfa-state-limit+ 100000
  "The most NFA states COMPILE-AST may be asked to build (AST-NFA-SIZE-ESTIMATE).
   :thompson compiles a counted repetition by UNROLLING — `a{2147483647}`
   asks for four billion states — so it refuses past this, and :AUTO routes
   such a pattern to :native, which counts a large one (C4; plan-0233). XSD's
   `{1,1000}`-style facets stay far below it.")

(defvar *count-repeats-above* 1000
  "A counting compile (:native's, COMPILE-NFA-REGEX-FROM-AST) COUNTS a
   counted repetition whose unrolled copies would take more than this many
   NFA states, instead of unrolling it: one copy of the body between a
   :count-enter and a :count-back state (COMPILE-COUNTED-LOOP), whatever
   the bound. NIL unrolls every repetition, as every compile did before
   plan-0233 — the differential tests bind it so. Read at COMPILE time.

   Unrolling is what kept `^\\P{Ll}(%%%)(:?\\P{Ll}\\1){1112006}\\P{Ll}$'
   from :native: it asked for about eleven million states and was refused
   by +NFA-STATE-LIMIT+, and with a back-reference no other engine may take
   it (unicode-90's fn-matches24). Small repeats stay unrolled; their
   copies are what the backtracker has always run.")

(defun %repeat-counts-p (min max body-size)
  "True when a counting compile counts the repetition {MIN,MAX} (MAX NIL:
   unbounded) of a body of BODY-SIZE states rather than unrolling it — a
   general {n,m} or {n,} (not *, +, ? or {0,0}, which never unroll) whose
   unrolled copies would pass *COUNT-REPEATS-ABOVE*."
  (and *count-repeats-above*
       (not (and (zerop min) (or (eql max 0) (eql max 1) (null max))))
       (not (and (= min 1) (null max)))
       (> (+ 5 (* (+ min (if max (- max min) 1)) (+ body-size 2)))
          *count-repeats-above*)))

(defun ast-nfa-size-estimate (node &optional (limit +nfa-state-limit+) counted)
  "An upper bound on the NFA states COMPILE-AST builds for NODE, or a number
   above LIMIT as soon as one is certain — so the estimate itself never
   multiplies its way into a bignum on `a{2147483647}{2147483647}`.

   COUNTED: the bound for a counting compile (:native's), where a repetition
   %REPEAT-COUNTS-P is built once, its body between two counter states (and,
   for {n,}, once more as the unbounded loop after the count)."
  (labels ((size (n)
             (typecase n
               (rx-sequence (loop for c in (rx-sequence-children n)
                                  sum (size c) into total
                                  when (> total limit) return total
                                  finally (return (max 1 total))))
               (rx-alternation (loop for b in (rx-alternation-branches n)
                                     sum (+ 2 (size b)) into total
                                     when (> total limit) return total
                                     finally (return total)))
               (rx-group (+ 2 (size (rx-group-body n))))
               (rx-lookaround (+ 3 (size (rx-lookaround-body n))))
               (rx-quantifier
                (let* ((body (size (rx-quantifier-body n)))
                       (min (rx-quantifier-min n))
                       (max (rx-quantifier-max n))
                       ;; unrolled copies: MIN required, then MAX-MIN optional
                       ;; (each with a split and an accept), or one loop copy
                       (copies (+ min (if max (- max min) 1))))
                  (cond ((and counted (%repeat-counts-p min max body))
                         (+ 3 body (if max 0 (+ 5 body))))
                        ((> copies (floor limit (+ body 2)))
                         (1+ limit))
                        (t (+ 5 (* copies (+ body 2)))))))
               (t 2))))
    (size node)))

(defun check-nfa-size (ast pattern &optional counted)
  "Refuse PATTERN when AST would compile to more than +NFA-STATE-LIMIT+ NFA
   states — before any is built. COUNTED: for a counting compile (:native's),
   which builds a large counted repetition once (AST-NFA-SIZE-ESTIMATE)."
  (when (> (ast-nfa-size-estimate ast +nfa-state-limit+ counted) +nfa-state-limit+)
    (error "XPath regex: ~S unrolls to more than ~:d NFA states (a counted ~
            repetition); the :thompson engine refuses it — :native and ~
            :ppcre count instead of unrolling"
           pattern +nfa-state-limit+)))

(defstruct (capture-table (:constructor %make-capture-table))
  "Where each capturing group's value lives (docs/regex-engine-scope.md N1).

   A group has a syntactic NUMBER (1..GROUP-COUNT, open-paren order) that
   every numbered consumer reads — fn:group/@nr, `$N`, `\\N`,
   REGEX-GROUP-PARENTS. Its value lives in a SLOT (1..SLOT-COUNT). An
   unnamed group has a slot of its own; groups sharing a NAME share one slot
   (N3), so the capture is one value whichever of them wrote it last. For a
   pattern with no names — every XPath 3.1 pattern — slot = number.

   Vectors are indexed from 1; element 0 is unused, as in a match's group
   vector. SLOT-GROUP holds, per slot, the first group number mapped to it,
   so a named lookup can read the numbered vector."
  (group-count 0 :type fixnum)
  (slot-count 0 :type fixnum)
  (group-slot (make-array 1 :element-type 'fixnum :initial-element 0)
   :type (simple-array fixnum (*)))
  (slot-names (vector nil) :type simple-vector)
  (slot-group (make-array 1 :element-type 'fixnum :initial-element 0)
   :type (simple-array fixnum (*)))
  ;; The names every successful match sets (AST-NAME-MANDATORY-P, N5) —
  ;; recorded here, where the AST is, so a binding checked at first call
  ;; needs no AST.
  (mandatory-names '() :type list))

(defun ast-name-mandatory-p (node name)
  "True when every successful match of NODE sets the capture NAME — every
   path through NODE passes a group carrying it (docs/regex-engine-scope.md
   N5). A sequence needs one such child, an alternation all its branches, a
   quantifier a minimum of at least one; a group named NAME is enough
   whatever its body. Exact for this dialect, which has no lookaround: the
   binding macros declare a mandatory name STRING and any other (OR NULL
   STRING), and a :REQUIRED binding of an optional name is refused."
  (typecase node
    (rx-group (or (eq (rx-group-name node) name)
                  (ast-name-mandatory-p (rx-group-body node) name)))
    (rx-sequence (some (lambda (c) (ast-name-mandatory-p c name)) (rx-sequence-children node)))
    (rx-alternation (let ((branches (rx-alternation-branches node)))
                      (and branches
                           (every (lambda (b) (ast-name-mandatory-p b name)) branches))))
    (rx-quantifier (and (>= (rx-quantifier-min node) 1)
                        (ast-name-mandatory-p (rx-quantifier-body node) name)))
    (t nil)))

(defun capture-table-names (table)
  "The names TABLE's captures carry, in slot order."
  (remove nil (coerce (capture-table-slot-names table) 'list)))

(defun capture-table-name-group (table name)
  "The first group NUMBER capturing under NAME, or NIL. Every group sharing
   the name shows the one capture (N2), so reading this number is reading
   the name."
  (let ((slot (capture-table-slot table name)))
    (and slot (aref (capture-table-slot-group table) slot))))

(defun build-capture-table (ast group-count)
  "The CAPTURE-TABLE of AST, whose groups are numbered 1..GROUP-COUNT.
   Slots are allocated in group-number order: an unnamed group takes a new
   slot, a named group the slot its name already has or a new one. So a
   name-free pattern maps every group to the slot of the same number."
  (let ((groups (make-array (1+ group-count) :initial-element nil)))
    (labels ((walk (node)
               (typecase node
                 (rx-group (setf (svref groups (rx-group-index node)) node)
                           (walk (rx-group-body node)))
                 (rx-sequence (mapc #'walk (rx-sequence-children node)))
                 (rx-alternation (mapc #'walk (rx-alternation-branches node)))
                 (rx-quantifier (walk (rx-quantifier-body node)))
                 (rx-lookaround (walk (rx-lookaround-body node))))))
      (walk ast))
    (let ((group-slot (make-array (1+ group-count) :element-type 'fixnum :initial-element 0))
          (slot-names (list nil))
          (slot-group (list 0))
          (slot-count 0))
      (loop for number from 1 to group-count
            for node = (svref groups number)
            for name = (and node (rx-group-name node))
            for existing = (and name (position name slot-names :test #'eq))
            do (setf (aref group-slot number)
                     (or existing
                         (progn (incf slot-count)
                                (setf slot-names (append slot-names (list name))
                                      slot-group (append slot-group (list number)))
                                slot-count))))
      (%make-capture-table
       :mandatory-names (loop for name in (remove nil slot-names)
                              when (ast-name-mandatory-p ast name) collect name)
       :group-count group-count
       :slot-count slot-count
       :group-slot group-slot
       :slot-names (coerce slot-names 'simple-vector)
       :slot-group (coerce slot-group '(simple-array fixnum (*)))))))

(defun capture-table-slot (table name)
  "The slot NAME captures into, or NIL when TABLE has no such name."
  (and name (position name (capture-table-slot-names table) :test #'eq)))

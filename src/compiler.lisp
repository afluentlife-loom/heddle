;;;; compiler.lisp — Thompson NFA construction from regex AST.
;;;;
;;;; Each AST node compiles to an NFA fragment with a start state and
;;;; accept state. Fragments are composed via concatenation, alternation,
;;;; and quantification.

(in-package #:heddle)

;;; ===================================================================
;;; NFA state
;;; ===================================================================

(defstruct nfa-state
  "Single state in the NFA."
  (kind :match :type keyword)   ; :match :split :accept :assert :backref
                                ; :loop-enter :loop-exit :loop-back (COMPILE-UNBOUNDED-LOOP)
                                ; :count-enter :count-back (COMPILE-COUNTED-LOOP)
  (char-test nil)               ; (char → bool) for :match, or nil
  (charset nil)                 ; where CHAR-TEST's charset comes from, or nil (charset.lisp)
  (next1 nil)                   ; next state (or branch 1 for :split)
  (next2 nil)                   ; branch 2 for :split
  (group-start 0 :type fixnum)  ; >0 if this state opens group N
  (group-end 0 :type fixnum)    ; >0 if this state closes group N
  (group-reset nil)             ; groups whose captures an iteration's start clears (%COMPILE-ITERATION)
  (assert-kind nil)             ; :start :end :line-start :line-end for :assert
  (backref-index 0 :type fixnum) ; for :backref states
  (backref-fold nil)            ; for :backref — T: XPath case folding; a function: that char test
  (backref-unset-empty nil)     ; for :backref — T: a group that captured nothing matches empty (RX-BACKREF)
  (delegate nil)                ; for :delegate — (thompson-program dfa-p . group-numbers), delegate.lisp
  (loop-back nil)               ; for :loop-enter / :count-enter — its loop's back state
  ;; for :look — (behind-p negated-p . bodies), %COMPILE-LOOKAROUND
  (look nil)
  ;; for :count-back — (min max lazy), COMPILE-COUNTED-LOOP
  (count nil))


;;; ===================================================================
;;; NFA fragment — building block for Thompson construction
;;; ===================================================================

(defstruct nfa-fragment
  "Fragment of NFA with start and accept (dangling) state."
  (start nil)   ; nfa-state
  (accept nil)) ; nfa-state (its next1 is nil — will be patched)

;;; ===================================================================
;;; Char-test builders
;;; ===================================================================

(defun %fold-function (case-insensitive)
  "The character fold a case-insensitive compile uses. CASE-INSENSITIVE is
   NIL, T (CHAR-DOWNCASE — all the core knows), or the fold itself: the XPath
   dialect passes CASE-FOLD-CHAR, Unicode's simple folding, which lives with
   the dialect and its cl-unicode dependency (docs/regex-engine-scope.md D′)."
  (if (functionp case-insensitive) case-insensitive #'char-downcase))

(defgeneric char-node-test (node case-insensitive)
  (:documentation
   "The character test for a dialect's own character NODE — an XSD property,
    XML class or shorthand. The core compiles literals, dots, ranges and
    predicates itself; nodes whose meaning is a dialect's get their test from
    the dialect's methods (unicode.lisp), so the compiler depends on none.")
  (:method (node case-insensitive)
    (declare (ignore case-insensitive))
    (error "regex: no loaded dialect compiles the character node ~S" node)))

(defun make-literal-test (char case-insensitive)
  "Create a char-test for a literal character."
  (if case-insensitive
      (let* ((fold (%fold-function case-insensitive))
             (folded (funcall fold char)))
        (lambda (c) (char= (funcall fold c) folded)))
      (lambda (c) (char= c char))))

(defun make-dot-test (single-line-p)
  "Create a char-test for dot."
  (if single-line-p
      (lambda (c) (declare (ignore c)) t)
      (lambda (c) (and (char/= c #\Newline) (char/= c #\Return)))))

(defun make-class-test (char-class case-insensitive)
  "Create a char-test for a character class AST node."
  (let* ((member-tests (mapcar (lambda (m) (make-member-test m case-insensitive))
                               (rx-char-class-members char-class)))
         (negated (rx-char-class-negated-p char-class))
         (subtracted (when (rx-char-class-subtracted char-class)
                       (make-class-test (rx-char-class-subtracted char-class)
                                        case-insensitive))))
    (lambda (c)
      (let ((matches (some (lambda (test) (funcall test c)) member-tests)))
        (when negated (setf matches (not matches)))
        (when (and matches subtracted)
          ;; Subtraction: matched the main class but also matches the subtracted class
          (when (funcall subtracted c)
            (setf matches nil)))
        matches))))

(defun make-member-test (member case-insensitive)
  "Create a test for a single character class member."
  (cond
    ;; Single character
    ((characterp member)
     (make-literal-test member case-insensitive))
    ;; Range (start . end)
    ((and (consp member) (characterp (car member)) (characterp (cdr member)))
     (let ((lo (car member)) (hi (cdr member)))
       (if case-insensitive
           ;; F&O 4.0 §6.2 Flags: the range's characters and their
           ;; case-variants — the characters that fold as one of them does,
           ;; MEMBER-CHARSET's set from the same function
           (let ((variants (%fold-range-variants (%fold-function case-insensitive)
                                                 (char-code lo) (char-code hi))))
             (if variants
                 (let ((set (make-hash-table)))
                   (dolist (v variants) (setf (gethash v set) t))
                   (lambda (c) (or (and (char<= lo c) (char<= c hi)) (gethash (char-code c) set))))
                 (lambda (c) (and (char<= lo c) (char<= c hi)))))
           (lambda (c) (and (char<= lo c) (char<= c hi))))))
    ;; An embedded dialect node — shorthand, property, XML class
    (t (char-node-test member case-insensitive))))

;;; ===================================================================
;;; Thompson NFA construction
;;; ===================================================================

(defvar *delegate-subexpressions* t
  "When true, a pattern compiled for the backtracker (:native) hands its
   runs that need no backtracking to :thompson (delegate.lisp). Bound NIL
   to compare against the undelegated backtracker — the differential and
   the benchmark do.")

(defvar *delegate-multiline* nil
  "The multiline flag of the pattern COMPILE-NFA-REGEX-FROM-AST is compiling,
   for its delegated runs. The flag does not ride on COMPILE-AST, but a run's
   line anchors need it: the AST already says :LINE-START and :LINE-END, and
   CHECK-ASSERT answers those by POSITION alone unless MULTILINE is passed.
   Without it a delegated `[a-c]$` stopped matching before a newline; the
   cross-engine fuzzer found `(a)\\1|[a-c]$` on \"c\\n\" under m
   (2026-10-09).")

(defgeneric compile-ast-extension (ast case-insensitive single-line)
  (:documentation
   "The NFA fragment for an AST node the core's COMPILE-AST does not know —
    RX-DELEGATE, whose compile needs :thompson and so lives after it
    (delegate.lisp).")
  (:method (ast case-insensitive single-line)
    (declare (ignore case-insensitive single-line))
    (error "Unknown AST node: ~S" ast)))

(defun %compile-lookaround (ast case-insensitive single-line)
  "What a :LOOK state holds for the look-around AST: (behind-p negated-p .
   bodies), each body a machine of its own that ends in an :accept, for the
   backtracker to run from a position (EXECUTE-BACKTRACKING).

   A lookahead has one body, its start state. A lookbehind has one for each
   of its alternatives, as (length . start state): an alternative is a fixed
   number of single characters, so it is tried from that many characters
   back and must end where the assertion stands. Tried as one alternation
   from one place, a longer alternative that also matched there would
   answer for a shorter one that ends at the right place."
  (flet ((machine (node)
           (let ((frag (compile-ast node case-insensitive single-line)))
             (setf (nfa-state-next1 (nfa-fragment-accept frag)) (make-nfa-state :kind :accept))
             (nfa-fragment-start frag))))
    (let ((body (rx-lookaround-body ast)))
      (list* (rx-lookaround-behind-p ast)
             (rx-lookaround-negated-p ast)
             (if (rx-lookaround-behind-p ast)
                 (mapcar (lambda (branch)
                           (cons (typecase branch
                                   (rx-empty 0)
                                   (rx-sequence (length (rx-sequence-children branch)))
                                   (t 1))
                                 (machine branch)))
                         (if (rx-alternation-p body) (rx-alternation-branches body) (list body)))
                 (list (machine body)))))))

(defun %distinct-branches (branches)
  "BRANCHES with every single-character literal that an EARLIER branch
   already is taken out. A backtracker reaches a later copy only after the
   earlier one failed with the same position, captures and continuation, so
   the copy fails too: the answers and captures are the same, and the
   copies are the cost. `^(a|a)*\\1b' tried 2^n ways to read n `a's and
   stopped at the step limit after 459 ms on forty `a's then `xb', where
   regexml answers in 4.2 µs (cl-xml-vocabularies plan-0410, plan-0421)."
  (let ((seen '()))
    (remove-if (lambda (b)
                 (and (rx-literal-p b)
                      (if (member (rx-literal-char b) seen)
                          t
                          (progn (push (rx-literal-char b) seen) nil))))
               branches)))

(defun compile-ast (ast case-insensitive single-line)
  "Compile a regex AST to an NFA fragment."
  (cond
    ;; Literal
    ((rx-literal-p ast)
     (let* ((test (make-literal-test (rx-literal-char ast) case-insensitive))
            (accept (make-nfa-state :kind :match :char-test nil))
            (start (make-nfa-state :kind :match :char-test test :next1 accept
                                   :charset (list :literal (rx-literal-char ast) case-insensitive))))
       (make-nfa-fragment :start start :accept accept)))

    ;; Dot
    ((rx-dot-p ast)
     (let* ((test (make-dot-test (or single-line (rx-dot-single-line-p ast))))
            (accept (make-nfa-state :kind :match :char-test nil))
            (start (make-nfa-state :kind :match :char-test test :next1 accept
                                   :charset (list :dot (or single-line (rx-dot-single-line-p ast))))))
       (make-nfa-fragment :start start :accept accept)))

    ;; Anchor
    ((rx-anchor-p ast)
     (let* ((accept (make-nfa-state :kind :match :char-test nil))
            (start (make-nfa-state :kind :assert
                                    :assert-kind (rx-anchor-kind ast)
                                    :next1 accept)))
       (make-nfa-fragment :start start :accept accept)))

    ;; Character class
    ((rx-char-class-p ast)
     (let* ((test (make-class-test ast case-insensitive))
            (accept (make-nfa-state :kind :match :char-test nil))
            (start (make-nfa-state :kind :match :char-test test :next1 accept
                                   :charset (list :class ast case-insensitive))))
       (make-nfa-fragment :start start :accept accept)))

    ;; A front end's own character test
    ((rx-char-predicate-p ast)
     (let* ((accept (make-nfa-state :kind :match :char-test nil))
            (start (make-nfa-state :kind :match
                                   :char-test (rx-char-predicate-test ast)
                                   :next1 accept)))
       (make-nfa-fragment :start start :accept accept)))

    ;; A dialect's character node — XSD property, XML class, shorthand
    ((or (rx-property-p ast) (rx-xml-class-p ast) (rx-shorthand-p ast))
     (let* ((test (char-node-test ast case-insensitive))
            (accept (make-nfa-state :kind :match :char-test nil))
            (start (make-nfa-state :kind :match :char-test test :next1 accept
                                   :charset (list :node ast case-insensitive))))
       (make-nfa-fragment :start start :accept accept)))

    ;; Sequence (concatenation)
    ((rx-sequence-p ast)
     (let ((children (rx-sequence-children ast)))
       (if (null children)
           (let* ((accept (make-nfa-state :kind :match :char-test nil))
                  (start accept))
             (make-nfa-fragment :start start :accept accept))
           ;; Each child compiled FIRST: REDUCE over a one-element list returns
           ;; that element without calling the function, and the first cut
           ;; compiled children inside it — so a one-child sequence came back
           ;; as a raw AST node. Only the q flag's parse builds one (every
           ;; literal a child), and only a routing change sent q patterns to
           ;; these engines: fn:replace('abracadabra', 'a', '$1', 'q') raised
           ;; "not of type NFA-FRAGMENT" in the no-PCRE2 image (C4, 2026-09-15).
           (reduce (lambda (fa fb)
                     ;; Patch a's accept to point to b's start
                     (setf (nfa-state-next1 (nfa-fragment-accept fa))
                           (nfa-fragment-start fb))
                     (make-nfa-fragment :start (nfa-fragment-start fa)
                                        :accept (nfa-fragment-accept fb)))
                   (mapcar (lambda (child) (compile-ast child case-insensitive single-line))
                           children)))))

    ;; Alternation
    ((rx-alternation-p ast)
     (let ((branch-fragments (mapcar (lambda (b) (compile-ast b case-insensitive single-line))
                                     (%distinct-branches (rx-alternation-branches ast)))))
       (reduce #'make-alternation-fragment branch-fragments)))

    ;; Group
    ((rx-group-p ast)
     (let* ((body-frag (compile-ast (rx-group-body ast) case-insensitive single-line))
            (idx (rx-group-index ast))
            ;; Add group-start marker before body, group-end after
            (group-end (make-nfa-state :kind :match :char-test nil :group-end idx))
            (group-start (make-nfa-state :kind :match :char-test nil
                                          :group-start idx
                                          :next1 (nfa-fragment-start body-frag))))
       (setf (nfa-state-next1 (nfa-fragment-accept body-frag)) group-end)
       (make-nfa-fragment :start group-start :accept group-end)))

    ;; Backref
    ((rx-backref-p ast)
     (let* ((accept (make-nfa-state :kind :match :char-test nil))
            (start (make-nfa-state :kind :backref
                                    :backref-index (rx-backref-index ast)
                                    :backref-unset-empty (rx-backref-unset-empty ast)
                                    :backref-fold (or (rx-backref-fold ast)
                                                      (and case-insensitive
                                                           (let ((fold (%fold-function case-insensitive)))
                                                             (lambda (a b)
                                                               (char= (funcall fold a) (funcall fold b))))))
                                    :next1 accept)))
       (make-nfa-fragment :start start :accept accept)))

    ;; Quantifier
    ((rx-quantifier-p ast)
     (compile-quantifier ast case-insensitive single-line))

    ;; Look-around: one state that holds its body, compiled apart
    ((rx-lookaround-p ast)
     (let* ((accept (make-nfa-state :kind :match :char-test nil))
            (start (make-nfa-state :kind :look :next1 accept
                                   :look (%compile-lookaround ast case-insensitive single-line))))
       (make-nfa-fragment :start start :accept accept)))

    ;; Empty
    ((rx-empty-p ast)
     (let* ((accept (make-nfa-state :kind :match :char-test nil))
            (start accept))
       (make-nfa-fragment :start start :accept accept)))

    ;; A node a later file defines — RX-DELEGATE (delegate.lisp) — the
    ;; same seam as CHAR-NODE-TEST: the core compiles what it knows.
    (t (compile-ast-extension ast case-insensitive single-line))))

;;; ===================================================================
;;; Alternation fragment
;;; ===================================================================

(defun make-alternation-fragment (fa fb)
  "Create a split state choosing between two fragments."
  (let* ((accept (make-nfa-state :kind :match :char-test nil))
         (split (make-nfa-state :kind :split
                                 :next1 (nfa-fragment-start fa)
                                 :next2 (nfa-fragment-start fb))))
    (setf (nfa-state-next1 (nfa-fragment-accept fa)) accept)
    (setf (nfa-state-next1 (nfa-fragment-accept fb)) accept)
    (make-nfa-fragment :start split :accept accept)))

;;; ===================================================================
;;; Quantifier compilation
;;; ===================================================================

(defun compile-unbounded-loop (body lazy first-iteration-required)
  "An unbounded loop over the fragment BODY — `*` (and the tail of `{n,}`)
   when FIRST-ITERATION-REQUIRED is NIL, `+` when it is true. The shape:

     :loop-enter -> SPLIT (or BODY, for `+`)
     SPLIT       -> BODY | :loop-exit     (order swapped when LAZY)
     BODY's end  -> :loop-back            next1 SPLIT, next2 the :loop-exit
     :loop-exit  -> ACCEPT                (the fragment's accept)

   The three extra states carry what a loop whose body can match EMPTY
   needs. PCRE2 10.47, pcre2pattern(3): \"whenever an iteration of such a
   group matches no characters, matching moves on to the next item in the
   pattern instead of repeatedly matching an empty string. This does not
   prevent backtracking into any of the iterations if a subsequent item
   fails to match.\" So an empty iteration EXITS, at its own place among the
   body's alternatives. Saxon HE 13.0 agrees; ECMAScript instead fails the
   iteration, which is what a state-set simulation deduplicating by state
   alone gives: `^a(?:b*|c)*` on \"ac\" matched \"ac\", not \"a\", on the
   default fn:replace path (2026-09-14).

   A state's continuation depends on whether its loop's current iteration
   has consumed anything, so %ADD-THREAD-FN carries K — the number of
   innermost loops whose iteration began in the current closure — and
   deduplicates epsilon states by (state, K). :loop-enter adds one,
   :loop-exit takes one away, and :loop-back goes to the exit when K >= 1
   (empty iteration) or to SPLIT at K = 1 when K = 0 (next iteration). The
   empty loops are always the innermost K, so one integer is the whole
   context.

   The backtracking executor, being a search, carries the context per path
   instead: :loop-enter (which names its loop in LOOP-BACK) records where
   the iteration began, and :loop-back compares — see
   %BACKTRACK-LOOP-STATE. Without that it recursed through an empty
   iteration until the stack was gone."
  (let* ((accept (make-nfa-state :kind :match :char-test nil))
         (exit (make-nfa-state :kind :loop-exit :next1 accept))
         (split (make-nfa-state :kind :split))
         (body-start (nfa-fragment-start body))
         (back (make-nfa-state :kind :loop-back :next1 split :next2 exit)))
    (if lazy
        (setf (nfa-state-next1 split) exit
              (nfa-state-next2 split) body-start)
        (setf (nfa-state-next1 split) body-start
              (nfa-state-next2 split) exit))
    (setf (nfa-state-next1 (nfa-fragment-accept body)) back)
    (make-nfa-fragment
     :start (make-nfa-state :kind :loop-enter
                            :next1 (if first-iteration-required body-start split)
                            :loop-back back)
     :accept accept)))

(defvar *counting-compile* nil
  "True while COMPILE-AST builds for the backtracker (:native,
   COMPILE-NFA-REGEX-FROM-AST), which counts a large counted repetition
   (%REPEAT-COUNTS-P, COMPILE-COUNTED-LOOP); NIL for every machine a
   state-set simulation runs, which must unroll — :thompson's compile binds
   it NIL again for a delegated run inside a :native compile.")

(defun compile-counted-loop (body min max lazy)
  "{MIN,MAX} over the fragment BODY, built ONCE and counted, not unrolled
   (plan-0233) — for the backtracker only: a state-set simulation cannot
   count, so only a counting compile (*COUNTING-COMPILE*, :native's) asks
   for this. MAX is a number; {n,} is this at {n,n} and an unbounded loop
   after it. The shape:

     :count-enter -> BODY (next1) | ACCEPT (next2)     the count set to 0
     BODY's end   -> :count-back                       the count raised by 1
     :count-back  -> BODY (next1) | ACCEPT (next2)     COUNT holds (min max lazy)

   At either counter state with C iterations done, the backtracker
   (EXECUTE-BACKTRACKING) takes another iteration while C < MIN, leaves at
   C = MAX, and between them chooses — another iteration first, leaving kept
   as the choice, or the other way when LAZY. That is the choice the NESTED
   unrolling x{n}(x(x(x)?)?)? offers at each optional copy, in the same
   order, so the answers and captures are the unrolled ones; and no
   empty-iteration rule, as unrolled copies have none. The count is the
   backtracker's, kept per loop and put back when a path is abandoned."
  (let* ((accept (make-nfa-state :kind :match :char-test nil))
         (body-start (nfa-fragment-start body))
         (back (make-nfa-state :kind :count-back :next1 body-start :next2 accept
                               :count (list min max lazy))))
    (setf (nfa-state-next1 (nfa-fragment-accept body)) back)
    (make-nfa-fragment
     :start (make-nfa-state :kind :count-enter :next1 body-start :next2 accept
                            :loop-back back)
     :accept accept)))

(defvar *nest-counted-repeats* t
  "When true, {n,m}'s optional copies compile nested, x(x(x)?)?, and
   when NIL chained, x?x?x?. The two give the same answers; nesting gives
   the backtracker m-n+1 paths instead of 2^(m-n), and lets the one-pass
   engine take the pattern. Read at COMPILE time. Kept for the
   differential tests.")

(defun %iteration-resets (body)
  "The groups inside the repeated BODY that a back-reference inside BODY
   names under XPath's rule (RX-BACKREF-UNSET-EMPTY), in order; NIL for
   nearly every pattern."
  (let ((refs '()) (groups '()))
    (%ast-some-node-p body (lambda (n)
                             (cond ((and (rx-backref-p n) (rx-backref-unset-empty n))
                                    (pushnew (rx-backref-index n) refs))
                                   ((rx-group-p n) (push (rx-group-index n) groups)))
                             nil))
    (sort (intersection refs groups) #'<)))

(defun %compile-iteration (body-ast case-insensitive single-line)
  "BODY-AST compiled as ONE ITERATION of a repetition, every copy and loop
   body COMPILE-QUANTIFIER builds. Where a back-reference in BODY-AST names a
   group in it under XPath's rule, the iteration begins by clearing those
   groups' captures (GROUP-RESET, EXECUTE-BACKTRACKING), so a capture from an
   earlier iteration is nothing to the back-reference: F&O 3.1 §5.6.1.4's
   `If no string has been matched by the Nth capturing sub-expression' read
   per iteration, as QT3 perl-tests p303 reads it (`^((.)?a\\2)+$' on
   `babadad', changed to true for W3C bug 29253) and as Saxon and regexml
   answer. Only such patterns change; their groups then report the last
   iteration's capture or none."
  (let ((frag (compile-ast body-ast case-insensitive single-line))
        (resets (%iteration-resets body-ast)))
    (if (null resets)
        frag
        (make-nfa-fragment :start (make-nfa-state :kind :match :group-reset resets
                                                  :next1 (nfa-fragment-start frag))
                           :accept (nfa-fragment-accept frag)))))

(defun compile-quantifier (quant case-insensitive single-line)
  "Compile a quantifier into NFA fragment(s).
   Uses unrolling for {min} required copies and loop for remainder."
  (let* ((body-ast (rx-quantifier-body quant))
         (min (rx-quantifier-min quant))
         (max (rx-quantifier-max quant))
         (lazy (rx-quantifier-lazy-p quant)))
    (cond
      ;; {0,0} — matches empty
      ((and (zerop min) (eql max 0))
       (let ((s (make-nfa-state :kind :match :char-test nil)))
         (make-nfa-fragment :start s :accept s)))

      ;; * (0, unbounded)
      ((and (zerop min) (null max))
       (compile-unbounded-loop (%compile-iteration body-ast case-insensitive single-line)
                               lazy nil))

      ;; + (1, unbounded) = body then *
      ((and (= min 1) (null max))
       (compile-unbounded-loop (%compile-iteration body-ast case-insensitive single-line)
                               lazy t))

      ;; ? (0, 1) = optional
      ((and (zerop min) (eql max 1))
       (let* ((body (%compile-iteration body-ast case-insensitive single-line))
              (accept (make-nfa-state :kind :match :char-test nil))
              (split (make-nfa-state :kind :split)))
         (if lazy
             (setf (nfa-state-next1 split) accept
                   (nfa-state-next2 split) (nfa-fragment-start body))
             (setf (nfa-state-next1 split) (nfa-fragment-start body)
                   (nfa-state-next2 split) accept))
         (setf (nfa-state-next1 (nfa-fragment-accept body)) accept)
         (make-nfa-fragment :start split :accept accept)))

      ;; A counting compile (:native's) counts a large {n,m} or {n,}: the body
      ;; built once between counter states (COMPILE-COUNTED-LOOP); {n,} is the
      ;; count {n,n} and then the unbounded loop. Unrolled, {1112006} asked
      ;; for eleven million states (plan-0233).
      ((and *counting-compile*
            (%repeat-counts-p min max (ast-nfa-size-estimate body-ast most-positive-fixnum t)))
       (let ((counted (compile-counted-loop (%compile-iteration body-ast case-insensitive single-line)
                                            min (or max min) lazy)))
         (if max
             counted
             (let ((tail (compile-unbounded-loop (%compile-iteration body-ast case-insensitive single-line)
                                                 lazy nil)))
               (setf (nfa-state-next1 (nfa-fragment-accept counted)) (nfa-fragment-start tail))
               (make-nfa-fragment :start (nfa-fragment-start counted)
                                  :accept (nfa-fragment-accept tail))))))

      ;; General {n,m}: unroll n required copies, then (m-n) optional copies
      (t
       (let ((frags nil))
         ;; Required copies
         (dotimes (i min)
           (push (%compile-iteration body-ast case-insensitive single-line) frags))
         ;; Optional copies
         (let ((opt-count (if max (- max min) nil)))
           (cond
             ;; {n} — exactly n, no optional part
             ((eql opt-count 0) nil)
             ;; {n,} — n required + * loop
             ((null opt-count)
              (push (compile-unbounded-loop
                     (%compile-iteration body-ast case-insensitive single-line) lazy nil)
                    frags))
             ;; {n,m} — n required + (m-n) optional copies, NESTED:
             ;; x{0,3} is (?:x(?:x(?:x)?)?)?, not x?x?x?.
             ;;
             ;; The chain lets "skip copy 1, take copy 2" compete with
             ;; "take copy 1, skip copy 2". Both read the same text into the
             ;; same groups, so the answer is the same. But the backtracker
             ;; tries both on every failure, 2^(m-n) paths where nesting has
             ;; m-n+1. And the one-pass engine sees two threads take one
             ;; character, so `[a-z]{2,6}` was never one-pass. The chain's
             ;; first SUCCESSFUL path, in either priority order, always
             ;; takes copies before skipping any, and nesting keeps exactly
             ;; those paths in the same order. RE2 simplifies x{n,m} the
             ;; same way.
             ((not *nest-counted-repeats*)
              (dotimes (i opt-count)
                (let* ((opt-body (%compile-iteration body-ast case-insensitive single-line))
                       (accept (make-nfa-state :kind :match :char-test nil))
                       (split (make-nfa-state :kind :split)))
                  (if lazy
                      (setf (nfa-state-next1 split) accept
                            (nfa-state-next2 split) (nfa-fragment-start opt-body))
                      (setf (nfa-state-next1 split) (nfa-fragment-start opt-body)
                            (nfa-state-next2 split) accept))
                  (setf (nfa-state-next1 (nfa-fragment-accept opt-body)) accept)
                  (push (make-nfa-fragment :start split :accept accept) frags))))
             (t
              (let* ((exit (make-nfa-state :kind :match :char-test nil))
                     (onward exit))
                (loop repeat opt-count
                      do (let ((opt-body (%compile-iteration body-ast case-insensitive single-line))
                               (split (make-nfa-state :kind :split)))
                           (if lazy
                               (setf (nfa-state-next1 split) exit
                                     (nfa-state-next2 split) (nfa-fragment-start opt-body))
                               (setf (nfa-state-next1 split) (nfa-fragment-start opt-body)
                                     (nfa-state-next2 split) exit))
                           (setf (nfa-state-next1 (nfa-fragment-accept opt-body)) onward)
                           (setf onward split)))
                (push (make-nfa-fragment :start onward :accept exit) frags)))))
         ;; Concatenate all fragments
         (setf frags (nreverse frags))
         (if (null frags)
             (let ((s (make-nfa-state :kind :match :char-test nil)))
               (make-nfa-fragment :start s :accept s))
             (reduce (lambda (a b)
                       (setf (nfa-state-next1 (nfa-fragment-accept a))
                             (nfa-fragment-start b))
                       (make-nfa-fragment :start (nfa-fragment-start a)
                                           :accept (nfa-fragment-accept b)))
                     frags)))))))

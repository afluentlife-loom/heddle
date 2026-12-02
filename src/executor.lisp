;;;; executor.lisp — NFA execution for XPath regex engine.
;;;;
;;;; Two modes:
;;;; 1. Backtracking (always correct, handles backrefs): recursive DFS
;;;; 2. Future: Pike's VM for non-backref patterns (O(n*m) guaranteed)

(in-package #:heddle)

;;; ===================================================================
;;; Match result
;;; ===================================================================

;; inline, so a scan's results are built in place: out of line, its
;; keyword arguments parsed at every call, it cost 7.8 ns a result against
;; 3.6, and [a-z]+ over prose makes 18,000 (2026-10-10)
(declaim (inline make-match-result))

(defstruct match-result
  "Result of a successful regex match. GROUPS is by syntactic NUMBER —
   index N is group N's (start . end) or NIL — the shape every numbered
   consumer reads. TABLE, when the backend has one, is the pattern's
   CAPTURE-TABLE, so MATCH-CAPTURE can answer by name from the result
   alone."
  (start 0 :type fixnum)
  (end 0 :type fixnum)
  (groups #() :type simple-vector)
  (table nil))

; vector of (start . end) or nil per group

;;; ===================================================================
;;; The step limit
;;; ===================================================================
;;;
;;; A back-reference keeps a pattern on this backtracker, and a
;;; backtracker can take exponential time: `^(a*)*\1b` against a run of
;;; `a`s with no `b` tries every way of splitting the run. Delegation keeps
;;; the runs it can on the linear engine, but not a group a back-reference
;;; names. An XSLT or XQuery engine may evaluate a pattern it did not write,
;;; and before this a bad one HUNG it. Now it raises a defined error after
;;; *BACKTRACK-STEP-LIMIT* steps, PCRE2's match limit by another name, with
;;; its default.
;;;
;;; A STEP is one BACKTRACK: a choice resumed after the path through its
;;; first branch failed. An exponential search is exponentially many of
;;; them; a linear success path takes few. It was one state visited (one
;;; TRY-MATCH call) until plan-0233, and then a successful match of a
;;; counted repetition over a long input ran out of budget for its length
;;; alone: unicode-90's `^\P{Ll}(%%%)(:?\P{Ll}\1){1109967}\P{Ll}$' visits
;;; about eleven million states over 4.4 million characters, with one
;;; backtrack a copy (the `:?' finding no colon).
;;;
;;; The budget covers one SEARCH for one
;;; match, every start position NFA-SCAN tries included, as PCRE2's covers
;;; one pcre2_match call. NFA-SCAN-ALL renews it after each match, so a long
;;; input with many matches is not penalised for its length.

(defvar *backtrack-step-limit* 10000000
  "The most steps :native's backtracker may take to find one match, or NIL
   for no limit. Exceeding it signals REGEX-BACKTRACK-LIMIT-EXCEEDED. The
   default is PCRE2's match limit.")

(defvar *backtrack-steps-left* nil
  "The steps left in the current search, bound by the scan functions; NIL
   outside one, when each EXECUTE-BACKTRACKING call gets a full budget.")

(defvar *backtrack-pattern* nil
  "The pattern being matched, for the condition's report; bound by the
   protocol methods.")

(define-condition regex-backtrack-limit-exceeded (error)
  ((limit :initarg :limit :reader regex-backtrack-limit)
   (pattern :initarg :pattern :initform nil :reader regex-backtrack-limit-pattern))
  (:report (lambda (c stream)
             (format stream "regular expression~@[ ~s~] exceeded the backtracking ~
                             step limit of ~:d (heddle:*backtrack-step-limit*) — it ~
                             backtracks exponentially on this input"
                     (regex-backtrack-limit-pattern c) (regex-backtrack-limit c)))))

;;; ===================================================================
;;; Backtracking executor
;;; ===================================================================
(defun %backref-text-matches-p (input pos gstart gend fold)
  "Does INPUT at POS repeat the captured text INPUT[GSTART, GEND)? Under the
   i flag (FOLD) case-insensitively, as every other atom is: QT3
   K2-MatchesFunc-17, matches('aA', '(a)\\1', 'i'), is true. This compared
   exactly, unseen while :pcre2 answered every backreference (C4's no-PCRE2
   image, 2026-09-15)."
  (if fold
      (let ((same (if (functionp fold) fold #'char-equal)))
        (loop for k from 0 below (- gend gstart)
              always (funcall same (char input (+ pos k))
                              (char input (+ gstart k)))))
      (string= input input
               :start1 pos :end1 (+ pos (- gend gstart))
               :start2 gstart :end2 gend)))

(defun execute-backtracking (start-state input start-pos end-pos
                              table multiline)
  "Execute NFA via backtracking from START-POS.
   Returns MATCH-RESULT or NIL.
   TABLE is the pattern's CAPTURE-TABLE: group markers carry syntactic
   numbers, captures live in its slots, and the result's numbered group
   vector is read back through it.
   MULTILINE affects anchor semantics.

   A LOOP OVER AN EXPLICIT STACK, not a recursion per state (plan-0233).
   The recursive TRY-MATCH kept every split and every group marker of the
   path on the control stack until the match ended, so a successful match
   needed a depth linear in its length: `(a){10547}' exhausted the 2 MB
   control stack in %BACKTRACK-GROUP-MARKER. Now the path's choices and the
   writes to undo live in a vector on the heap, three words an entry:

     :CHOICE   state pos     a split's other branch, resumed on failure
     :OPEN     group old     a group's pending start, put back
     :SLOT     slot old      a capture, put back (a group's close, a delegate)
     :START    loop old      a loop iteration's start, put back (:ABSENT: none)
     :COUNT    loop old      a counted loop's iterations done, put back
     :SNAPSHOT slots opens   a positive lookahead's captures, put back

   Failure pops entries, undoing each, to the newest :CHOICE and resumes it.

   THE STORES. A group's OPEN records a pending start in OPENS, by group
   NUMBER; its CLOSE commits (pending start . POS) into SLOTS, by the SLOT
   the capture table gives the number. Committing the whole extent at the
   close is what makes a shared slot right: in `(a(b))' with both groups
   named n, the inner group commits (1 . 2) and the outer then (0 . 2)
   (docs/regex-engine-scope.md N3, guard 43).

   THE EMPTY-ITERATION RULE, at :loop-enter and :loop-back
   (COMPILE-UNBOUNDED-LOOP). STARTS maps a loop, keyed by its :loop-back
   state, to the position its current iteration began. :loop-enter records
   POS; :loop-back at the recorded position means the iteration consumed
   nothing, and PCRE2 10.47 \"moves on to the next item in the pattern\": the
   loop's exit. Otherwise it records POS and begins the next iteration.
   Without the rule the executor followed the back-edge forever on
   `(?:a?)*' against \"b\" (2026-09-14).

   LOOK-AROUND (F&O 4.0 §6.1.8.3 to 6) runs its body as a nested RUN with a
   stack of its own. A lookahead's first way of matching is the only one
   asked: \"any substrings that are captured are based on the first
   evaluation of the assertion that matches\", so the body's entries go with
   its stack and only a :SNAPSHOT puts its captures back if what follows
   fails; a negative lookahead's groups \"cannot capture any result\", so
   they are put back at once. A lookbehind's alternatives are each a fixed
   number of characters (%COMPILE-LOOKAROUND): one holds where it matches
   from that many back and ends here. Look-arounds nest only as deep as the
   pattern writes them."
  (let* ((num-groups (capture-table-group-count table))
         (group-slot (capture-table-group-slot table))
         (opens (make-array (1+ num-groups) :initial-element nil))
         (slots (make-array (1+ (capture-table-slot-count table)) :initial-element nil))
         (input-len end-pos)
         ;; Loop iteration starts, made on first use so a loop-free pattern
         ;; allocates nothing for them.
         (starts nil)
         ;; Each counted loop's iterations done, keyed by its :count-back
         ;; state, made on first use too
         (counts nil)
         ;; The step budget, LEXICAL in the hot path and written back for
         ;; the next start position of the same search
         (outer *backtrack-steps-left*)
         (left (or *backtrack-steps-left* *backtrack-step-limit*)))
    (labels
        ((look (state pos)
           "Does the look-around STATE hold at POS? Nothing is consumed.
            Second value, for a positive lookahead that holds: the captures
            before it, (slots . opens), for the caller's :SNAPSHOT."
           (destructuring-bind (behind negated . bodies) (nfa-state-look state)
             (if behind
                 (let ((held (some (lambda (body)
                                     (let ((from (- pos (the fixnum (car body)))))
                                       (and (>= from 0)
                                            (eql (run (cdr body) from) pos))))
                                   bodies)))
                   (if negated (not held) held))
                 (let ((slots-before (copy-seq slots))
                       (opens-before (copy-seq opens)))
                   ;; the body's first match only: its entries go with the
                   ;; nested RUN's stack
                   (cond ((run (first bodies) pos)
                          (if negated
                              (progn (replace slots slots-before)
                                     (replace opens opens-before)
                                     nil)
                              (values t (cons slots-before opens-before))))
                         (t negated))))))
         (run (state pos)
           "The end of the first path from STATE at POS to an :accept, or NIL;
            on failure every write of the path is undone. Each RUN has a stack
            of its own, in variables no closure captures, so they are not
            boxed: one stack shared by several closures that assigned it made
            a push cost 79% more than the recursion's call on
            `([ab]){2,40}\\1c' (plan-0233 S3)."
           (let ((stack (make-array 48))
                 (sp 0))
             (declare (type simple-vector stack) (type fixnum sp))
             (macrolet ((save (tag a b)
                          `(progn
                             (when (> (+ sp 3) (length stack))
                               (setf stack (replace (make-array (* 2 (length stack))) stack)))
                             (setf (svref stack sp) ,tag
                                   (svref stack (+ sp 1)) ,a
                                   (svref stack (+ sp 2)) ,b)
                             (incf sp 3))))
               (loop
                 (let ((next
                         (when state
                           (ecase (nfa-state-kind state)
                             ;; Accept state — match succeeded
                             (:accept (return-from run pos))
                             ;; A group marker, a character, or an epsilon.
                             ;; :loop-exit is a plain epsilon here.
                             ((:match :loop-exit)
                              (let ((gs (nfa-state-group-start state))
                                    (ge (nfa-state-group-end state))
                                    (test (nfa-state-char-test state)))
                                (cond
                                  ;; an iteration's start: the captures a
                                  ;; back-reference in it must not see from
                                  ;; an earlier one (%COMPILE-ITERATION)
                                  ((nfa-state-group-reset state)
                                   (dolist (g (nfa-state-group-reset state))
                                     (let ((slot (aref group-slot g)))
                                       (save :slot slot (aref slots slot))
                                       (setf (aref slots slot) nil)))
                                   (nfa-state-next1 state))
                                  ((plusp gs)
                                   (save :open gs (aref opens gs))
                                   (setf (aref opens gs) pos)
                                   (nfa-state-next1 state))
                                  ((plusp ge)
                                   (let ((slot (aref group-slot ge)))
                                     (save :slot slot (aref slots slot))
                                     (setf (aref slots slot) (cons (aref opens ge) pos)))
                                   (nfa-state-next1 state))
                                  (test
                                   (when (and (< pos input-len)
                                              (funcall test (char input pos)))
                                     (incf pos)
                                     (nfa-state-next1 state)))
                                  (t (nfa-state-next1 state)))))
                             ;; Split state — the first branch now, the other kept
                             (:split
                              (save :choice (nfa-state-next2 state) pos)
                              (nfa-state-next1 state))
                             ;; Loop entry and back-edge — the empty-iteration rule
                             ((:loop-enter :loop-back)
                              (let* ((tbl (or starts (setf starts (make-hash-table :test 'eq))))
                                     (enter-p (eq (nfa-state-kind state) :loop-enter))
                                     (key (if enter-p (nfa-state-loop-back state) state)))
                                (multiple-value-bind (old presentp) (gethash key tbl)
                                  (if (and (not enter-p) (eql old pos))
                                      (nfa-state-next2 state)
                                      (progn (save :start key (if presentp old :absent))
                                             (setf (gethash key tbl) pos)
                                             (nfa-state-next1 state))))))
                             ;; A counted loop (COMPILE-COUNTED-LOOP): the count
                             ;; of iterations done set to 0 at the entry, raised
                             ;; at the back state; then another iteration while
                             ;; below MIN, none at MAX, and between them both,
                             ;; another first unless LAZY
                             ((:count-enter :count-back)
                              (let* ((tbl (or counts (setf counts (make-hash-table :test 'eq))))
                                     (enter-p (eq (nfa-state-kind state) :count-enter))
                                     (back (if enter-p (nfa-state-loop-back state) state)))
                                (multiple-value-bind (old presentp) (gethash back tbl)
                                  (let ((c (if enter-p 0 (1+ (the fixnum old)))))
                                    (save :count back (if presentp old :absent))
                                    (setf (gethash back tbl) c)
                                    (destructuring-bind (min max lazy) (nfa-state-count back)
                                      (let ((body (nfa-state-next1 back))
                                            (exit (nfa-state-next2 back)))
                                        (cond ((< c min) body)
                                              ((>= c max) exit)
                                              (lazy (save :choice body pos) exit)
                                              (t (save :choice exit pos) body))))))))
                             ;; Assert state — check position without consuming
                             (:assert
                              (when (check-assert (nfa-state-assert-kind state)
                                                  input pos input-len multiline)
                                (nfa-state-next1 state)))
                             ;; Look-around — its body tried at POS, nothing consumed
                             (:look
                              (multiple-value-bind (held snapshot) (look state pos)
                                (when held
                                  (when snapshot
                                    (save :snapshot (car snapshot) (cdr snapshot)))
                                  (nfa-state-next1 state))))
                             ;; Delegate state — a run the linear engine matches
                             ;; (delegate.lisp), its group writes undone on failure
                             (:delegate
                              (multiple-value-bind (end written)
                                  (%backtrack-delegate state pos input input-len slots group-slot)
                                (when end
                                  (loop for (slot . old) in written
                                        do (save :slot slot old))
                                  (setf pos end)
                                  (nfa-state-next1 state))))
                             ;; Backref state — match captured group content, read
                             ;; from the SLOT group IDX captures into. A group
                             ;; that captured nothing: under XPath's rule the
                             ;; zero-length string (F&O 3.1 §5.6.1.4), else a
                             ;; failure, Perl's (RX-BACKREF)
                             (:backref
                              (let* ((idx (nfa-state-backref-index state))
                                     (pair (when (<= idx num-groups) (aref slots (aref group-slot idx)))))
                                (if (not (and pair (car pair) (cdr pair)))
                                    (when (nfa-state-backref-unset-empty state)
                                      (nfa-state-next1 state))
                                    (let* ((gstart (car pair))
                                           (gend (cdr pair))
                                           (glen (- gend gstart)))
                                      (when (and (<= (+ pos glen) input-len)
                                                 (%backref-text-matches-p input pos gstart gend
                                                                          (nfa-state-backref-fold state)))
                                        (incf pos glen)
                                        (nfa-state-next1 state))))))))))
                   (if next
                       (setf state next)
                       ;; Backtrack: undo to the newest choice and resume it
                       (loop
                         (when (<= sp 0) (return-from run nil))
                         (decf sp 3)
                         (let ((a (svref stack (+ sp 1)))
                               (b (svref stack (+ sp 2))))
                           (ecase (svref stack sp)
                             ;; a STEP: one backtrack, a choice resumed
                             (:choice
                              (when (and left (minusp (decf (the fixnum left))))
                                (error 'regex-backtrack-limit-exceeded
                                       :limit *backtrack-step-limit* :pattern *backtrack-pattern*))
                              (setf state a pos b)
                              (return))
                             (:open (setf (aref opens a) b))
                             (:slot (setf (aref slots a) b))
                             (:start (if (eq b :absent)
                                         (remhash a starts)
                                         (setf (gethash a starts) b)))
                             (:count (if (eq b :absent)
                                         (remhash a counts)
                                         (setf (gethash a counts) b)))
                             (:snapshot (replace slots a)
                                        (replace opens b))))))))))))
      ;; Try matching at START-POS
      (let ((end (unwind-protect (run start-state start-pos)
                   (when outer (setf *backtrack-steps-left* left)))))
        (when end
          (let ((groups (make-array (1+ num-groups) :initial-element nil)))
            (loop for number from 1 to num-groups
                  do (setf (svref groups number) (aref slots (aref group-slot number))))
            (make-match-result
              :start start-pos
              :end end
              :groups groups
              :table table)))))))

;;; ===================================================================
;;; Anchor checks
;;; ===================================================================

(defun %ppcre-word-char-p (char)
  "cl-ppcre's WORD-CHAR-P (util.lisp): alphanumeric or underscore."
  (or (alphanumericp char) (char= char #\_)))

(defvar *xpath-word-test* nil
  "The XPath dialect's \\w as a function of a character, set when the
   dialect is loaded (unicode.lisp: XPATH-WORD-P, anything outside the
   Unicode groups P, Z and C). The core has no Unicode categories of its
   own; it has this, for the dialect's `\\b` and `\\B`.")

(defun %xpath-word-char-p (char)
  "XPath's \\w (*XPATH-WORD-TEST*): a symbol, a mark and any digit are word
   characters, and `_`, which is punctuation, is not. With no dialect
   loaded, cl-ppcre's: nothing then asks, the assert that reads it being
   the dialect's own."
  (let ((test *xpath-word-test*))
    (if test
        (funcall (the function test) char)
        (%ppcre-word-char-p char))))

(defun check-assert (kind input pos len multiline)
  "Check an anchor assertion at POS in INPUT.

   The kinds after :LINE-END are cl-ppcre's anchors, for the s-expression
   front end, each written from cl-ppcre 2.1.2's closures.lisp: multiline `^`
   also after a TRAILING newline, `$` before a final newline, `\\b`. Every
   kind but :START and :END reads a character next to POS — a CONTEXT
   assert — so a program using one never takes the DFA, the stepper or the
   lexer door (TP-CONTEXT-ASSERTS)."
  (ecase kind
    ;; ^ in non-multiline = start of string
    (:start (zerop pos))
    ;; $ in non-multiline = end of string
    (:end (= pos len))
    ;; ^ in multiline = start of string or after an INTERNAL newline. Not
    ;; after a newline that ends the input: that begins no line. QT3
    ;; fn-matches-26, matches("abcd\ndefg\n", "^$", "m"), is false, and PCRE2
    ;; agrees ("does not match after a newline at the end of the subject").
    ;; Unseen while :pcre2 answered every multiline pattern (C4, 2026-09-15).
    ;; A NEWLINE is #x0A only (F&O 3.1 §5.6.2.1, the m flag): a lone return
    ;; begins and ends no line, and \r\n is a break by its \n. Until
    ;; 2026-10-10 a return counted too: matches("a\rb", "^b", "m") was true.
    (:line-start
     (or (zerop pos)
         (and multiline
              (< pos len)
              (char= (char input (1- pos)) #\Newline))))
    ;; $ in multiline = end of string or before newline (#x0A, as above)
    (:line-end
     (or (= pos len)
         (and multiline
              (char= (char input pos) #\Newline))))
    ;; The MIRRORS of :LINE-START and :LINE-END, for a reversed pattern read
    ;; right to left (search-dfa.lisp, REVERSE-AST): what the original holds
    ;; at the mirrored position. Not :LINE-END and :LINE-START swapped, for
    ;; XPath's `^` fails after a newline that ENDS the input, and its mirror
    ;; must fail before a newline that STARTS it.
    (:rev-line-start
     (or (= pos len)
         (and multiline (plusp pos)
              (char= (char input pos) #\Newline))))
    (:rev-line-end
     (or (zerop pos)
         (and multiline
              (char= (char input (1- pos)) #\Newline))))
    ;; \b and \B, XPath 4.0's (F&O 4.0 §6.1.8.2): "\b matches at any
    ;; position where … the current position is the start of the string,
    ;; the string is not empty, and the first character in the string
    ;; matches \w", the same at the end, or a \w on one side and a \W on
    ;; the other; "\B matches at any position where \b does not match". A
    ;; side with no character is no word character, which says all four.
    ;; By XPath's \w, not cl-ppcre's: `\b@` never holds before a word and
    ;; `\b_` never after a space.
    ((:xpath-word-boundary :xpath-non-word-boundary)
     (let ((before (and (plusp pos) (%xpath-word-char-p (char input (1- pos)))))
           (after (and (< pos len) (%xpath-word-char-p (char input pos)))))
       (if (eq kind :xpath-word-boundary)
           (not (eq before after))
           (eq before after))))
    ((:ppcre-line-start :ppcre-line-end :end-or-final-newline
      :word-boundary :non-word-boundary)
     (%check-ppcre-assert kind input pos len))))

(defun %check-ppcre-assert (kind input pos len)
  "cl-ppcre's anchors (closures.lisp), for the s-expression front end."
  (ecase kind
    ;; multiline ^: the start, or just after any #\Newline — a trailing one too
    (:ppcre-line-start
     (or (zerop pos) (char= (char input (1- pos)) #\Newline)))
    ;; multiline $: the end, or at a #\Newline
    (:ppcre-line-end
     (or (= pos len) (char= (char input pos) #\Newline)))
    ;; $ and \Z: the end, or at a #\Newline that ends the input
    (:end-or-final-newline
     (or (= pos len)
         (and (= pos (1- len)) (char= (char input pos) #\Newline))))
    ((:word-boundary :non-word-boundary)
     (let ((before (and (plusp pos) (%ppcre-word-char-p (char input (1- pos)))))
           (after (and (< pos len) (%ppcre-word-char-p (char input pos)))))
       (if (eq kind :word-boundary)
           (not (eq before after))
           (eq before after))))))

;;; ===================================================================
;;; Public execution functions
;;; ===================================================================

(defun nfa-match-at (start-state input start-pos end-pos table multiline)
  "Try to match the NFA starting at START-POS.
   Returns MATCH-RESULT or NIL."
  (execute-backtracking start-state input start-pos end-pos
                        table multiline))

(defun %next-candidate (prefilter simple pos len &optional hint)
  "POS itself without a PREFILTER; otherwise the first position at or
   after POS where a match can begin, or NIL. SIMPLE is the input as a
   simple string, which the prefilter reads."
  (cond ((> pos len) nil)
        ((and prefilter (prefilter-idle-p prefilter pos hint)) pos)
        (prefilter (prefilter-next prefilter simple pos len hint))
        (t pos)))

(defun nfa-scan (start-state input table multiline &key (start 0) anchored prefilter)
  "Find the first match of the NFA anywhere in INPUT starting from START.
   Returns MATCH-RESULT or NIL.

   ANCHORED says the pattern can only match at START, so the retry loop
   is skipped. Without it an anchored pattern costs one attempt PER
   POSITION, every one of them failing immediately at the anchor —
   correct, and O(N) for an answer that was decided at the first
   character. Measured 2026-08-20 on `^(?:[0-9]+)$` against a
   non-matching input:

       N=10   167 ns      N=160  2,117 ns
       N=40   554 ns      N=640  8,266 ns

   — 49x for 64x the length, against a flat ~24 ns from the :ppcre
   backend, which honours the anchor. This closes that gap.

   PREFILTER (prefilter.lisp) skips the positions where no match can
   begin."
  (let ((len (length input))
        (simple (and prefilter (coerce input 'simple-string)))
        (*backtrack-steps-left* *backtrack-step-limit*)
        (hint (list nil)))
    (declare (dynamic-extent hint))
    (if anchored
        ;; an anchored pattern's PREFILTER is its required literal
        ;; (ANCHORED-LITERAL-PRECONDITION): its one start must pass it
        (and (or (null prefilter)
                 (eql (prefilter-next prefilter simple start len hint) start))
             (nfa-match-at start-state input start len table multiline))
        (do ((pos (%next-candidate prefilter simple start len hint)
                  (%next-candidate prefilter simple (1+ pos) len hint)))
            ((null pos) nil)
          (let ((result (nfa-match-at start-state input pos len table multiline)))
            (when result (return result)))))))

(defun nfa-scan-all (start-state input table multiline &key prefilter)
  "Find all non-overlapping matches of the NFA in INPUT.
   Returns a list of MATCH-RESULT objects."
  (let ((len (length input))
        (results nil)
        (pos 0)
        (simple (and prefilter (coerce input 'simple-string)))
        (*backtrack-steps-left* *backtrack-step-limit*)
        (hint (list nil)))
    (declare (dynamic-extent hint))
    (loop while (setf pos (%next-candidate prefilter simple pos len hint))
          do (let ((result (nfa-match-at start-state input pos len
                                         table multiline)))
               (if result
                   (progn
                     (push result results)
                     ;; a new search: a full budget
                     (setf *backtrack-steps-left* *backtrack-step-limit*)
                     ;; Advance past the match (at least 1 char for empty matches)
                     (setf pos (max (1+ pos) (match-result-end result))))
                   (incf pos))))
    (nreverse results)))

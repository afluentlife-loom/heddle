;;;; sexp.lisp — the s-expression front end: cl-ppcre parse trees, a subset.
;;;;
;;;; docs/regex-engine-scope.md N6(b), Q5 (David 2026-09-14: "compatible on
;;;; an enumerated subset, differential-judged"), stage C5.
;;;;
;;;; A pattern as DATA, spelled the way cl-ppcre spells its parse trees, so a
;;;; cl-ppcre user reads it at sight and a tree that runs on cl-ppcre runs here
;;;; with the same answers — on the forms this file maps. Every other form is
;;;; REFUSED with a condition naming it, never approximated.
;;;;
;;;; THE SEMANTICS ARE cl-ppcre's, NOT THE XPATH DIALECT'S. Read from cl-ppcre
;;;; 2.1.2's convert.lisp, closures.lisp and util.lisp rather than from its
;;;; documentation, and they differ from XPath in ways that change answers:
;;;; `.` refuses only #\Newline (XPath's also refuses #\Return); \d is ASCII
;;;; 0-9 (XPath's is \p{Nd}); \w is ALPHANUMERICP or `_`; \s is exactly five
;;;; characters; multiline `^` matches after a trailing newline (XPath's does
;;;; not); `$` matches before a final newline; case-insensitive literals
;;;; compare with CHAR-EQUAL. So the front end builds each character test
;;;; itself (RX-CHAR-PREDICATE) and each anchor as the cl-ppcre kind
;;;; (CHECK-ASSERT), and compiles with the engine's own flags off.
;;;;
;;;; MODES follow cl-ppcre's flag discipline exactly: the six mode keywords
;;;; and (:FLAGS …) change the flags for the items AFTER them; :GROUP and
;;;; :REGISTER keep a change local to their body (cl-ppcre copies the flag
;;;; list there); :SEQUENCE and :ALTERNATION do not, so a mode set in one
;;;; branch reaches the next.
;;;;
;;;; THE ONE DELIBERATE DIFFERENCE (Q5): a group's name is a SYMBOL, compared
;;;; EQ (N1), where cl-ppcre takes a string. A string name is refused until
;;;; the string-name policy (Q7) is decided. Several registers sharing a name
;;;; are ONE capture (N3, .NET's rule); cl-ppcre keeps them distinct.

(in-package #:heddle)

(define-condition sexp-regex-refused (error)
  ((form :initarg :form :reader sexp-regex-refused-form)
   (reason :initarg :reason :reader sexp-regex-refused-reason))
  (:report (lambda (c stream)
             (format stream "s-expression regex: ~S is refused — ~A"
                     (sexp-regex-refused-form c) (sexp-regex-refused-reason c)))))

(defun %sexp-refuse (form reason &rest args)
  (error 'sexp-regex-refused :form form :reason (apply #'format nil reason args)))

(defparameter +sexp-refused-forms+
  '((:positive-lookahead . "lookaround is not in this engine (docs/regex-engine-scope.md §10)")
    (:negative-lookahead . "lookaround is not in this engine (docs/regex-engine-scope.md §10)")
    (:positive-lookbehind . "lookaround is not in this engine (docs/regex-engine-scope.md §10)")
    (:negative-lookbehind . "lookaround is not in this engine (docs/regex-engine-scope.md §10)")
    (:branch . "conditionals are not in this engine")
    (:standalone . "atomic groups are not in this engine")
    (:filter . "a filter runs arbitrary code at match time, which no state-set engine can")
    (:regex . "a string inside a tree needs cl-ppcre's string parser; parse it there first")
    (:property . "property names are resolved by cl-ppcre's *PROPERTY-RESOLVER*, whose names are not this engine's")
    (:inverted-property . "property names are resolved by cl-ppcre's *PROPERTY-RESOLVER*, whose names are not this engine's"))
  "Compound forms of cl-ppcre's parse-tree syntax this front end refuses,
   with the reason each refusal names.")

;;; The current modes — cl-ppcre's FLAGS list: (case-insensitive multi-line
;;; single-line). Copied where cl-ppcre copies it.
(defvar *sexp-flags*)
(defvar *sexp-group-count*)
(defvar *sexp-names*)          ; ((name . group-number) ...), most recent first

(defun %sexp-ppcre-digit-p (c) (char<= #\0 c #\9))
(defun %sexp-ppcre-whitespace-p (c) (find c '(#\Space #\Tab #\Linefeed #\Return #\Page)))

(defparameter +sexp-class-keywords+
  (list (list :digit-class #'%sexp-ppcre-digit-p nil)
        (list :non-digit-class #'%sexp-ppcre-digit-p t)
        (list :word-char-class #'%ppcre-word-char-p nil)
        (list :non-word-char-class #'%ppcre-word-char-p t)
        (list :whitespace-char-class #'%sexp-ppcre-whitespace-p nil)
        (list :non-whitespace-char-class #'%sexp-ppcre-whitespace-p t))
  "cl-ppcre's class keywords: (keyword test negated-p), tests from util.lisp.")

(defun %sexp-predicate (test description)
  (make-rx-char-predicate :test test :description description))

(defun %sexp-char (char)
  "A literal CHAR under the current case flag — cl-ppcre's STR compares
   case-insensitively with CHAR-EQUAL."
  (if (first *sexp-flags*)
      (%sexp-predicate (lambda (c) (char-equal c char)) char)
      (make-rx-literal :char char)))

(defun %sexp-class-test (keyword)
  (let ((entry (assoc keyword +sexp-class-keywords+)))
    (unless entry
      (%sexp-refuse keyword "not a cl-ppcre character-class keyword"))
    (destructuring-bind (test negated) (rest entry)
      (if negated (complement test) test))))

(defun %sexp-item-test (item)
  "One item of (:CHAR-CLASS …): a character, (:RANGE from to), a class
   keyword. (:PROPERTY …) is refused like the top-level form."
  (cond ((characterp item) (lambda (c) (char= c item)))
        ((keywordp item) (%sexp-class-test item))
        ((and (consp item) (eq (first item) :range))
         (destructuring-bind (from to) (rest item)
           (unless (and (characterp from) (characterp to) (char<= from to))
             (%sexp-refuse item "a range needs two characters, the first not after the second"))
           (lambda (c) (char<= from c to))))
        ((and (consp item) (assoc (first item) +sexp-refused-forms+))
         (%sexp-refuse item (cdr (assoc (first item) +sexp-refused-forms+))))
        (t (%sexp-refuse item "not a character-class item"))))

(defun %sexp-char-class (form inverted)
  "CONVERT-CHAR-CLASS-TO-TEST-FUNCTION's logic: any item matches; under the
   case flag each item is tried on CHAR-DOWNCASE and, when BOTH-CASE-P, on
   CHAR-UPCASE; inverted means none does."
  (let ((tests (mapcar #'%sexp-item-test (rest form)))
        (fold (first *sexp-flags*)))
    (unless tests (%sexp-refuse form "an empty character class"))
    (flet ((any (c)
             (if fold
                 (let ((down (if (both-case-p c) (char-downcase c) c))
                       (up (and (both-case-p c) (char-upcase c))))
                   (some (lambda (test) (or (funcall test down) (and up (funcall test up))))
                         tests))
                 (some (lambda (test) (funcall test c)) tests))))
      (%sexp-predicate (if inverted (lambda (c) (not (any c))) #'any) form))))

(defun %sexp-mode (keyword)
  "Apply a mode keyword to *SEXP-FLAGS*; NIL when KEYWORD is not one."
  (let ((place (case keyword
                 ((:case-insensitive-p :case-sensitive-p) 0)
                 ((:multi-line-mode-p :not-multi-line-mode-p) 1)
                 ((:single-line-mode-p :not-single-line-mode-p) 2))))
    (when place
      (setf (nth place *sexp-flags*)
            (and (member keyword '(:case-insensitive-p :multi-line-mode-p :single-line-mode-p)) t))
      t)))

(defun %sexp-atom (form)
  (cond
    ((characterp form) (%sexp-char form))
    ((stringp form)
     (if (zerop (length form))
         (make-rx-empty)
         (make-rx-sequence :children (map 'list #'%sexp-char form))))
    ((%sexp-mode form) (make-rx-empty))
    (t
     (case form
       (:void (make-rx-empty))
       (:everything
        (if (third *sexp-flags*)
            (%sexp-predicate (lambda (c) (declare (ignore c)) t) form)
            (%sexp-predicate (lambda (c) (char/= c #\Newline)) form)))
       ((:digit-class :non-digit-class :word-char-class :non-word-char-class
         :whitespace-char-class :non-whitespace-char-class)
        (%sexp-predicate (%sexp-class-test form) form))
       (:start-anchor (make-rx-anchor :kind (if (second *sexp-flags*) :ppcre-line-start :start)))
       (:end-anchor (make-rx-anchor :kind (if (second *sexp-flags*) :ppcre-line-end :end-or-final-newline)))
       (:modeless-start-anchor (make-rx-anchor :kind :start))
       (:modeless-end-anchor (make-rx-anchor :kind :end-or-final-newline))
       (:modeless-end-anchor-no-newline (make-rx-anchor :kind :end))
       ((:word-boundary :non-word-boundary) (make-rx-anchor :kind form))
       (t (%sexp-refuse form "not a form of the mapped subset (a parse-tree ~
                              synonym is not expanded)"))))))

(defun %sexp-register (name body)
  (let ((number (incf *sexp-group-count*)))
    (when name (push (cons name number) *sexp-names*))
    (make-rx-group :index number :name name
                   :body (let ((*sexp-flags* (copy-list *sexp-flags*)))
                           (%sexp-convert body)))))

(defun %sexp-repetition (form lazy)
  (destructuring-bind (min max body) (rest form)
    (unless (and (typep min '(integer 0 #.most-positive-fixnum))
                 (or (null max) (and (typep max 'fixnum) (>= max min))))
      (%sexp-refuse form "a repetition needs a non-negative MIN and a MAX that is NIL or at least MIN"))
    (make-rx-quantifier :body (%sexp-convert body) :min min :max max :lazy-p lazy)))

(defun %sexp-back-reference (form)
  (let ((ref (second form)))
    (make-rx-backref
     :index (cond ((and (typep ref 'fixnum) (plusp ref)) ref)
                  ((and ref (symbolp ref) (not (keywordp ref)))
                   ;; the names seen SO FAR, as cl-ppcre resolves them; a
                   ;; shared name is one capture here, so any of its groups
                   ;; reads it
                   (or (cdr (assoc ref *sexp-names* :test #'eq))
                       (%sexp-refuse form "no register named ~S precedes it" ref)))
                  ((stringp ref)
                   (%sexp-refuse form "a group name is a symbol here (string names: question Q7)"))
                  (t (%sexp-refuse form "a back-reference names a positive group number or a symbol")))
     :fold (and (first *sexp-flags*) #'char-equal))))

(defun %sexp-compound (form)
  (let ((head (first form)))
    (case head
      (:sequence (make-rx-sequence :children (mapcar #'%sexp-convert (rest form))))
      (:group (let ((*sexp-flags* (copy-list *sexp-flags*)))
                (make-rx-sequence :children (mapcar #'%sexp-convert (rest form)))))
      (:alternation (make-rx-alternation :branches (mapcar #'%sexp-convert (rest form))))
      (:register (%sexp-register nil (second form)))
      (:named-register
       (let ((name (second form)))
         (unless (and name (symbolp name) (not (keywordp name)))
           (%sexp-refuse form "a group name is a non-keyword symbol here, compared EQ ~
                               (string names: question Q7)"))
         (%sexp-register name (third form))))
      (:greedy-repetition (%sexp-repetition form nil))
      (:non-greedy-repetition (%sexp-repetition form t))
      (:back-reference (%sexp-back-reference form))
      (:char-class (%sexp-char-class form nil))
      (:inverted-char-class (%sexp-char-class form t))
      (:flags (dolist (flag (rest form))
                (unless (%sexp-mode flag)
                  (%sexp-refuse form "~S is not a mode keyword" flag)))
              (make-rx-empty))
      (t (let ((refused (assoc head +sexp-refused-forms+)))
           (%sexp-refuse form (if refused (cdr refused) "not a form of the mapped subset")))))))

(defun %sexp-convert (form)
  (if (consp form) (%sexp-compound form) (%sexp-atom form)))

(defun parse-sexp-regex (tree &key case-insensitive-mode multi-line-mode single-line-mode)
  "The AST of the cl-ppcre-style parse TREE: (values ast group-count). The
   modes are cl-ppcre's CREATE-SCANNER keywords — the flags the tree starts
   with. Signals SEXP-REGEX-REFUSED for a form outside the mapped subset.
   TREE is not modified (cl-ppcre's own CONVERT modifies its argument)."
  (let* ((*sexp-flags* (list (and case-insensitive-mode t) (and multi-line-mode t)
                             (and single-line-mode t)))
         (*sexp-group-count* 0)
         (*sexp-names* '())
         (ast (%sexp-convert tree)))
    (labels ((check-refs (node)
               (typecase node
                 (rx-backref (when (> (rx-backref-index node) *sexp-group-count*)
                               (%sexp-refuse (list :back-reference (rx-backref-index node))
                                             "the pattern has ~d register~:p" *sexp-group-count*)))
                 (rx-sequence (mapc #'check-refs (rx-sequence-children node)))
                 (rx-alternation (mapc #'check-refs (rx-alternation-branches node)))
                 (rx-group (check-refs (rx-group-body node)))
                 (rx-quantifier (check-refs (rx-quantifier-body node))))))
      (check-refs ast))
    (values ast *sexp-group-count*)))

(defmethod parse-pattern ((pattern list) &key case-insensitive single-line extended quote)
  "An s-expression: its own modes and names; the keyword flags are the XPath
   string dialect's and do not apply."
  (declare (ignore case-insensitive single-line extended quote))
  (multiple-value-bind (ast group-count) (parse-sexp-regex pattern)
    (values ast group-count nil)))

(defun compile-sexp-regex (tree &key (backend :auto) case-insensitive-mode multi-line-mode
                                     single-line-mode)
  "Compile the cl-ppcre-style parse TREE (see the file header for the mapped
   subset and the one difference). The result answers the ordinary protocol
   — XPATH-REGEX-SCAN, -SCAN-ALL, -MATCH-P — and MATCH-CAPTURE by symbol.

   BACKEND is :THOMPSON, :NATIVE, or :AUTO — :NATIVE when the tree has a
   back-reference (no state-set engine can match one), :THOMPSON otherwise.
   The string backends (:pcre2, :ppcre) take the XPath dialect as text and
   cannot receive a tree."
  (multiple-value-bind (ast group-count)
      (parse-sexp-regex tree :case-insensitive-mode case-insensitive-mode
                             :multi-line-mode multi-line-mode
                             :single-line-mode single-line-mode)
    (let ((pattern (let ((*print-length* 20) (*print-level* 6)) (prin1-to-string tree)))
          (chosen (if (eq backend :auto)
                      (if (ast-has-backrefs ast) :native :thompson)
                      backend)))
      (ecase chosen
        (:thompson (compile-thompson-regex-from-ast ast group-count pattern))
        (:native (compile-nfa-regex-from-ast ast group-count pattern))))))

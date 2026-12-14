;;;; bind.lisp — binding captures by NAME: with-captures, do-captures, lex-case.
;;;;
;;;; docs/regex-engine-scope.md N5, N9, stage C6.
;;;;
;;;; cl-ppcre's REGISTER-GROUPS-BIND binds by POSITION and never sees a name,
;;;; so reordering a pattern's groups silently re-binds its variables. These
;;;; macros bind by the name the pattern gives a group, and — when the pattern
;;;; is a literal — check every bound name WHEN THE MACRO EXPANDS: a misspelt
;;;; name, a name the pattern does not have, or an optional capture claimed
;;;; :REQUIRED is a compile-time error that lists the pattern's names, and a
;;;; correct binding resolves to the group NUMBER, so the expansion reads
;;;; (SVREF GROUPS N) with no name lookup per match. The binding is declared
;;;; STRING when every match sets the capture (AST-NAME-MANDATORY-P, N5) and
;;;; (OR NULL STRING) when some match does not.
;;;;
;;;; NAMES COME FROM THE S-EXPRESSION FRONT END (sexp.lisp). The XPath string
;;;; dialect has none — XPath 4.0's named groups are a deferred tier — so a
;;;; literal string pattern is refused with that reason.
;;;;
;;;; A NON-LITERAL pattern (a form evaluating to a compiled regex or a tree)
;;;; cannot be checked at expansion. Its names resolve at the first call,
;;;; through the compiled object's capture table, with the same errors, and
;;;; the resolution is cached per binding site in one cons replaced atomically
;;;; — a cost per SITE, not per match.
;;;;
;;;; A BINDING is NAME, or (NAME option…) where the options are a function
;;;; form (applied to the substring when the capture is set), :EXTENT (bind
;;;; the (start . end) pair instead), and :REQUIRED (a claim, checked, that
;;;; every match sets it). Parsing at expansion is safe: both parsers are pure
;;;; functions of the pattern.

(in-package #:heddle)

(define-condition capture-binding-error (error)
  ((macro :initarg :macro :reader capture-binding-error-macro)
   (name :initarg :name :initform nil :reader capture-binding-error-name)
   (names :initarg :names :initform :unknown :reader capture-binding-error-names)
   (problem :initarg :problem :reader capture-binding-error-problem))
  (:report (lambda (c stream)
             (format stream "~(~a~): ~a~:[~; — the pattern's names are ~s~]"
                     (capture-binding-error-macro c) (capture-binding-error-problem c)
                     (listp (capture-binding-error-names c))
                     (capture-binding-error-names c)))))

(defun %binding-error (macro name names problem &rest args)
  (error 'capture-binding-error :macro macro :name name :names names
                                :problem (apply #'format nil problem args)))

;;; ------------------------------------------------------------------ bindings

(defun %parse-capture-binding (macro spec)
  "(list name function-form extent-p required-p) for the binding SPEC."
  (multiple-value-bind (name options)
      (if (consp spec) (values (first spec) (rest spec)) (values spec nil))
    (unless (and name (symbolp name) (not (keywordp name)) (not (constantp name)))
      (%binding-error macro name :unknown "~s is not a variable name, so it cannot bind a capture" name))
    (let ((fn nil) (extent nil) (required nil))
      (dolist (option options)
        (case option
          (:extent (setf extent t))
          (:required (setf required t))
          (t (when fn
               (%binding-error macro name :unknown "the binding of ~s names two functions" name))
             (setf fn option))))
      (when (and fn extent)
        (%binding-error macro name :unknown "the binding of ~s both converts and takes the extent" name))
      (list name fn extent required))))

(defun %check-capture-name (macro table name required)
  "The group number NAME reads in TABLE, after checking that TABLE has the
   name and, when REQUIRED, that every match sets it."
  (let ((names (and table (capture-table-names table))))
    (unless (member name names :test #'eq)
      (%binding-error macro name names "~s is not a group name of the pattern" name))
    (when (and required (not (member name (capture-table-mandatory-names table) :test #'eq)))
      (%binding-error macro name names "~s is optional — a match can leave it unset — ~
                                        so it cannot be :REQUIRED" name))
    (capture-table-name-group table name)))

(defun %capture-value-form (groups string number binding fn-var set &optional octets)
  "The form binding one capture: NIL when unset, else the substring, the
   function's value on it, or the extent. SET (the name is mandatory, known
   at expansion) drops the unset test: the binding is declared STRING or
   CONS, and an (AND G …) around it made SBCL warn that NIL conflicts with
   the declaration."
  (destructuring-bind (name fn extent required) binding
    (declare (ignore name fn required))
    (let* ((g (gensym "G"))
           (value (cond (octets
                         ;; over bytes a capture is its extent, or the function
                         ;; applied to (octets start end) — no string is built
                         (if fn-var
                             `(funcall ,fn-var ,string (car ,g) (cdr ,g))
                             `(cons (car ,g) (cdr ,g))))
                        (extent `(cons (car ,g) (cdr ,g)))
                        (fn-var `(funcall ,fn-var (subseq ,string (car ,g) (cdr ,g))))
                        (t `(subseq ,string (car ,g) (cdr ,g))))))
      `(let ((,g (svref ,groups ,number)))
         ,(if set value `(and ,g ,value))))))

(defun %capture-type (binding mandatory &optional octets)
  "The declaration for BINDING when MANDATORY (a list of names, or :UNKNOWN)
   says whether every match sets it; NIL when nothing can be promised."
  (destructuring-bind (name fn extent required) binding
    (declare (ignore required))
    (when octets (setf extent t))
    (unless (or fn (eq mandatory :unknown))
      (let ((set (member name mandatory :test #'eq)))
        `(type ,(if extent
                    (if set 'cons '(or null cons))
                    (if set 'string '(or null string)))
               ,name)))))

;;; ------------------------------------------------------------------ patterns

(defun %literal-pattern (form)
  "(values value :string|:tree) when FORM is a literal pattern, else NIL."
  (cond ((stringp form) (values form :string))
        ((and (consp form) (eq (first form) 'quote) (consp (rest form)))
         (let ((value (second form)))
           (values value (if (stringp value) :string :tree))))
        (t (values nil nil))))

(defun %refuse-string-pattern (macro)
  (%binding-error macro nil :unknown
                  "an XPath-dialect string pattern has no named groups (4.0's are a ~
                   deferred tier); write the pattern as a cl-ppcre-style s-expression"))

(defun %tree-capture-table (tree)
  (multiple-value-bind (ast group-count) (parse-sexp-regex tree)
    (build-capture-table ast group-count)))

(defun %pattern-capture-table (pattern)
  "The capture table of a pattern given as a string or a tree, for a tagged
   machine's literal pairs."
  (multiple-value-bind (ast group-count)
      (parse-pattern pattern)
    (build-capture-table ast group-count)))

(defun %compiled-capture-table (compiled)
  (typecase compiled
    (compiled-thompson-regex (tp-capture-table (compiled-thompson-regex-program compiled)))
    (compiled-nfa-regex (compiled-nfa-regex-table compiled))
    (t nil)))

(defun %capture-site-resolve (site value macro specs)
  "(values compiled numbers) for a NON-LITERAL pattern VALUE at the binding
   site SITE — a cons whose car caches (value compiled . numbers). SPECS is a
   list of (name . required). The checks are %CHECK-CAPTURE-NAME's, made at
   the first call with each new VALUE."
  (let ((entry (car site)))
    (if (and entry (eq (first entry) value))
        (values (second entry) (cddr entry))
        (let* ((compiled (cond ((stringp value) (%refuse-string-pattern macro))
                               ((consp value) (compile-sexp-regex value))
                               (t value)))
               (table (%compiled-capture-table compiled))
               (numbers (map 'simple-vector
                             (lambda (spec) (%check-capture-name macro table (car spec) (cdr spec)))
                             specs)))
          (setf (car site) (list* value compiled numbers))
          (values compiled numbers)))))

(defun %captures-scan (compiled string start end)
  (xpath-regex-scan compiled (if end (subseq string 0 end) string) :start (or start 0)))

;;; ------------------------------------------------------------------ the bodies

(defun %binding-body (macro bindings groups string numbers mandatory body &optional octets)
  "The LET that binds BINDINGS from GROUPS and STRING and runs BODY. NUMBERS
   is a list of group numbers (literal, resolved at expansion) or a FORM
   evaluating to a vector of them (non-literal)."
  (declare (ignore macro))
  (let ((fn-vars (mapcar (lambda (b) (and (second b) (gensym "FN"))) bindings)))
    (values
     ;; the function forms, evaluated once, outside the bindings
     (loop for b in bindings for v in fn-vars when v collect (list v (second b)))
     `(let ,(loop for b in bindings for v in fn-vars for i from 0
                  collect (list (first b)
                                (%capture-value-form groups string
                                                     (if (and (listp numbers) (every #'integerp numbers))
                                                         (nth i numbers)
                                                         `(svref ,numbers ,i))
                                                     b v
                                                     (and (listp mandatory)
                                                          (member (first b) mandatory :test #'eq)
                                                          t)
                                                     octets)))
        (declare ,@(remove nil (mapcar (lambda (b) (%capture-type b mandatory octets)) bindings)))
        ,@body))))

(defmacro with-captures (bindings (pattern string &key start end) &body body)
  "Match PATTERN against STRING (from START, before END) and, when it
   matches, run BODY with each binding bound to its named capture; NIL
   without running BODY when it does not. See the file header for the
   binding syntax and for what a literal pattern gets checked at expansion."
  (let* ((parsed (mapcar (lambda (b) (%parse-capture-binding 'with-captures b)) bindings))
         (s (gensym "STRING")) (m (gensym "MATCH")) (groups (gensym "GROUPS")))
    (multiple-value-bind (literal kind) (%literal-pattern pattern)
      (ecase kind
        (:string (%refuse-string-pattern 'with-captures))
        (:tree
         (let ((table (%tree-capture-table literal)))
           (multiple-value-bind (fn-lets inner)
               (%binding-body 'with-captures parsed groups s
                              (mapcar (lambda (b) (%check-capture-name 'with-captures table (first b) (fourth b)))
                                      parsed)
                              (capture-table-mandatory-names table) body)
             `(let ((,s ,string) ,@fn-lets)
                (let ((,m (%captures-scan (load-time-value (compile-sexp-regex ',literal)) ,s ,start ,end)))
                  (when ,m
                    (let ((,groups (match-result-groups ,m)))
                      ,inner)))))))
        ((nil)
         (let ((p (gensym "PATTERN")) (c (gensym "COMPILED")) (numbers (gensym "NUMBERS")))
           (multiple-value-bind (fn-lets inner)
               (%binding-body 'with-captures parsed groups s numbers :unknown body)
             `(let* ((,p ,pattern) (,s ,string) ,@fn-lets)
                (multiple-value-bind (,c ,numbers)
                    (%capture-site-resolve (load-time-value (list nil)) ,p 'with-captures
                                           ',(mapcar (lambda (b) (cons (first b) (fourth b))) parsed))
                  (let ((,m (%captures-scan ,c ,s ,start ,end)))
                    (when ,m
                      (let ((,groups (match-result-groups ,m)))
                        ,inner))))))))))))

(defmacro do-captures ((bindings (pattern string) &optional result) &body body)
  "Run BODY once per match of PATTERN in STRING, left to right, with the
   bindings of WITH-CAPTURES; then return RESULT (evaluated without them)."
  (let* ((parsed (mapcar (lambda (b) (%parse-capture-binding 'do-captures b)) bindings))
         (s (gensym "STRING")) (m (gensym "MATCH")) (groups (gensym "GROUPS")))
    (multiple-value-bind (literal kind) (%literal-pattern pattern)
      (ecase kind
        (:string (%refuse-string-pattern 'do-captures))
        (:tree
         (let ((table (%tree-capture-table literal)))
           (multiple-value-bind (fn-lets inner)
               (%binding-body 'do-captures parsed groups s
                              (mapcar (lambda (b) (%check-capture-name 'do-captures table (first b) (fourth b)))
                                      parsed)
                              (capture-table-mandatory-names table) body)
             `(let ((,s ,string) ,@fn-lets)
                (dolist (,m (xpath-regex-scan-all (load-time-value (compile-sexp-regex ',literal)) ,s)
                            ,result)
                  (let ((,groups (match-result-groups ,m)))
                    ,inner))))))
        ((nil)
         (let ((p (gensym "PATTERN")) (c (gensym "COMPILED")) (numbers (gensym "NUMBERS")))
           (multiple-value-bind (fn-lets inner)
               (%binding-body 'do-captures parsed groups s numbers :unknown body)
             `(let* ((,p ,pattern) (,s ,string) ,@fn-lets)
                (multiple-value-bind (,c ,numbers)
                    (%capture-site-resolve (load-time-value (list nil)) ,p 'do-captures
                                           ',(mapcar (lambda (b) (cons (first b) (fourth b))) parsed))
                  (declare (ignorable ,numbers))
                  (dolist (,m (xpath-regex-scan-all ,c ,s) ,result)
                    (let ((,groups (match-result-groups ,m)))
                      ,inner)))))))))))

;;; ------------------------------------------------------------------ lex-case

(defun %lex-site-resolve (site value clauses)
  "(values machine per-clause-number-vectors) for a NON-LITERAL tagged
   machine VALUE; CLAUSES is a list of (tag (name . required) …)."
  (let ((entry (car site)))
    (if (and entry (eq (first entry) value))
        (values (first entry) (rest entry))
        (let* ((program (and (compiled-thompson-regex-p value)
                             (compiled-thompson-regex-program value)))
               (tags (and program (tp-tag-vector program))))
          (unless tags
            (%binding-error 'lex-case nil :unknown "~s is not a tagged machine (COMPILE-TAGGED-ALTERNATION)" value))
          (let ((vectors
                  (mapcar (lambda (clause)
                            (let ((index (position (first clause) tags)))
                              (unless index
                                (%binding-error 'lex-case (first clause) (coerce tags 'list)
                                                "the machine has no tag ~s" (first clause)))
                              (let ((table (let ((tables (tp-tag-tables program)))
                                             (and tables (svref tables index)))))
                                (map 'simple-vector
                                     (lambda (spec) (%check-capture-name 'lex-case table (car spec) (cdr spec)))
                                     (rest clause)))))
                          clauses)))
            (setf (car site) (cons value vectors))
            (values value vectors))))))

(defmacro lex-case ((machine string &key (start 0) end token-end) &body clauses)
  "Lex the token at START of STRING with the tagged MACHINE (LEX-TOKEN: the
   longest match, the first-declared tag) and run the clause for its tag:
   (TAG (binding…) body…), bindings as WITH-CAPTURES's against that tag's
   own pattern; (OTHERWISE body…) or (T body…) when no clause names the tag
   or nothing lexes. TOKEN-END, when given, is a symbol bound to the token's
   end in every clause. A literal MACHINE is a quoted list of (TAG . PATTERN)
   — PATTERN a string or an s-expression tree — and every clause's tag and
   names are checked at expansion."
  (let* ((s (gensym "STRING")) (tag (gensym "TAG")) (tend (gensym "END")) (groups (gensym "GROUPS"))
         (otherwise (find-if (lambda (c) (member (first c) '(otherwise t))) clauses))
         (tagged (remove otherwise clauses))
         (parsed (mapcar (lambda (c)
                           (unless (and (consp c) (listp (second c)) (first c))
                             (%binding-error 'lex-case nil :unknown "~s is not a clause (TAG (binding…) body…)" c))
                           (list (first c)
                                 (mapcar (lambda (b) (%parse-capture-binding 'lex-case b)) (second c))
                                 (cddr c)))
                         tagged)))
    (multiple-value-bind (literal kind) (%literal-pattern machine)
      (when (eq kind :string)
        (%binding-error 'lex-case nil :unknown "a machine is a list of (TAG . PATTERN), not a string"))
      (flet ((expansion (machine-form numbers-for mandatory-for &optional numbers-var)
               `(let ((,s ,string))
                  (multiple-value-bind (,tag ,tend ,groups) (lex-token ,machine-form ,s :start ,start :end ,end)
                    (declare (ignorable ,tend ,groups))
                    (let (,@(when token-end `((,token-end ,tend))))
                      (case ,tag
                        ,@(loop for (key bindings body) in parsed for i from 0
                                collect (multiple-value-bind (fn-lets inner)
                                            (%binding-body 'lex-case bindings groups s
                                                           (funcall numbers-for i numbers-var)
                                                           (funcall mandatory-for i) body)
                                          `((,key) (let ,fn-lets ,inner))))
                        (otherwise ,@(rest otherwise))))))))
        (if (eq kind :tree)
            (let* ((pairs literal)
                   (tags (mapcar #'car pairs))
                   (tables (mapcar (lambda (pair) (%pattern-capture-table (cdr pair))) pairs))
                   (clause-tables
                     (mapcar (lambda (clause)
                               (let ((at (position (first clause) tags)))
                                 (unless at
                                   (%binding-error 'lex-case (first clause) tags "the machine has no tag ~s" (first clause)))
                                 (nth at tables)))
                             parsed))
                   (numbers (loop for clause in parsed for table in clause-tables
                                  collect (mapcar (lambda (b) (%check-capture-name 'lex-case table (first b) (fourth b)))
                                                  (second clause)))))
              (expansion `(load-time-value (compile-tagged-alternation ',pairs))
                         (lambda (i var) (declare (ignore var)) (nth i numbers))
                         (lambda (i) (capture-table-mandatory-names (nth i clause-tables)))))
            (let ((m (gensym "MACHINE")) (vectors (gensym "NUMBERS")))
              `(multiple-value-bind (,m ,vectors)
                   (%lex-site-resolve (load-time-value (list nil)) ,machine
                                      ',(mapcar (lambda (c) (cons (first c)
                                                                  (mapcar (lambda (b) (cons (first b) (fourth b)))
                                                                          (second c))))
                                                parsed))
                 (declare (ignorable ,vectors))
                 ,(expansion m
                             (lambda (i var) (declare (ignore var)) `(nth ,i ,vectors))
                             (lambda (i) (declare (ignore i)) :unknown)))))))))

;;; ------------------------------------------------------------------ byte ranges

(defun %char-offset->byte (buffer start end chars)
  "The byte index CHARS characters after byte START of the UTF-8
   BUFFER[START, END), the characters as the decoder reads them
   (%UTF8-OCTET-AFTER), ill-formed octets too."
  (declare (type (simple-array (unsigned-byte 8) (*)) buffer) (type fixnum start end chars))
  (%utf8-octet-after buffer start end chars))

(defun %range-captures (compiled buffer start end)
  "When COMPILED matches the WHOLE of the UTF-8 BUFFER[START, END), its
   numbered group vector with each (start . end) turned into BYTE offsets
   into BUFFER (a vector of one NIL for a pattern without groups); NIL when
   it does not. LEX-TOKEN-RANGE gives the longest match at START, so the
   whole range matched exactly when that match ends at END. Its groups
   count characters from START: for an ASCII range that is the byte count,
   and the fresh conses are shifted in place; otherwise each offset is
   walked."
  (multiple-value-bind (tag byte-end chars groups) (lex-token-range compiled buffer start end)
    (when (and tag (eql byte-end end))
      (let ((ascii (= chars (- end start))))
        (if (null groups)
            (load-time-value (vector nil) t)
            (progn
              (loop for i from 1 below (length groups)
                    for g = (svref groups i)
                    when g
                      do (if ascii
                             (setf (car g) (+ start (car g)) (cdr g) (+ start (cdr g)))
                             (setf (car g) (%char-offset->byte buffer start end (car g))
                                   (cdr g) (%char-offset->byte buffer start end (cdr g)))))
              groups))))))

(defun %check-names-are-slots (macro table class-name)
  "Refuse unless TABLE's names are exactly CLASS-NAME's slot names (EQ), read
   through the MOP — the capture-to-slot claim of N10, checked at expansion.
   A class is finalized only when it is not yet: a structure class is from
   its definition, and Clozure CL has no FINALIZE-INHERITANCE method for one
   (SBCL's does nothing), so asking it there stopped every :SLOTS-OF
   naming a structure."
  (let ((class (find-class class-name nil)))
    (unless class
      (%binding-error macro nil (capture-table-names table) ":slots-of ~s names no class" class-name))
    (unless (host:class-finalized-p class)
      (host:finalize-inheritance class))
    (let ((slots (mapcar #'host:slot-definition-name (host:class-slots class)))
          (names (capture-table-names table)))
      (unless (and (subsetp names slots :test #'eq) (subsetp slots names :test #'eq))
        (%binding-error macro nil names "the pattern's names are not ~s's slot names ~s" class-name slots)))))

(defmacro with-range-captures (bindings (pattern octets start end &key slots-of) &body body)
  "When PATTERN matches the WHOLE UTF-8 range OCTETS[START, END), run BODY
   with each binding bound to its capture's BYTE extent (start . end) — or,
   for (NAME function), the function's value on (octets start end) — and NIL
   when unset; NIL without running BODY when the range does not match. No
   string is built. Bindings, :REQUIRED, and the expansion-time checks are
   WITH-CAPTURES's; the pattern must be a literal s-expression. :SLOTS-OF
   CLASS additionally requires the pattern's names to be exactly CLASS's
   slot names (docs/regex-engine-scope.md N10)."
  (let* ((parsed (mapcar (lambda (b) (%parse-capture-binding 'with-range-captures b)) bindings))
         (o (gensym "OCTETS")) (groups (gensym "GROUPS")))
    (multiple-value-bind (literal kind) (%literal-pattern pattern)
      (unless (eq kind :tree)
        (if (eq kind :string)
            (%refuse-string-pattern 'with-range-captures)
            (%binding-error 'with-range-captures nil :unknown "the pattern must be a literal s-expression")))
      (let ((table (%tree-capture-table literal)))
        (when slots-of (%check-names-are-slots 'with-range-captures table slots-of))
        (multiple-value-bind (fn-lets inner)
            (%binding-body 'with-range-captures parsed groups o
                           (mapcar (lambda (b) (%check-capture-name 'with-range-captures table (first b) (fourth b)))
                                   parsed)
                           (capture-table-mandatory-names table) body t)
          `(let ((,o ,octets) ,@fn-lets)
             (let ((,groups (%range-captures (load-time-value (compile-sexp-regex ',literal)) ,o ,start ,end)))
               (when ,groups
                 ,inner))))))))

;;;; fuzz.lisp — heddle's engines against each other and against cl-ppcre.
;;;;
;;;;   (asdf:load-system "heddle/fuzz")
;;;;   (heddle-fuzz:run :seed 1 :count 2000)
;;;;
;;;; WHY. The feature differentials in heddle-tests compare an engine with
;;;; a feature on and with it off. They cannot see a bug the two share. This
;;;; compares heddle's engines with each other and with an independent one,
;;;; cl-ppcre through the :ppcre backend, on random patterns and inputs.
;;;; Each disagreement is shrunk to a small pattern and input before it is
;;;; reported.
;;;;
;;;; THE COMMON CORE. XPath's regular expressions are not Perl's, so the
;;;; generator stays where the two are specified to agree. Every
;;;; restriction below is a known difference between the dialects, not a
;;;; bug. Each is listed so that lifting it is a decision:
;;;;
;;;;   - ASCII input from "abcx1 .-" plus newline. On those characters
;;;;     XPath's \w ([^\p{P}\p{Z}\p{C}]) agrees with Perl's [A-Za-z0-9_]:
;;;;     no `_` (Pc, a non-word to XPath), no symbol such as `+` (Sm, a word
;;;;     to XPath). \s agrees without form feed or vertical tab, and \d
;;;;     agrees on ASCII.
;;;;   - No literal digit in a pattern. `\1` followed by `2` would be a
;;;;     two-digit back-reference in XPath, so digits come only from \d and
;;;;     classes.
;;;;   - Multiline inputs have no CR and no trailing newline. There XPath's
;;;;     `^` (not after a newline that ends the input) and `$` (before CR
;;;;     too) differ from Perl's.
;;;;   - No `x` flag. XPath keeps white space inside a class, and Perl
;;;;     takes `#` as a comment.
;;;;   - A CAPTURE ZONE (AST-CAPTURE-ZONE-P) is compared by spans, never by
;;;;     group values. F&O 3.1 leaves those implementation-dependent, and
;;;;     PCRE's empty-iteration rule (heddle's) is not Perl's.
;;;;   - Back-references name a group already closed, as heddle's parser
;;;;     requires.
;;;;
;;;; ONE DIFFERENCE IS NOT EXCLUDED, BUT EXPECTED: a back-reference to a
;;;; group that captured nothing matches the zero-length string in XPath
;;;; (F&O 3.1 §5.6.1.4) and fails in Perl, so `(a)|\1` on "" is an :ORACLE
;;;; finding that perl adjudicates :HEDDLE-DIFFERS, or :UNDECIDED when the
;;;; difference is past the first match (`(^)|\1` on "b": a second, empty
;;;; match at 1). Seed 1 at 2,000 patterns gives seven such, all alternations
;;;; with the back-reference in another branch than its group
;;;; (cl-xml-vocabularies plan-0421). The canary lists it beside `\w` on `_`.
;;;;
;;;; VERDICTS. :INTERNAL means heddle's own engines disagree. That is a bug
;;;; whatever cl-ppcre says. :ORACLE means heddle agrees with itself and
;;;; not with cl-ppcre. That is a lead: a heddle bug, a cl-ppcre bug, or a
;;;; dialect difference this generator should have excluded. A timeout is
;;;; counted, not judged.

(defpackage #:heddle-fuzz
  (:use #:cl)
  (:export #:run #:generate-pattern #:compare))

(in-package #:heddle-fuzz)

(defvar *rs* (sb-ext:seed-random-state 1))
(defvar *timeout* 2 "Seconds an engine may take on one case before it is skipped.")

(defun pick (seq) (elt seq (random (length seq) *rs*)))
(defun chance (n) (zerop (random n *rs*)))

;;; -------------------------------------------------------------------
;;; Patterns as trees, so a failure can be shrunk structurally
;;; -------------------------------------------------------------------
;;;
;;; (:lit "a") (:raw "[ab]") (:seq n…) (:alt n…) (:group n) (:nc n)
;;; (:quant n min max lazy) (:bol) (:eol) (:backref k)

(defparameter +literals+ '("a" "b" "c" "x" " " "\\." "\\-" "\\n"))

(defparameter +classes+ '("[ab]" "[a-c]" "[^a]" "[^\\n]" "[0-9]" "[abx]" "[^ ]" "." "\\d" "\\D" "\\w" "\\W" "\\s" "\\S"
                          ;; a block name heddle has no table for, so no charset (a
                          ;; table-less \P{…} keyed DFAs as matching anything, and a
                          ;; class run of one crashed: fd42a3d, 2026-10-09)
                          "\\p{IsEmoticons}" "\\P{IsEmoticons}" "[\\p{IsEmoticons}a]" "\\p{L}"))

(defun gen (depth closed)
  "A random tree; CLOSED is the count of groups closed before it, which a
   back-reference may name. Returns (values tree closed-after)."
  (let ((r (random (if (<= depth 0) 6 12) *rs*)))
    (case r
      ((0 1 2) (values (list :lit (pick +literals+)) closed))
      ((3 4) (values (list :raw (pick +classes+)) closed))
      (5 (cond ((and (plusp closed) (chance 3)) (values (list :backref (1+ (random (min closed 9) *rs*))) closed))
               ((chance 2) (values (list :bol) closed))
               (t (values (list :eol) closed))))
      ((6 7) (let ((kids '()) (c closed))
               (dotimes (i (+ 2 (random 3 *rs*)))
                 (multiple-value-bind (k c2) (gen (1- depth) c) (push k kids) (setf c c2)))
               (values (cons :seq (nreverse kids)) c)))
      (8 (let ((kids '()) (c closed))
           (dotimes (i (+ 2 (random 2 *rs*)))
             (multiple-value-bind (k c2) (gen (1- depth) c) (push k kids) (setf c c2)))
           (values (cons :alt (nreverse kids)) c)))
      (9 (multiple-value-bind (k c) (gen (1- depth) closed)
           (values (list :group k) (1+ c))))
      (10 (multiple-value-bind (k c) (gen (1- depth) closed) (values (list :nc k) c)))
      (t (multiple-value-bind (k c) (gen (1- depth) closed)
           (let* ((kind (random 6 *rs*))
                  (min (case kind (0 0) (1 1) (2 0) (t (random 3 *rs*))))
                  (max (case kind (0 nil) (1 nil) (2 1) (3 min) (4 (+ min (random 3 *rs*))) (t nil))))
             (values (list :quant k min max (chance 4)) c)))))))

(defun group-count (tree)
  (if (consp tree)
      (+ (if (eq (first tree) :group) 1 0)
         (reduce #'+ (mapcar #'group-count (remove-if-not #'consp (rest tree)))))
      0))

(defun print-tree (tree out)
  (ecase (first tree)
    (:lit (write-string (second tree) out))
    (:raw (write-string (second tree) out))
    (:bol (write-char #\^ out))
    (:eol (write-char #\$ out))
    (:backref (format out "\\~d" (second tree)))
    (:seq (dolist (k (rest tree)) (print-tree k out)))
    (:alt (loop for (k . more) on (rest tree)
                do (print-tree k out) (when more (write-char #\| out))))
    (:group (write-char #\( out) (print-tree (second tree) out) (write-char #\) out))
    (:nc (write-string "(?:" out) (print-tree (second tree) out) (write-char #\) out))
    (:quant
     (destructuring-bind (k min max lazy) (rest tree)
       ;; a quantified quantifier, sequence or alternation is wrapped,
       ;; since XPath has no `a**` and `ab*` would quantify only `b`
       (if (member (first k) '(:quant :seq :alt :bol :eol))
           (progn (write-string "(?:" out) (print-tree k out) (write-char #\) out))
           (print-tree k out))
       (write-string (cond ((and (eql min 0) (null max)) "*")
                           ((and (eql min 1) (null max)) "+")
                           ((and (eql min 0) (eql max 1)) "?")
                           ((null max) (format nil "{~d,}" min))
                           ((eql min max) (format nil "{~d}" min))
                           (t (format nil "{~d,~d}" min max)))
                     out)
       (when lazy (write-char #\? out))))))

(defun pattern-string (tree) (with-output-to-string (o) (print-tree tree o)))

(defvar *depth* 5 "How deep GENERATE-PATTERN's trees may nest.")

(defun generate-pattern () (values (gen *depth* 0)))

(defun generate-input (flags)
  (let* ((multiline (member :m flags))
         ;; é, an emoticon and an emoji outside that block: past ASCII,
         ;; inside and outside the table-less class
         (alphabet (if (member :i flags) "abcxAB1 .-é😀💜" "abcx1 .-é😀💜"))
         (s (coerce (loop repeat (random 14 *rs*)
                          collect (if (chance 9) #\Newline (pick alphabet)))
                    'string)))
    (if multiline (string-right-trim '(#\Newline) s) s)))

;;; -------------------------------------------------------------------
;;; Running one case on every engine
;;; -------------------------------------------------------------------

(defun compile-with (backend pattern flags)
  (let ((heddle:*regex-backend* backend))
    (heddle:clear-regex-cache)
    (heddle:compile-xpath-regex pattern :case-insensitive (and (member :i flags) t)
                                        :multiline (and (member :m flags) t)
                                        :single-line (and (member :s flags) t))))

(defun capture-zone-p (pattern flags)
  (heddle::ast-capture-zone-p (heddle::parse-regex pattern :case-insensitive (and (member :i flags) t))))

(defun observe (cr input zone)
  "What CR says about INPUT: match-p, every match's span (and groups, when
   not a capture zone), and fn:tokenize's answer or its refusal."
  (flet ((matches ()
           (mapcar (lambda (m)
                     (if zone
                         (list (heddle:match-result-start m) (heddle:match-result-end m))
                         (list (heddle:match-result-start m) (heddle:match-result-end m)
                               (coerce (subseq (heddle:match-result-groups m) 1) 'list))))
                   (heddle:xpath-regex-scan-all cr input))))
    (list (and (heddle:xpath-regex-match-p cr input) t)
          (matches)
          (handler-case (heddle:xpath-regex-split cr input) (error () :refused)))))

(defparameter +engines+
  '((:native . nil) (:native-plain . nil) (:thompson . nil) (:thompson-warm . nil) (:auto . nil) (:ppcre . t))
  "Each engine, and whether it is the oracle. :NATIVE-PLAIN is :native
   without sub-expression delegation; :THOMPSON-WARM is :thompson warm from
   its first search (*DFA-WARM-WORK* 0), so these short inputs reach the
   DFAs and their alphabets.")

(defun run-engine (engine pattern input flags zone)
  "ENGINE's observation, :REFUSED when it will not compile the pattern,
   :TIMEOUT, or :CRASH when it exhausts the stack or heap, which is a
   STORAGE-CONDITION and not an ERROR. cl-ppcre's matchers recurse once per
   repetition and overflow on deep ones; COMPARE skips the oracle then. A
   heddle engine crashing on these short inputs is a finding.

   Only COMPILING may refuse. An error while MATCHING is an answer, (:ERROR
   message), which no other engine gives: until 2026-10-09 every error was
   :REFUSED, so a class run's TYPE-ERROR on \\p{IsEmoticons}+ passed as a
   refusal and the fuzzer never reported it."
  (let ((heddle:*dfa-warm-work* (if (eq engine :thompson-warm) 0 heddle:*dfa-warm-work*)))
    (handler-case
        (sb-ext:with-timeout *timeout*
          (let ((cr (handler-case
                        (case engine
                          (:native-plain (let ((heddle:*delegate-subexpressions* nil))
                                           (compile-with :native pattern flags)))
                          (:thompson-warm (compile-with :thompson pattern flags))
                          (t (compile-with engine pattern flags)))
                      (error () (return-from run-engine :refused)))))
            (handler-case (observe cr input zone)
              (error (e) (list :error (princ-to-string e))))))
      (sb-ext:timeout () :timeout)
      (storage-condition () :crash))))

(defun compare (pattern input flags)
  "NIL when every engine agrees (or could not answer), else (values verdict
   observations)."
  (let* ((zone (ignore-errors (capture-zone-p pattern flags)))
         (seen (loop for (engine . nil) in +engines+
                     collect (cons engine (run-engine engine pattern input flags zone))))
         (answers (remove-if (lambda (o) (member (cdr o) '(:timeout :refused))) seen))
         (heddle-answers (remove :ppcre answers :key #'car))
         ;; the oracle crashing is the oracle's limit, not a verdict; and past
         ;; ASCII its classes are not XPath's (\w is letters, digits and _,
         ;; where XPath's takes symbols such as emoji), so there only the
         ;; engines are compared, with each other
         (oracle (let ((o (cdr (assoc :ppcre answers))))
                   (and (not (eq o :crash))
                        (every (lambda (c) (< (char-code c) 128)) input)
                        o))))
    (cond
      ;; :thompson refusing a back-reference is by design, and so is the
      ;; oracle refusing what XPath allows; only answers are compared
      ((< (length heddle-answers) 1) nil)
      ((notevery (lambda (o) (equalp (cdr o) (cdr (first heddle-answers)))) heddle-answers)
       (values :internal seen))
      ((and oracle (not (equalp oracle (cdr (first heddle-answers)))))
       (values :oracle seen))
      (t nil))))

;;; -------------------------------------------------------------------
;;; Shrinking
;;; -------------------------------------------------------------------

(defun subtrees (tree)
  "Smaller trees to try in place of TREE, simplest first."
  (case (first tree)
    ((:seq :alt)
     (let ((kids (rest tree)))
       (append kids
               (loop for i below (length kids)
                     when (> (length kids) 2)
                       collect (cons (first tree) (append (subseq kids 0 i) (subseq kids (1+ i)))))
               (loop for i below (length kids)
                     append (loop for smaller in (subtrees (nth i kids))
                                  collect (cons (first tree)
                                                (append (subseq kids 0 i) (list smaller) (subseq kids (1+ i)))))))))
    ((:group :nc)
     (cons (second tree)
           (loop for smaller in (subtrees (second tree)) collect (list (first tree) smaller))))
    (:quant
     (destructuring-bind (k min max lazy) (rest tree)
       (append (list k)
               (when lazy (list (list :quant k min max nil)))
               (loop for smaller in (subtrees k) collect (list :quant smaller min max lazy)))))
    (:raw (list '(:lit "a")))
    (t '())))

(defun shrink (tree input flags verdict)
  "A smaller (values tree input flags) that still gives VERDICT."
  (flet ((still (tr in &optional (fl flags)) (eq (compare (pattern-string tr) in fl) verdict)))
    (loop
      (let ((progress nil))
        (dolist (flag flags)
          (when (still tree input (remove flag flags))
            (setf flags (remove flag flags) progress t)
            (return)))
        (dolist (smaller (subtrees tree))
          (when (still smaller input) (setf tree smaller progress t) (return)))
        (loop for i from 0 below (length input)
              for shorter = (concatenate 'string (subseq input 0 i) (subseq input (1+ i)))
              when (still tree shorter)
                do (setf input shorter progress t) (return))
        (unless progress (return (values tree input flags)))))))

;;; -------------------------------------------------------------------
;;; A third opinion, for :ORACLE findings
;;; -------------------------------------------------------------------
;;;
;;; When heddle and cl-ppcre disagree, perl(1), if installed, says which
;;; one the Perl family sides with. It is asked for the first match only,
;;; because Perl's //g steps past an empty match by its own rule, not
;;; XPath's. The pattern goes through the :ppcre backend's translation, the
;;; same text cl-ppcre was given, and reaches perl through the environment,
;;; so nothing needs quoting.

(defparameter +perl-script+
  "my $p = $ENV{HF_P}; my $s = $ENV{HF_S}; my $f = $ENV{HF_F};
   my $re = $f eq '' ? qr/$p/ : qr/(?$f)$p/;
   if ($s =~ $re) {
     print \"$-[0] $+[0]\";
     for my $i (1 .. $#+) { print defined $-[$i] ? \" $-[$i] $+[$i]\" : \" - -\" }
   } else { print \"none\" }")

(defun perl-first-match (pattern input flags)
  "(start end groups), :NONE, or NIL when perl cannot answer. GROUPS is a
   list like a COMPARE observation's: (start . end) or NIL per group."
  (ignore-errors
   (let* ((translated (heddle::ppcre-translate-pattern pattern :single-line (member :s flags)
                                                               :multiline (member :m flags)))
          (out (with-output-to-string (o)
                 (sb-ext:run-program "perl" (list "-e" +perl-script+)
                                     :search t :output o :error nil
                                     :environment (append (list (format nil "HF_P=~a" translated)
                                                                (format nil "HF_S=~a" input)
                                                                (format nil "HF_F=~{~(~a~)~}" flags))
                                                          (sb-ext:posix-environ))))))
     (cond ((string= out "none") :none)
           ((find #\Space out)
            (let ((words (loop with start = 0
                               for sp = (position #\Space out :start start)
                               collect (subseq out start sp)
                               while sp do (setf start (1+ sp)))))
              (list (parse-integer (first words)) (parse-integer (second words))
                    (loop for (a b) on (cddr words) by #'cddr
                          collect (and (string/= a "-") (cons (parse-integer a) (parse-integer b)))))))
           (t nil)))))

(defun first-match (observation zone)
  "The first match in a COMPARE observation — (start end groups), or
   (start end) for a capture ZONE — or :NONE."
  (declare (ignore zone))
  (let ((matches (second observation)))
    (if matches (first matches) :none)))

(defun adjudicate (pattern input flags seen)
  "Which side perl takes on an :ORACLE finding: :CL-PPCRE-BUG when perl
   agrees with heddle, :HEDDLE-DIFFERS when perl agrees with cl-ppcre,
   :UNDECIDED otherwise."
  (let* ((zone (ignore-errors (capture-zone-p pattern flags)))
         (perl (let ((p (perl-first-match pattern input flags)))
                 ;; a capture zone's groups are not compared, so not Perl's
                 (if (and zone (consp p)) (subseq p 0 2) p)))
         (heddle (first-match (cdr (find :ppcre seen :key #'car :test-not #'eq)) zone))
         (oracle (first-match (cdr (assoc :ppcre seen)) zone)))
    (cond ((null perl) :undecided)
          ((and (equal perl heddle) (not (equal perl oracle))) :cl-ppcre-bug)
          ((and (equal perl oracle) (not (equal perl heddle))) :heddle-differs)
          (t :undecided))))

;;; -------------------------------------------------------------------
;;; The run
;;; -------------------------------------------------------------------

(defun random-flags ()
  (remove nil (list (and (chance 6) :i) (and (chance 5) :m) (and (chance 6) :s))))

(defun canary-p ()
  "The fuzzer can see a difference: each known dialect difference below
   must be reported by COMPARE as :ORACLE. A run whose canary is silent
   proves nothing. `\\w` on `_`: XPath's `_` is punctuation, Perl's a word
   character. `(a)?\\1b` on `b`: XPath's back-reference to a group that
   captured nothing matches the zero-length string (F&O 3.1 §5.6.1.4),
   Perl's fails — and cl-ppcre, the oracle, is Perl's."
  (and (eq (compare "\\w" "_" nil) :oracle)
       (eq (compare "(a)?\\1b" "b" nil) :oracle)))

(defun run (&key (seed 1) (count 1000) (inputs 6) (report 10) (verbose t) (depth 5))
  "COUNT random patterns, INPUTS inputs each. Returns (values findings
   stats); prints up to REPORT shrunk findings, distinct by shrunk pattern."
  (unless (canary-p)
    (error "heddle-fuzz: the canary is silent — COMPARE cannot see a known difference"))
  (let ((*rs* (sb-ext:seed-random-state seed)) (*depth* depth)
        (findings '()) (seen-patterns (make-hash-table :test 'equal))
        (cases 0) (internal 0) (oracle 0))
    (dotimes (k count)
      (let* ((tree (generate-pattern))
             (flags (random-flags))
             (pattern (pattern-string tree)))
        (dotimes (q inputs)
          (let ((input (generate-input flags)))
            (incf cases)
            (let ((verdict (compare pattern input flags)))
              (when verdict
                (if (eq verdict :internal) (incf internal) (incf oracle))
                (multiple-value-bind (small-tree small-input small-flags) (shrink tree input flags verdict)
                  (let ((small (pattern-string small-tree)))
                    (unless (gethash (list verdict small small-flags) seen-patterns)
                      (setf (gethash (list verdict small small-flags) seen-patterns) t)
                      (let ((seen (nth-value 1 (compare small small-input small-flags))))
                        (push (list verdict small small-input small-flags seen
                                    (and (eq verdict :oracle)
                                         (adjudicate small small-input small-flags seen)))
                              findings)))))
                (return)))))))
    (setf findings (sort (nreverse findings) #'string< :key (lambda (f) (symbol-name (first f)))))
    (when verbose
      (format t "~&heddle-fuzz seed ~d: ~d cases, ~d internal, ~d oracle; ~d distinct after shrinking ~
                 (~d cl-ppcre bugs by perl's reading)~%"
              seed cases internal oracle (length findings)
              (count :cl-ppcre-bug findings :key #'sixth))
      (loop for (verdict pattern input flags seen perl) in findings
            repeat report
            do (format t "~&~%~a~@[ (perl: ~(~a~))~]  ~s on ~s~@[ flags ~{~(~a~)~}~]~%"
                       verdict perl pattern input flags)
               (loop for (engine . answer) in seen
                     do (format t "    ~13a ~s~%" engine answer))))
    (values findings (list :cases cases :internal internal :oracle oracle))))

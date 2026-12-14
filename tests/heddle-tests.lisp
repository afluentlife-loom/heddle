;;;; heddle-tests.lisp — heddle's own test suite.
;;;;
;;;;   (asdf:test-system "heddle")
;;;;
;;;; No framework: CHECK counts, RUN reports and answers T when all passed.
;;;; The XPath conformance suites heddle is measured against (W3C QT3 and
;;;; XSLT 3.0 regex sets, via cl-xml-vocabularies) live with the engine that
;;;; runs them; this file is what the library alone can say about itself.

(defpackage #:heddle-tests
  (:use #:cl)
  ;; what the tests ask of their implementation beyond the standard (a
  ;; seeded random state, a timeout, bytes consed, octets, encapsulation)
  ;; is heddle's host layer's, as src/'s is (docs/host-layer.md, "The tests")
  (:local-nicknames (#:host #:heddle/host))
  (:export #:run))

(in-package #:heddle-tests)

(defvar *pass* 0)
(defvar *fail* 0)

(defun check (name expected actual)
  (if (equalp expected actual)
      (incf *pass*)
      (progn (incf *fail*)
             (format t "~&  FAIL ~a~%    expected ~s~%    got      ~s~%" name expected actual))))

(defun compiled (pattern &rest flags &key (backend :auto) &allow-other-keys)
  (let ((heddle:*regex-backend* backend))
    (heddle:clear-regex-cache)
    (apply #'heddle:compile-xpath-regex pattern
           (loop for (k v) on flags by #'cddr unless (eq k :backend) append (list k v)))))

(defun matches (pattern input &rest flags)
  (and (heddle:xpath-regex-match-p (apply #'compiled pattern flags) input) t))

(defun refused-p (pattern)
  (handler-case (progn (compiled pattern) nil) (error () t)))

(defun matches-or-refusal (pattern input &rest flags)
  "MATCHES, but a refused pattern is a value — a FAIL line, not an abort."
  (handler-case (apply #'matches pattern input flags)
    (error (e) (list :refused (princ-to-string e)))))

(defun answer (cr s)
  "Everything a compiled pattern says about S: match-p, the first match's
   span and groups, and every match's span."
  (let ((m (heddle:xpath-regex-scan cr s)))
    (list (heddle:xpath-regex-match-p cr s)
          (and m (list (heddle:match-result-start m) (heddle:match-result-end m)
                       (coerce (heddle:match-result-groups m) 'list)))
          (mapcar (lambda (r) (list (heddle:match-result-start r) (heddle:match-result-end r)))
                  (heddle:xpath-regex-scan-all cr s)))))

(defun test-core ()
  ;; the dependency-free core: an s-expression pattern compiles, scans,
  ;; lexes and binds by name
  (let* ((c (heddle:compile-sexp-regex '(:sequence (:named-register cl-user::y (:greedy-repetition 4 4 :digit-class))
                                          "-" (:named-register cl-user::m (:greedy-repetition 2 2 :digit-class)))))
         (m (heddle:xpath-regex-scan c "on 2026-09")))
    (check "core: a named capture by symbol" '(3 . 7) (heddle:match-capture m 'cl-user::y))
    (check "core: the lexer door takes the token at the start" '(t 7 nil)
           (multiple-value-list (heddle:lex-token c "2026-09x" :captures nil)))
    (check "core: with-captures binds by name" "ab"
           (heddle:with-captures (cl-user::m) ('(:named-register cl-user::m "ab") "xab") cl-user::m))))

(defun test-dialect ()
  (check "unanchored search" t (matches "b" "abc"))
  (check "^ anchors at the start" nil (matches "^b" "abc"))
  (check ". excludes CR without s" nil (matches "^a.$" (format nil "a~c" #\Return)))
  (check ". is anything under s" t (matches "a.b" (format nil "a~%b") :single-line t))
  (check "i: a literal and its case variant" t (matches "z" "Z" :case-insensitive t))
  (check "i: \\p{Lu} is unaffected" nil (matches "^\\p{Lu}$" "a" :case-insensitive t))
  (check "i: a back-reference is case-blind" t (matches "^([md])[aeiou]\\1$" "Mum" :case-insensitive t))
  (check "m: ^ after a newline" t (matches "^y$" (format nil "x~%y") :multiline t))
  (check "x: white space is removed" t (matches "hello world" "helloworld" :extended t))
  (check "x: `#' is NOT a comment" nil (matches "a#b" "ab" :extended t))
  (check "x: white space in a class is kept" t (matches "hello[ ]world" "hello world" :extended t))
  (check "q: every character literal" '(t nil) (list (matches "a.b" "xa.by" :quote t) (matches "a.b" "acb" :quote t)))
  (check "\\i\\c: XML name characters" '(t nil) (list (matches "^\\i\\c*$" "_a-1") (matches "^\\i$" "1")))
  (check "class subtraction" '(t nil) (list (matches "^[a-z-[aeiou]]+$" "bcd") (matches "^[a-z-[aeiou]]$" "e")))
  (check "\\s is not form feed" nil (matches "\\s" (string (code-char 12))))
  (check "a block escape" t (matches "^\\p{IsBasicLatin}+$" "abc"))
  (check "a hyphenated block escape" t (matches "^\\p{IsLatin-1Supplement}$" "é"))
  (dolist (p '("\\x41" "[[:alpha:]]" "(?i)a" "a{2,1}" "[b-a]" "\\1(a)" "(a\\1)" "a[]b" "a**"))
    (check (format nil "refused: ~a" p) t (refused-p p)))
  ;; and what 4.0 added is refused where the dialect is 3.x (TEST-REGEX40-…)
  (dolist (p '("\\b" "(?=a)"))
    (check (format nil "refused under 3.0: ~a" p) t
           (let ((heddle:*regex-dialect* :xpath-3.0)) (refused-p p))))
  ;; a multi-digit back-reference takes its digits while group NN has
  ;; OPENED, then must name a CLOSED group (F&O 3.1 §5.6.1.4) — QT3
  ;; fn-matches-37/38 and fn-matchesErr-5 each write \NN inside group NN
  (dolist (p '("(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)(k\\11)" "(a)(b)(c)(d)(e)(f)(g)(h)(i)(j\\10)"
               "(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)(k)(l)((m)(n)(o)(p)(q)\\13)$"))
    (check (format nil "refused: \\NN inside group NN: ~a" p) t (refused-p p)))
  (check "\\11 naming a closed group 11" t (matches-or-refusal "^(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)(k)\\11$" "abcdefghijkk"))
  (check "\\10 naming a closed group 10" t (matches-or-refusal "^(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)\\10$" "abcdefghijj"))
  (check "\\11 with one group is \\1 then 1" t (matches-or-refusal "^(a)\\11$" "aa1"))
  (check "\\12 inside open group 1 names the closed group 12" t
         (matches-or-refusal "^((a)(b)(c)(d)(e)(f)(g)(h)(i)(j)(k)(l)\\12)$" "abcdefghijklk"))
  ;; a block name is 'Is' [a-zA-Z0-9#x2D]+ — no white space (QT3 K2-MatchesFunc-7)
  (dolist (p '("\\p{ IsBasicLatin}+" "\\P{IsBasic Latin}" "[\\p{L }]"))
    (check (format nil "refused: white space in a property name: ~a" p) t (refused-p p)))
  (check "x: white space in \\p{…} outside a class is removed first" t
         (matches-or-refusal "^\\p{ IsBasicLatin}+$" "abc" :extended t))
  (let ((c (compiled "(a)(b)")))
    (check "replace with $2$1" "xbay" (heddle:xpath-regex-replace-all c "xaby" "$2$1"))
    (check "a $N naming no group is empty" "x##y" (heddle:xpath-regex-replace-all c "xaby" "#$5#")))
  (check "split" '("a" "b" "c") (heddle:xpath-regex-split (compiled ",") "a,b,c")))

(defun test-property-names ()
  "\\p{…} names a general category or `Is' and a block (XSD Part 2 Appendix
   F's IsCategory and IsBlock), and nothing else: not a script, `\\p{Latin}'
   or `\\p{IsLatin}', and not a binary property, `\\p{Alphabetic}'. Until
   2026-10-16 any name cl-unicode answered was taken."
  (check "property names: categories and blocks, heddle's table's or cl-unicode's"
         '(nil nil nil nil nil nil nil)
         (mapcar #'refused-p '("\\p{Lu}" "\\P{N}" "\\p{IsBasicLatin}" "\\p{IsLatin-1Supplement}"
                               "\\p{IsEmoticons}" "\\p{IsGreekandCoptic}" "\\P{IsCombiningMarksforSymbols}")))
  (check "property names: no script, no binary property, no block without its Is"
         '(t t t t t t t)
         (mapcar #'refused-p '("\\p{IsLatin}" "\\p{Latin}" "\\p{Alphabetic}" "\\p{IsAlphabetic}"
                               "\\p{ASCII}" "\\p{Greek}" "\\p{Emoticons}")))
  (check "property names: a block cl-unicode knows is its range, and only it"
         '(t nil t)
         (list (matches "^\\p{IsEmoticons}$" (string (code-char #x1F600)))
               (matches "^\\p{IsEmoticons}$" "a")
               (matches "^\\P{IsEmoticons}$" "a"))))

(defun test-routing ()
  (flet ((route (p &rest keys) (multiple-value-list (apply #'heddle:regex-routing-info p keys))))
    (check "a grouped pattern is linear time" '(:thompson :linear-time) (route "^(a)(b)$"))
    (check "a back-reference goes to the backtracker" '(:native :backreferences) (route "(a)\\1"))
    (check "a capture zone goes to :thompson with exact captures" '(:thompson :capture-zone)
           (let ((heddle:*bounded-capture-zones* t)) (route "(a*)+")))
    (check "… or to the backtracker without the bounded one" '(:native :capture-zone)
           (let ((heddle:*bounded-capture-zones* nil)) (route "(a*)+")))
    ;; routing by USE (2026-10-01): a caller that reads no capture cannot
    ;; see the zone's implementation-dependent values
    (check "… unless the caller reads no captures" '(:thompson :linear-time) (route "(a*)+" :captures nil))
    (check "a back-reference reads its capture whatever the caller does"
           '(:native :backreferences) (route "(a)\\1" :captures nil)))
  ;; the case that motivated it: exponential on the backtracker, linear on
  ;; :thompson — and the promise must not change WHERE the match falls
  (let* ((p "^((?:b?|(?:d{0,2}a*)*)+(?:(?:d*|c)*|a?)c*)+b*c")
         (spans (heddle:compile-xpath-regex p :captures nil))
         (t0 (get-internal-real-time))
         (hit (heddle:xpath-regex-match-p spans "acadaadacadaad")))
    (check "a capture-zone pattern matched without captures takes linear time"
           '(t t) (list hit (< (- (get-internal-real-time) t0) internal-time-units-per-second)))
    (check "… and finds the match where the capturing compile does"
           '(0 2) (let ((m (heddle:xpath-regex-scan spans "acadaa")))
                    (list (heddle:match-result-start m) (heddle:match-result-end m))))
    (check "the two compiles are different objects (the promise is in the cache key)"
           t (not (eq spans (heddle:compile-xpath-regex p))))))

(defun test-delegation ()
  (labels ((pair (p) (list (let ((heddle:*delegate-subexpressions* t)) (compiled p :backend :native))
                           (let ((heddle:*delegate-subexpressions* nil)) (compiled p :backend :native))))
           (agree-p (p inputs)
             (destructuring-bind (on off) (pair p)
               (every (lambda (s) (equalp (answer on s) (answer off s))) inputs))))
    ;; a group some back-reference names must stay open to backtracking:
    ;; delegating it would keep only the first alternative
    ;; a delegated run keeps the pattern's multiline flag: its `^` and `$`
    ;; are line anchors (found by the cross-engine fuzzer, 2026-10-09)
    (flet ((agree-m-p (p s)
             (equalp (answer (let ((heddle:*delegate-subexpressions* t)) (compiled p :backend :native :multiline t)) s)
                     (answer (let ((heddle:*delegate-subexpressions* nil)) (compiled p :backend :native :multiline t)) s))))
      (dolist (row (list (list "(a)\\1|[a-c]$" (format nil "c~%"))
                         (list "^a|(c)\\1" (format nil "~%a"))
                         (list "(^)[^a]|a($)(c)\\3" (format nil "~%."))))
        (check (format nil "m: a delegated run's line anchors: ~a" (first row)) t
               (apply #'agree-m-p row))))
    (dolist (p '("(?:(a)|(a))\\2" "(?:(ab)|(ab))\\2\\2" "(?:x(a)|x(a))\\2" "(?:(a)|b(a))\\2x?"))
      (check (format nil "delegation keeps the backtracker's answer: ~a" p) t
             (agree-p p '("aa" "aba" "abababab" "xaa" "ab" ""))))
    (let ((state (host:seed-random-state 7)) (bad 0))
      (flet ((pick (l) (nth (random (length l) state) l)))
        (dotimes (i 300)
          (let ((p (format nil "(~a)~a~a\\1~a" (pick '("a" "." "[ab]" "a|b")) (pick '("" "a{2}" "(?:ab)" "b?"))
                           (pick '("" "(?:a|b)+" "a*" "(b)")) (pick '("" "a" "(?:ab)*" "b+$" "[ab]{3}")))))
            (unless (agree-p p (loop repeat 5 collect (coerce (loop repeat (random 9 state) collect (pick '(#\a #\b))) 'string)))
              (incf bad)))))
      (check "delegation agrees with the backtracker, 300 seeded patterns" 0 bad))
    ;; the point of delegation: a catastrophic run in a back-reference
    ;; pattern stays linear
    (let ((cr (let ((heddle:*delegate-subexpressions* t)) (compiled "^(x)\\1(?:a+)+$" :backend :native)))
          (s (concatenate 'string "xx" (make-string 40 :initial-element #\a) "y"))
          (t0 (get-internal-real-time)))
      (check "a catastrophic tail stays linear when delegated (< 0.5 s)" t
             (handler-case (host:with-timeout 3
                             (heddle:xpath-regex-match-p cr s)
                             (< (- (get-internal-real-time) t0) (* 0.5 internal-time-units-per-second)))
               (host:timeout () nil))))))

(defun test-engines-agree ()
  (let ((bad '()))
    (dolist (p '("^(\\d{4})-(\\d{2})$" "a(b|c)*d" "[^a-c]+" "(?:ab)+?c" "\\p{L}+"))
      (dolist (s '("2026-09" "abcbd" "xyz" "ababc" "héllo wörld"))
        (unless (equalp (answer (compiled p :backend :native) s) (answer (compiled p :backend :thompson) s))
          (push (list p s) bad))))
    (check ":native and :thompson agree" '() bad)))

(defun test-tagged-wide ()
  ;; a tagged alternation of more tags than a fixnum has bits: every tag
  ;; mask is one bit PER TAG, and a fixnum-typed mask refused the 63rd with
  ;; a TYPE-ERROR (2026-09-28). Both span paths, DFA and NFA, must agree.
  (flet ((key (i) (format nil "k~3,'0d" i))
         (try (thunk) (handler-case (funcall thunk) (error (e) (list :error (type-of e))))))
    (let* ((n 100)
           (whole (heddle:compile-tagged-alternation
                   (loop for i below n collect (cons i (format nil "^~a$" (key i))))))
           (prefix (heddle:compile-tagged-alternation
                    (loop for i below n collect (cons i (key i))))))
      (dolist (dfa '(t nil))
        (let ((heddle:*dfa-enabled* dfa)
              (path (if dfa "DFA" "NFA")))
          (check (format nil "tagged ~a: every one of ~d tags answers its own" path n)
                 (loop for i below n collect i)
                 (try (lambda () (loop for i below n collect (heddle:match-tagged whole (key i))))))
          (check (format nil "tagged ~a: all-of, past bit 63" path) '(97)
                 (try (lambda () (heddle:match-tagged-all whole "k097"))))
          (check (format nil "tagged ~a: a miss is NIL" path) nil
                 (try (lambda () (heddle:match-tagged whole "k100"))))
          (check (format nil "tagged ~a: lex-token takes the tag past bit 63" path) '(97 4 nil)
                 (try (lambda () (multiple-value-list
                                  (heddle:lex-token prefix "k097rest" :captures nil)))))
          (check (format nil "tagged ~a: live tags after a prefix span bit 63" path)
                 (loop for i from 60 below 70 collect i)
                 (try (lambda ()
                        (let ((s (heddle:make-regex-stepper prefix)))
                          (map nil (lambda (c) (heddle:stepper-feed s c)) "k06")
                          (heddle:stepper-live-tags s))))))))))

(defun test-literal-trie ()
  ;; the literal trie answers exactly what the state-set program answers:
  ;; random alternations over a small alphabet (so literals collide, share
  ;; prefixes and repeat), every anchor kind, escapes, and non-literal
  ;; patterns for the residual machine; match-tagged, match-tagged-all and
  ;; lex-token at every start and a short end, DFA on and off
  (let ((rs (host:seed-random-state 7)) (checks 0) (differ 0) (first-diff nil)
        (heddle:*literal-trie-min-nodes* 0))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (word (alpha lo hi)
               (let ((s (make-string (+ lo (random (1+ (- hi lo)) rs)))))
                 (dotimes (i (length s) s) (setf (char s i) (pick alpha)))))
             (escape (w)
               (with-output-to-string (o)
                 (loop for c across w
                       do (if (find c ".-") (format o "\\~c" c) (write-char c o)))))
             (pattern ()
               (case (random 10 rs)
                 ((0 1 2 3 4 5)
                  (let ((w (escape (word "ab.-" 1 4))))
                    (case (random 4 rs)
                      (0 w) (1 (format nil "^~a" w)) (2 (format nil "~a$" w))
                      (3 (format nil "^~a$" w)))))
                 (6 (format nil "~a+" (word "ab" 1 2)))
                 (7 (format nil "[ab]~a" (word "ab" 0 2)))
                 (8 (format nil "(~a)~a" (word "ab" 1 2) (word "ab" 0 2)))
                 (9 (format nil "^~a(a|b)*$" (word "ab" 0 2)))))
             (answers (m s)
               (list (heddle:match-tagged m s) (heddle:match-tagged-all m s)
                     (loop for start from 0 to (length s)
                           collect (multiple-value-list (heddle:lex-token m s :start start)))
                     (multiple-value-list
                      (heddle:lex-token m s :end (max 0 (1- (length s))))))))
      (dotimes (k 400)
        (let* ((pairs (loop for i below (1+ (random 12 rs))
                            collect (cons (intern (format nil "T~d" i) :keyword) (pattern))))
               (m (handler-case (heddle:compile-tagged-alternation pairs) (error () nil))))
          (when m
            (dotimes (q 8)
              (let ((s (word "ab.-x" 0 6)))
                (dolist (dfa '(t nil))
                  (let* ((heddle:*dfa-enabled* dfa)
                         (trie (let ((heddle:*literal-trie-enabled* t)) (answers m s)))
                         (plain (let ((heddle:*literal-trie-enabled* nil)) (answers m s))))
                    (incf checks)
                    (unless (equalp trie plain)
                      (incf differ)
                      (unless first-diff (setf first-diff (list pairs s trie plain))))))))))))
    (check (format nil "literal trie = state-set program over ~d comparisons" checks)
           nil first-diff)
    (check "the trie differential ran" t (> checks 5000))))

;;; literal prefilters (prefilter.lisp)
;;;
;;; Each feature's tests bind its own flag on: a control run with the flag
;;; NIL globally then exercises everything else, not these.

(defun prefilter-of (pattern &rest flags)
  "What the prefilter extracted from PATTERN: (:prefix \"…\"), (:chars
   \"…\") or NIL."
  (let ((pf (heddle::compiled-thompson-regex-prefilter
             (apply #'compiled pattern :backend :thompson flags))))
    (and pf
         (append (and (heddle::pf-prefix pf) (list :prefix (heddle::pf-prefix pf)))
                 (and (heddle::pf-chars pf) (list :chars (heddle::pf-chars pf)))
                 (and (heddle::pf-inner pf)
                      (list :inner (heddle::pf-inner pf) (heddle::pf-inner-min pf) (heddle::pf-inner-max pf)))))))

(defun test-literal-prefilter ()
  (let ((heddle:*literal-prefilter-enabled* t) (heddle:*inner-literal-prefilter-enabled* t))
    (%test-literal-prefilter)))

(defun %test-literal-prefilter ()
  (dolist (row '(("foo\\d+" (:prefix "foo"))
                 ("(foo)(bar)?" (:prefix "foo"))
                 ("a{3}b" (:prefix "aaab"))
                 ("(?:abc|abd)x" (:prefix "ab" :inner "x" 3 3))
                 ("cat|dog" (:chars "cd"))
                 ("x?y" (:chars "xy" :inner "y" 0 1))
                 ("[0-9]+px" (:chars "0123456789" :inner "px" 1 nil))
                 ("$|a" nil)                    ; nullable: matches everywhere
                 ("a*" nil)
                 ("^foo" nil)                   ; anchored: one position anyway
                 ("\\w+@" (:inner "@" 1 nil))   ; too many first characters; "@" inside
                 ("[^a]b" (:inner "b" 1 1))
                 ("[a-z]q" (:inner "q" 1 1))      ; 26 > the set's limit
                 ("\\w+@example\\.com" (:inner "@example.com" 1 nil))
                 ("[a-z]{1,8}=\\d+;" (:inner "=" 1 8))
                 ("\\d+px" (:inner "px" 1 nil))    ; \\d is Unicode: no small first set
                 ("(a)b" (:prefix "ab"))           ; inside the prefix: no inner
                 ("\\w*" nil)))
    (destructuring-bind (p expected) row
      (check (format nil "prefilter of ~a" p) expected (prefilter-of p))))
  (check "no prefilter under case-insensitivity" nil (prefilter-of "foo" :case-insensitive t))
  (check "no prefilter when disabled" nil
         (let ((heddle:*literal-prefilter-enabled* nil)) (prefilter-of "foo")))
  (check "m: `^` is a line start, transparent to the prefix" '(:prefix "ab")
         (prefilter-of "^ab" :multiline t))
  (check "m: a match after a newline is still found" '(t t)
         (list (matches "^ab" (format nil "x~%ab") :multiline t :backend :native)
               (matches "^ab" (format nil "x~%ab") :multiline t :backend :thompson)))
  (check "the s-expression front end: a word boundary is transparent" '(8 . 11)
         (let ((m (heddle:xpath-regex-scan
                   (heddle:compile-sexp-regex '(:sequence :word-boundary "foo")) "xfoofoo foo")))
           (cons (heddle:match-result-start m) (heddle:match-result-end m))))
  ;; the differential: every answer the same with the prefilter on and off,
  ;; on both engines, over random patterns built to give prefixes, sets and
  ;; neither, and random inputs over the same small alphabet
  (let ((rs (host:seed-random-state 11)) (checks 0) (first-diff nil))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (atom* ()
               (pick '("a" "b" "c" "ab" "[ab]" "[a-c]" "." "\\d" "(a)" "(?:bc)" "(a|b)" "a?" "b*" "c+"
                       "a{2}" "(?:ab){1,2}" "$" "^" "\\w+" ".*" "[^c]{1,3}" "bca" "(?:b|bc)x?")))
             (pattern ()
               (let ((p (apply #'concatenate 'string (loop repeat (1+ (random 4 rs)) collect (atom*)))))
                 (if (zerop (random 3 rs))
                     (format nil "~a|~a" p (apply #'concatenate 'string
                                                  (loop repeat (1+ (random 3 rs)) collect (atom*))))
                     p)))
             (input ()
               (coerce (loop repeat (random 12 rs) collect (pick "abcab1
")) 'string)))
      (dotimes (k 300)
        (let ((p (pattern)) (multiline (zerop (random 4 rs))))
          (dolist (backend '(:native :thompson))
            (let ((on (let ((heddle:*literal-prefilter-enabled* t))
                        (compiled p :backend backend :multiline multiline)))
                  (off (let ((heddle:*literal-prefilter-enabled* nil))
                         (compiled p :backend backend :multiline multiline))))
              (dotimes (q 6)
                (let ((s (input)))
                  (incf checks)
                  (unless (or first-diff (equalp (answer on s) (answer off s)))
                    (setf first-diff (list p backend multiline s (answer on s) (answer off s)))))))))))
    (check (format nil "prefilter on = off over ~d comparisons" checks) nil first-diff)))

;;; one-pass captures (onepass.lisp)

(defun onepass-answered-p (cr)
  "True when CR's last grouped anchored run was answered by the one-pass
   engine: its cache exists and no input has turned it off."
  (and (heddle::compiled-thompson-regex-onepass cr)
       (not (heddle::compiled-thompson-regex-onepass-off cr))))

(defun test-onepass ()
  ;; warm from the first match: the inputs here are too short to earn it
  (let ((heddle:*onepass-enabled* t) (heddle:*dfa-warm-work* 0))
    (%test-onepass)))

(defun %test-onepass ()
  (let ((cr (compiled "^(\\d{4})-(\\d{2})(?:-(\\d{2}))?$" :backend :thompson)))
    (check "one-pass: a date's groups" '(0 10 #(nil (0 . 4) (5 . 7) (8 . 10)))
           (let ((m (heddle:xpath-regex-scan cr "2026-10-09")))
             (list (heddle:match-result-start m) (heddle:match-result-end m)
                   (heddle:match-result-groups m))))
    (check "one-pass: it answered" t (onepass-answered-p cr))
    (check "one-pass: an optional group left unset" #(nil (0 . 4) (5 . 7) nil)
           (heddle:match-result-groups (heddle:xpath-regex-scan cr "2026-10")))
    (check "one-pass: a miss" nil (heddle:xpath-regex-scan cr "2026-1")))
  (let ((cr (compiled "^(a|ab)(c|bcd)(d*)$" :backend :thompson)))
    (check "not one-pass: the Pike VM answers" '(0 4)
           (let ((m (heddle:xpath-regex-scan cr "abcd")))
             (list (heddle:match-result-start m) (heddle:match-result-end m))))
    ;; ambiguous on every input: off once the sample is in
    (dotimes (i 16) (heddle:xpath-regex-scan cr "abcd"))
    (check "not one-pass: and one-pass is off for the regex" t
           (heddle::compiled-thompson-regex-onepass-off cr)))
  ;; a rare fallback does not cost a regex one-pass: the second word is
  ;; ambiguous only when it starts with a digit
  (let ((cr (compiled "^(\\w+)\\s(\\w+|\\d+)$" :backend :thompson)))
    (dotimes (i 20) (heddle:xpath-regex-scan cr "alpha bravo"))
    (check "one-pass: a rare fallback is answered right" #(nil (0 . 5) (6 . 8))
           (heddle:match-result-groups (heddle:xpath-regex-scan cr "alpha 42")))
    (check "one-pass: and does not turn one-pass off" '(nil 1)
           (list (heddle::compiled-thompson-regex-onepass-off cr)
                 (heddle::compiled-thompson-regex-onepass-fallbacks cr)))
    (dotimes (i 10) (heddle:xpath-regex-scan cr "alpha 42"))
    (check "one-pass: frequent fallbacks do" t (heddle::compiled-thompson-regex-onepass-off cr)))
  ;; the differential: random anchored patterns with groups, one-pass on
  ;; and off; each input gets a fresh compile, so a fallback on one input
  ;; does not turn one-pass off for the next
  (let ((rs (host:seed-random-state 13)) (checks 0) (answered 0) (first-diff nil))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (atom* ()
               (pick '("a" "b" "c" "[ab]" "." "\\d" "(a)" "(b+)" "(a|bc)" "(?:ab)" "a?" "(b)*" "c+"
                       "(a{2})" "(?:(a)|(b))" "(c?)" "(a*)" "$" "((a)b)" "(?:a|b)*?" "(b|)")))
             (pattern ()
               (format nil "^~{~a~}~a" (loop repeat (1+ (random 4 rs)) collect (atom*))
                       (pick '("" "" "$"))))
             (input () (coerce (loop repeat (random 8 rs) collect (pick "aabbc1")) 'string))
             (run (p s on)
               (let* ((heddle:*onepass-enabled* on)
                      (cr (compiled p :backend :thompson)))
                 (values (answer cr s) (and on (onepass-answered-p cr))))))
      (dotimes (k 400)
        (let ((p (pattern)))
          (when (ignore-errors (compiled p :backend :thompson))
            (dotimes (q 6)
              (let ((s (input)))
                (multiple-value-bind (on used) (run p s t)
                  (let ((off (run p s nil)))
                    (incf checks)
                    (when used (incf answered))
                    (unless (or first-diff (equalp on off))
                      (setf first-diff (list p s on off))))))))))
      (check (format nil "one-pass on = off over ~d comparisons" checks) nil first-diff)
      (check (format nil "one-pass answered a fair share (~d of ~d)" answered checks)
             t (> answered (floor checks 4))))))

;;; nested counted repeats (compile-quantifier)

(defun test-nested-repeats ()
  (let ((heddle:*nest-counted-repeats* t) (heddle:*onepass-enabled* t) (heddle:*dfa-warm-work* 0))
    (%test-nested-repeats)))

(defun %test-nested-repeats ()
  (check "nested: [a-z]{2,6} is one-pass now" t
         (let ((cr (compiled "^([a-z0-9._]+)@([a-z0-9]+)\\.([a-z]{2,6})$" :backend :thompson)))
           (heddle:xpath-regex-scan cr "david.hart@example.com")
           (onepass-answered-p cr)))
  (check "nested: the backtracker no longer tries 2^30 paths (< 0.5 s)" t
         (let ((cr (let ((heddle:*delegate-subexpressions* nil)) (compiled "^a{0,30}b" :backend :native)))
               (s (make-string 30 :initial-element #\a))
               (t0 (get-internal-real-time)))
           (handler-case (host:with-timeout 3
                           (heddle:xpath-regex-match-p cr s)
                           (< (- (get-internal-real-time) t0) (* 0.5 internal-time-units-per-second)))
             (host:timeout () nil))))
  ;; the differential: nested and chained compile to the same answers, on
  ;; both engines, groups included; bodies that can match empty, lazy
  ;; repeats, repeats of repeats, and back-references on :native
  (let ((rs (host:seed-random-state 17)) (checks 0) (first-diff nil))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (body () (pick '("a" "b" "[ab]" "(a)" "(a|b)" "(a?)" "(a|)" "(ab|a)" "(?:a|bc)" "(b*)" "(a{1,2})" ".")))
             (counted ()
               (let ((lo (random 3 rs)))
                 (format nil "~a{~d,~d}~a" (body) lo (+ lo (random 4 rs)) (pick '("" "" "?")))))
             (pattern ()
               (format nil "~a~{~a~}~a" (pick '("" "^"))
                       (loop repeat (1+ (random 3 rs)) collect (pick (list (counted) (counted) "b" "(c)" "a*")))
                       (pick '("" "" "$" "c")))))
      (dotimes (k 400)
        (let ((p (pattern)))
          (dolist (backend '(:native :thompson))
            (let ((nested (let ((heddle:*nest-counted-repeats* t))
                            (ignore-errors (compiled p :backend backend))))
                  (chained (let ((heddle:*nest-counted-repeats* nil))
                             (ignore-errors (compiled p :backend backend)))))
              (when (and nested chained)
                (dotimes (q 6)
                  (let ((s (coerce (loop repeat (random 9 rs) collect (pick "aabbc")) 'string)))
                    (incf checks)
                    (unless (or first-diff (equalp (answer nested s) (answer chained s)))
                      (setf first-diff (list p backend s (answer nested s) (answer chained s)))))))))))
      (dotimes (k 150)
        (let ((p (format nil "(~a)~a\\1" (body) (counted))))
          (let ((nested (let ((heddle:*nest-counted-repeats* t)) (ignore-errors (compiled p :backend :native))))
                (chained (let ((heddle:*nest-counted-repeats* nil)) (ignore-errors (compiled p :backend :native)))))
            (when (and nested chained)
              (dotimes (q 6)
                (let ((s (coerce (loop repeat (random 9 rs) collect (pick "aabbc")) 'string)))
                  (incf checks)
                  (unless (or first-diff (equalp (answer nested s) (answer chained s)))
                    (setf first-diff (list p :native s (answer nested s) (answer chained s))))))))))
      (check (format nil "nested = chained over ~d comparisons" checks) nil first-diff))))

;;; the unanchored search on forward and reverse DFAs (search-dfa.lisp)

(defun search-dfa-answered-p (cr)
  "True when CR's searches are on the DFAs: built, and not given up."
  (let ((pair (heddle::compiled-thompson-regex-search cr)))
    (and (consp pair)
         (not (heddle::sd-off (car pair))) (not (heddle::sd-off (cdr pair))))))

(defun test-search-dfa ()
  ;; warm from the first search: these inputs are too short to earn it
  ;; and the literal set off: a|ab is an alternation of literals, which it
  ;; would answer first (simd-literals.lisp)
  (let ((heddle:*search-dfa-enabled* t) (heddle:*dfa-warm-work* 0) (heddle:*literal-set-enabled* nil))
    (%test-search-dfa)))

(defun %test-search-dfa ()
  (let ((cr (compiled "a|ab" :backend :thompson)))
    (check "search DFA: leftmost-first, not longest" '(1 2)
           (let ((m (heddle:xpath-regex-scan cr "xab")))
             (list (heddle:match-result-start m) (heddle:match-result-end m))))
    (check "search DFA: it answered" t (search-dfa-answered-p cr)))
  (check "search DFA: the leftmost start, not the earliest end" '(0 3)
         (let ((m (heddle:xpath-regex-scan (compiled "abc|b" :backend :thompson) "abc")))
           (list (heddle:match-result-start m) (heddle:match-result-end m))))
  (check "search DFA: groups from the run pinned at the start" #(nil (2 . 4) (5 . 7))
         (heddle:match-result-groups
          (heddle:xpath-regex-scan (compiled "(\\d+)-(\\d+)" :backend :thompson) "x 12-34 y")))
  (check "search DFA: `$` is the end, read in reverse as a start" '(t nil)
         (list (matches "b$" "ab" :backend :thompson) (matches "b$" "ba" :backend :thompson)))
  ;; the differential: every answer the same with the DFAs on and off, over
  ;; unanchored patterns built to stress priority (alternations that share
  ;; prefixes, lazy and greedy repeats), empty matches, mid-pattern anchors
  ;; and groups; scan from every start
  (let ((rs (host:seed-random-state 19)) (checks 0) (answered 0) (first-diff nil))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (atom* ()
               (pick '("a" "b" "c" "ab" "[ab]" "." "(a)" "(a|ab)" "(ab|a)" "(?:b|bc)" "a?" "b*" "b*?" "a+?"
                       "(c+)" "a{1,3}" "(a|)" "$" "^" "(?:ab)*" "[^c]" "(b)?")))
             (pattern ()
               (let ((p (format nil "~{~a~}" (loop repeat (1+ (random 3 rs)) collect (atom*)))))
                 (if (zerop (random 3 rs))
                     (format nil "~a|~{~a~}" p (loop repeat (1+ (random 2 rs)) collect (atom*)))
                     p)))
             (spans (cr str)
               (list (answer cr str)
                     (loop for start from 0 to (length str)
                           collect (let ((m (heddle:xpath-regex-scan cr str :start start)))
                                     (and m (list (heddle:match-result-start m) (heddle:match-result-end m)
                                                  (heddle:match-result-groups m))))))))
      (dotimes (k 500)
        (let ((p (pattern)))
          (when (ignore-errors (compiled p :backend :thompson))
            (dotimes (q 6)
              (let* ((str (coerce (loop repeat (random 10 rs) collect (pick "aabbcx")) 'string))
                     (on-cr (let ((heddle:*search-dfa-enabled* t)) (compiled p :backend :thompson)))
                     (on (let ((heddle:*search-dfa-enabled* t)) (spans on-cr str)))
                     (off (let ((heddle:*search-dfa-enabled* nil))
                            (spans (compiled p :backend :thompson) str))))
                (incf checks)
                (when (search-dfa-answered-p on-cr) (incf answered))
                (unless (or first-diff (equalp on off))
                  (setf first-diff (list p str on off))))))))
      (check (format nil "search DFA on = off over ~d comparisons" checks) nil first-diff)
      (check (format nil "the search DFAs answered a fair share (~d of ~d)" answered checks)
             t (> answered (floor checks 2))))))

;;; the bounded backtracker (bounded.lisp)

(defun test-bounded ()
  ;; the backtracker itself: not the cached thread lists, which a pinned run
  ;; that is not one-pass would otherwise be read by first (tracked.lisp)
  (let ((heddle:*bounded-backtracker-enabled* t) (heddle:*bounded-capture-zones* t)
        (heddle:*tracked-enabled* nil))
    (%test-bounded)))

(defun %test-bounded ()
  ;; the motivating case, now with its captures READ: exponential on
  ;; :native, polynomial with :native's own answer here
  (let* ((p "^((?:b?|(?:d{0,2}a*)*)+(?:(?:d*|c)*|a?)c*)+b*c")
         (t0 (get-internal-real-time))
         (m (handler-case (host:with-timeout 5
                            (heddle:xpath-regex-scan (compiled p) "acadaadacadaadc"))
              (host:timeout () :timeout))))
    (check "bounded: a capture zone with its captures read takes polynomial time" t
           (and (heddle::match-result-p m)
                (< (- (get-internal-real-time) t0) internal-time-units-per-second))))
  (check "bounded: (a*)+'s capture is :native's"
         (heddle:match-result-groups (heddle:xpath-regex-scan (compiled "((a*)+)" :backend :native) "aaaa"))
         (heddle:match-result-groups (heddle:xpath-regex-scan (compiled "((a*)+)") "aaaa")))
  ;; the differential that carries the promise: random capture-zone
  ;; patterns, :auto (exact captures) against :native itself, with the
  ;; bounded backtracker on and with it off (:native's executor answers)
  (let ((rs (host:seed-random-state 23)) (checks 0) (zones 0) (first-diff nil))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (atom* ()
               (pick '("(a*)+" "(a|b*)*" "((a)|b)+" "(a?)+" "(?:(b*)c?)*" "(a*b?)*?" "((ab)*)+" "(c|)+"
                       "a" "b" "(c)" "[ab]+" "(a+)" "$" "x?" "(?:a|ab)" "(b{0,2})+")))
             (pattern () (format nil "~{~a~}" (loop repeat (1+ (random 3 rs)) collect (atom*)))))
      (dotimes (k 400)
        (let* ((p (pattern))
               (route (multiple-value-list (heddle:regex-routing-info p))))
          (when (equal route '(:thompson :capture-zone))
            (incf zones)
            (let ((native (compiled p :backend :native)))
              (dolist (bounded '(t nil))
                (let ((auto (let ((heddle:*bounded-backtracker-enabled* bounded)) (compiled p))))
                  (dotimes (q 5)
                    (let ((str (coerce (loop repeat (random 9 rs) collect (pick "aabbcx")) 'string)))
                      (incf checks)
                      (let ((mine (let ((heddle:*bounded-backtracker-enabled* bounded)) (answer auto str)))
                            (theirs (answer native str)))
                        (unless (or first-diff (equalp mine theirs))
                          (setf first-diff (list p bounded str mine theirs))))))))))))
      (check (format nil "bounded: exact captures = :native over ~d comparisons" checks) nil first-diff)
      (check (format nil "bounded: the differential met capture zones (~d)" zones) t (> zones 100))))
  ;; and an ordinary grouped run: bounded on and off agree on :thompson
  (let ((rs (host:seed-random-state 29)) (checks 0) (first-diff nil))
    (labels ((pick (seq) (elt seq (random (length seq) rs))))
      (dotimes (k 300)
        (let ((p (format nil "~a~{~a~}" (pick '("" "^"))
                         (loop repeat (1+ (random 4 rs))
                               collect (pick '("(a|ab)" "(c|bcd)" "(d*)" "(a)" "b+" "(b|bc)?" "[ab]" "(.)" "$"))))))
          (dotimes (q 5)
            (let ((str (coerce (loop repeat (random 10 rs) collect (pick "abcd")) 'string)))
              (incf checks)
              (let ((on (let ((heddle:*bounded-backtracker-enabled* t)) (answer (compiled p :backend :thompson) str)))
                    (off (let ((heddle:*bounded-backtracker-enabled* nil)) (answer (compiled p :backend :thompson) str))))
                (unless (or first-diff (equalp on off))
                  (setf first-diff (list p str on off)))))))))
    (check (format nil "bounded on = off over ~d grouped comparisons" checks) nil first-diff)))

;;; class tests that cost nothing per character (unicode.lisp)

(defun test-class-tests ()
  ;; each test against cl-unicode's HAS-PROPERTY — what every one of them
  ;; called per character before — over every code point
  (flet ((old-word-p (c) (not (or (cl-unicode:has-property c "P") (cl-unicode:has-property c "Z")
                                  (cl-unicode:has-property c "C"))))
         (differ (old new)
           ;; a code point with no character (a surrogate, on CCL) is skipped
           (loop for code from 0 below char-code-limit
                 for c = (code-char code)
                 count (and c (not (eq (and (funcall old c) t) (and (funcall new c) t)))))))
    (check "\\w = [^\\p{P}\\p{Z}\\p{C}] at every code point" 0
           (differ #'old-word-p (heddle::shorthand-test :w)))
    (check "\\d = \\p{Nd} at every code point" 0
           (differ (lambda (c) (cl-unicode:has-property c "Nd")) (heddle::shorthand-test :d)))
    (dolist (name '("L" "Lu" "Nd" "P" "Cn" "Cs" "So"))
      (check (format nil "\\p{~a} = cl-unicode at every code point" name) 0
             (differ (lambda (c) (cl-unicode:has-property c name)) (heddle::char-property-test name nil)))))
  ;; and the point of it: no allocation per character
  (dolist (row (list (list "\\w" (heddle::shorthand-test :w)) (list "\\d" (heddle::shorthand-test :d))
                     (list "\\p{Lu}" (heddle::char-property-test "Lu" nil))
                     (list "\\p{IsGreek}" (heddle::char-property-test "IsGreek" nil))))
    (destructuring-bind (label test) row
      (funcall test #\k) (funcall test (code-char #x4E00))
      (check (format nil "~a conses nothing per character" label) 0
             (let ((b0 (host:get-bytes-consed)))
               (dotimes (i 1000) (funcall test #\k) (funcall test (code-char #x4E00)))
               (- (host:get-bytes-consed) b0))))))

;;; the backtracker's step limit (executor.lisp)

(defun test-step-limit ()
  ;; `^(a|a)*\1b' on forty `a's was the example until plan-0421: the missing
  ;; `b' now answers it (ANCHORED-LITERAL-PRECONDITION) and `(a|a)' is one
  ;; branch (%DISTINCT-BRANCHES), so `(a|aa)', with the `b' present
  (let ((cr (compiled "^(a|aa)*\\1b" :backend :native))
        (s (concatenate 'string (make-string 40 :initial-element #\a) "xb")))
    ;; exponential on :native — Fibonacci(41) ways to split the run — so
    ;; without the limit this hangs; with it, a defined error naming the pattern
    (check "step limit: an exponential search raises, naming the pattern" "^(a|aa)*\\1b"
           (handler-case (host:with-timeout 10
                           (let ((heddle:*backtrack-step-limit* 1000000))
                             (heddle:xpath-regex-match-p cr s)
                             :no-error))
             (heddle:regex-backtrack-limit-exceeded (e) (heddle:regex-backtrack-limit-pattern e))
             (host:timeout () :hung)))
    (check "step limit: a search that fits answers as before" t
           (let ((heddle:*backtrack-step-limit* 1000))
             (heddle:xpath-regex-match-p cr "aab"))))
  ;; the budget is per MATCH: scan-all over many matches is not penalised
  ;; for its length, though its total steps pass the limit many times over
  (let ((cr (compiled "(a)\\1" :backend :native))
        (s (with-output-to-string (o) (dotimes (i 2000) (write-string "aa." o)))))
    (check "step limit: scan-all renews the budget for each match" 2000
           (let ((heddle:*backtrack-step-limit* 200))
             (length (heddle:xpath-regex-scan-all cr s)))))
  (check "step limit: NIL is no limit" t
         (let ((heddle:*backtrack-step-limit* nil))
           (heddle:xpath-regex-match-p (compiled "^(a|a)*\\1b" :backend :native) "aaaab"))))

(defun test-anchored-precondition ()
  ;; an anchored :native pattern refuses an input without its required
  ;; literal before it backtracks (ANCHORED-LITERAL-PRECONDITION):
  ;; plan-0410's patho-backref-alt cell, under a step limit it once passed
  (let ((a40 (make-string 40 :initial-element #\a)))
    (dolist (backend '(:auto :native))
      (check (format nil "precondition, ~(~a~): ^(a|a)*\\1b on forty a's, false within 100,000 steps" backend)
             nil (let ((heddle:*backtrack-step-limit* 100000))
                   (handler-case (matches "^(a|a)*\\1b" a40 :backend backend)
                     (heddle:regex-backtrack-limit-exceeded () :limit))))
      ;; `(a|aa)' is exponential whatever %DISTINCT-BRANCHES does, so only
      ;; the precondition answers this one (plan-0421 S3: the cell above is
      ;; answered by the collapse too, and did not see the precondition go)
      (check (format nil "precondition, ~(~a~): ^(a|aa)*\\1b on forty a's, false within 100,000 steps" backend)
             nil (let ((heddle:*backtrack-step-limit* 100000))
                   (handler-case (matches "^(a|aa)*\\1b" a40 :backend backend)
                     (heddle:regex-backtrack-limit-exceeded () :limit))))))
  (check "precondition: the literal present, the answer the pattern's" '(t nil t nil)
         (list (matches "^(a|a)*\\1b" "aab" :backend :native)
               (matches "^(a|a)*\\1b" "aaxb" :backend :native)
               (matches "^a.*b" "axxb" :backend :native)
               (matches "^a.*b" "axx" :backend :native)))
  (check "precondition: the literal past where the pattern can reach it" '(t nil)
         (list (matches "^(a)\\1.b" "aaxb" :backend :native)
               (matches "^(a)\\1.b" "aaxxb" :backend :native)))
  (check "precondition: none under case-insensitivity, answers as before" t
         (matches "^(a)\\1B" "aab" :case-insensitive t :backend :native)))

(defun test-distinct-branches ()
  ;; an alternative that is a single character an earlier one already is
  ;; is compiled once (%DISTINCT-BRANCHES): plan-0410's
  ;; patho-backref-alt-xb cell, the required `b' present, under a step limit
  ;; it once passed many times over
  (let ((a40xb (concatenate 'string (make-string 40 :initial-element #\a) "xb")))
    (dolist (backend '(:auto :native))
      (check (format nil "distinct branches, ~(~a~): ^(a|a)*\\1b on forty a's then xb, false within 100,000 steps" backend)
             nil (let ((heddle:*backtrack-step-limit* 100000))
                   (handler-case (matches "^(a|a)*\\1b" a40xb :backend backend)
                     (heddle:regex-backtrack-limit-exceeded () :limit))))))
  (flet ((first-match (pattern input backend)
           (let ((m (heddle:xpath-regex-scan (compiled pattern :backend backend) input)))
             (and m (list (heddle:match-result-start m) (heddle:match-result-end m)
                          (coerce (subseq (heddle:match-result-groups m) 1) 'list))))))
    (check "distinct branches: ^(a|a)*\\1b on aab, the match and group as before"
           '(0 3 ((0 . 1))) (first-match "^(a|a)*\\1b" "aab" :native))
    (dolist (backend '(:native :thompson))
      (check (format nil "distinct branches, ~(~a~): (a|b|a|c)+ keeps every distinct branch" backend)
             '(0 4 ((3 . 4))) (first-match "(a|b|a|c)+" "abcax" backend))
      (check (format nil "distinct branches, ~(~a~): (a|a) is still one group" backend)
             '(1 2 ((1 . 2))) (first-match "(a|a)" "ba" backend)))))

;;; a back-reference to a group that captured nothing (F&O 3.1 §5.6.1.4)

(defun test-backref-unset ()
  ;; XPath's rule: the zero-length string, where Perl's fails. QT3 perl-tests
  ;; p294 and p295 (`changed MHK: was n'); regexml and Saxon agree
  ;; (cl-xml-vocabularies plan-0410, plan-0421)
  (dolist (dialect '(:xpath-3.0 :maximal))
    (let ((heddle:*regex-dialect* dialect))
      (dolist (backend '(:auto :native))
        (flet ((m (pattern input) (matches pattern input :backend backend)))
          (check (format nil "unset group, ~(~a ~a~): p294 (a)|\\1 on x" dialect backend)
                 t (m "(a)|\\1" "x"))
          (check (format nil "unset group, ~(~a ~a~): p295 (?:(b)?a)\\1 on a" dialect backend)
                 t (m "(?:(b)?a)\\1" "a"))
          (check (format nil "unset group, ~(~a ~a~): (a)?\\1b on b" dialect backend)
                 t (m "(a)?\\1b" "b"))
          (check (format nil "unset group, ~(~a ~a~): p293 (a)|\\1 on a" dialect backend)
                 t (m "(a)|\\1" "a"))
          (check (format nil "unset group, ~(~a ~a~): p908 (\\w)?(abc)\\1b on abcab" dialect backend)
                 nil (m "(\\w)?(abc)\\1b" "abcab"))))))
  (flet ((first-match (pattern input)
           (let ((m (heddle:xpath-regex-scan (compiled pattern :backend :native) input)))
             (and m (list (heddle:match-result-start m) (heddle:match-result-end m)
                          (coerce (subseq (heddle:match-result-groups m) 1) 'list))))))
    (check "unset group: (?:(a)|b)+\\1 on abb matches from 1, group 1 unset"
           '(1 3 (nil)) (first-match "(?:(a)|b)+\\1" "abb"))
    (check "unset group: a set group still has to repeat, (a)?\\1b on aab"
           '(0 3 ((0 . 1))) (first-match "(a)?\\1b" "aab")))
  ;; the s-expression front end keeps cl-ppcre's rule, Perl's: it fails
  (check "unset group: the s-expression front end keeps Perl's rule" nil
         (heddle:xpath-regex-match-p
          (heddle:compile-sexp-regex '(:sequence (:greedy-repetition 0 1 (:register #\a))
                                       (:back-reference 1) #\b)
                                     :backend :native)
          "b")))

(defun test-backref-iteration ()
  ;; a capture from an EARLIER iteration is nothing to a back-reference in a
  ;; later one (%COMPILE-ITERATION): QT3 perl-tests p303, changed to true for
  ;; W3C bug 29253 — `bab', then `a' with group 2 cleared, then `dad'
  (flet ((first-match (pattern input &optional (backend :native))
           (let ((m (heddle:xpath-regex-scan (compiled pattern :backend backend) input)))
             (and m (list (heddle:match-result-start m) (heddle:match-result-end m)
                          (coerce (subseq (heddle:match-result-groups m) 1) 'list))))))
    (dolist (dialect '(:xpath-3.0 :maximal))
      (let ((heddle:*regex-dialect* dialect))
        (dolist (backend '(:auto :native))
          (check (format nil "iteration, ~(~a ~a~): p303 ^((.)?a\\2)+$ on babadad" dialect backend)
                 '(0 7 ((4 . 7) (4 . 5))) (first-match "^((.)?a\\2)+$" "babadad" backend)))))
    ;; the group takes part in every iteration: answers and captures unchanged
    (check "iteration: p297 (([a-c])b*?\\2)* unchanged"
           '(0 5 ((3 . 5) (3 . 4))) (first-match "(([a-c])b*?\\2)*" "ababbbcbc"))
    (check "iteration: p298 (([a-c])b*?\\2){3} unchanged"
           '(0 9 ((6 . 9) (6 . 7))) (first-match "(([a-c])b*?\\2){3}" "ababbbcbc"))
    ;; the second iteration's \1 no longer sees the first's `a'
    (check "iteration: (?:(a)|b\\1)+ on ab takes both iterations"
           '(0 2 (nil)) (first-match "(?:(a)|b\\1)+" "ab"))
    ;; a back-reference OUTSIDE the repetition still reads its last capture
    (check "iteration: (?:(a)|b)+\\1 on aba reads the a group 1 last captured"
           '(0 3 ((0 . 1))) (first-match "(?:(a)|b)+\\1" "aba"))
    ;; the s-expression front end keeps cl-ppcre's rule
    (check "iteration: the s-expression front end keeps Perl's rule" nil
           (heddle:xpath-regex-match-p
            (heddle:compile-sexp-regex '(:sequence :start-anchor
                                         (:greedy-repetition 1 nil
                                          (:register (:sequence (:greedy-repetition 0 1 (:register :everything))
                                                                #\a (:back-reference 2))))
                                         :end-anchor)
                                       :backend :native)
            "babadad"))))

;;; character tests as ranges, and alphabet compression (charset.lisp)

(defun node-charset-mismatches (pattern ci)
  "Code points where PATTERN's one character node's charset and test
   disagree, or :NO-CHARSET."
  (let* ((ast (heddle::parse-regex pattern :case-insensitive ci))
         (state (heddle::nfa-fragment-start (heddle::compile-ast ast (and ci #'heddle::case-fold-char) nil)))
         (test (heddle::nfa-state-char-test state))
         (cs (heddle::resolve-charset (heddle::nfa-state-charset state))))
    (if (null cs)
        :no-charset
        ;; a code point with no character (a surrogate, on CCL) is skipped:
        ;; no text holds one for the test to be asked of
        (loop for code from 0 below char-code-limit
              for c = (code-char code)
              count (and c (not (eq (and (funcall test c) t) (heddle::charset-member-p cs code))))))))

(defun test-alphabet ()
  (let ((heddle:*alphabet-compression* t) (heddle:*dfa-warm-work* 0))
    (%test-alphabet)))

(defun %test-alphabet ()
  ;; every charset is exactly its test, at every code point
  (dolist (row '(("[a-z-[aeiou]]" nil) ("[^\\p{L}]" nil) ("\\p{Lu}" nil) ("\\P{IsGreek}" nil)
                 ("\\w" nil) ("\\i" nil) ("k" t) ("[k-m]" t) ("[À-ÿ]" t) ("." nil)
                 ("[@-Z]" t) ("[Z-a]" t) ("[À-Þ]" t)))
    (destructuring-bind (p ci) row
      (check (format nil "charset = test at every code point: ~a~:[~; (i)~]" p ci) 0
             (node-charset-mismatches p ci))))
  (check "alphabet: a front end's opaque predicate leaves the program without one" nil
         (heddle::program-alphabet (heddle::compiled-thompson-regex-program
                               (heddle:compile-sexp-regex '(:sequence "a" (:char-class #\b)) :backend :thompson
                                                                                        :case-insensitive-mode t))))
  (check "alphabet: a few classes, not 128 slots" t
         (let ((alpha (heddle::program-alphabet (heddle::compiled-thompson-regex-program
                                            (compiled "^\\p{Lu}[a-z]+\\d$" :backend :thompson)))))
           (and alpha (<= (heddle::alpha-count alpha) 6))))
  ;; the differential: compression on and off, over non-ASCII text, on
  ;; every path that caches transitions — anchored DFA (match-p), search
  ;; DFAs (unanchored), one-pass (anchored scan) — and a tagged machine
  (let ((rs (host:seed-random-state 31)) (checks 0) (first-diff nil))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (atom* ()
               (pick '("a" "é" "Σ" "σ" "ж" "中" "\\p{L}" "\\p{Lu}" "\\p{Ll}+" "\\w" "\\W" "\\d" "[α-ω]" "[^a-z]"
                       "[\\p{IsGreek}-[σ]]" "\\i\\c*" "(Σ|σ)" "(.)" "[À-ÿ]" "K" "x*" "\\s")))
             (pattern ()
               (format nil "~a~{~a~}~a" (pick '("" "^")) (loop repeat (1+ (random 4 rs)) collect (atom*))
                       (pick '("" "" "$")))))
      (dotimes (k 300)
        (let ((p (pattern)) (ci (zerop (random 4 rs))))
          (dotimes (q 6)
            (let ((s (coerce (loop repeat (random 12 rs) collect (pick "aéΣσςжЖ中文Kkſ x1٣_")) 'string)))
              (incf checks)
              (let ((on (let ((heddle:*alphabet-compression* t))
                          (answer (compiled p :backend :thompson :case-insensitive ci) s)))
                    (off (let ((heddle:*alphabet-compression* nil))
                           (answer (compiled p :backend :thompson :case-insensitive ci) s))))
                (unless (or first-diff (equalp on off))
                  (setf first-diff (list p ci s on off)))))))))
    (check (format nil "alphabet on = off over ~d non-ASCII comparisons" checks) nil first-diff))
  (let* ((pairs '((:greek . "^\\p{IsGreek}+$") (:upper . "^\\p{Lu}\\p{Ll}*$") (:digits . "^\\d+$") (:other . "^.+$")))
         (on (let ((heddle:*alphabet-compression* t)) (heddle:compile-tagged-alternation pairs)))
         (off (let ((heddle:*alphabet-compression* nil)) (heddle:compile-tagged-alternation pairs))))
    (check "alphabet: a tagged machine answers the same" t
           (every (lambda (s) (equal (heddle:match-tagged-all on s) (heddle:match-tagged-all off s)))
                  '("αβγ" "Σίσυφος" "Ωmega" "١٢٣" "123" "中文" "")))))

;;; warm-up: machinery a regex must earn (thompson.lisp)

(defun test-warm-up ()
  (let ((heddle:*dfa-warm-work* 100) (heddle:*dfa-warm-input* 1000) (heddle:*search-dfa-enabled* t)
        ;; the search DFAs are what is asked after: with one-pass off, a
        ;; grouped scan would be the cached lists' alone (TRACKED-SEARCH),
        ;; which builds none, and the check below read (T NIL)
        (heddle:*tracked-search-enabled* nil))
    (let ((cr (compiled "(\\p{Lu})(\\p{Ll}+)" :backend :thompson)))
      (check "warm-up: a fresh regex builds no search DFAs" '(nil nil)
             (progn (heddle:xpath-regex-scan cr "x Αθήνα")
                    (list (heddle::compiled-thompson-regex-warm cr) (heddle::compiled-thompson-regex-search cr))))
      (let ((before (heddle:match-result-groups (heddle:xpath-regex-scan cr "x Αθήνα"))))
        (dotimes (i 20) (heddle:xpath-regex-scan cr "some text Σπάρτη"))
        (check "warm-up: after enough work it is warm and searches on DFAs" '(t t)
               (progn (heddle:xpath-regex-scan cr "x Αθήνα")
                      (list (heddle::compiled-thompson-regex-warm cr)
                            (consp (heddle::compiled-thompson-regex-search cr)))))
        (check "warm-up: the same answer either side of it" before
               (heddle:match-result-groups (heddle:xpath-regex-scan cr "x Αθήνα")))))
    (let ((cr (compiled "\\d+x" :backend :thompson)))
      (heddle:xpath-regex-match-p cr (make-string 2000 :initial-element #\a))
      (check "warm-up: one long input is warm at once" t (heddle::compiled-thompson-regex-warm cr)))))

;;; allocation: a warm match-p conses nothing — cl-xml's guard15, here too

(defun test-zero-allocation ()
  ;; 100,000 calls: SBCL counts allocation a 64 KB region at a time, so a
  ;; short loop can read a per-call cons as 0 (2026-10-09). Cold (the
  ;; default) and warm from the start: crossing the warm-up threshold builds
  ;; DFAs once, which a measured loop must not straddle.
  (dolist (warm-work (list heddle:*dfa-warm-work* 0))
    (let ((heddle:*dfa-warm-work* warm-work))
      (%test-zero-allocation))))

(defun %test-zero-allocation ()
  (dolist (p '("[0-9]{4}-[0-9]{2}" "([0-9]{4})-([0-9]{2})" "\\w+@x\\.y" "\\p{Lu}\\p{Ll}+x"))
    (let ((cr (compiled p :backend :thompson)))
      (dotimes (i 50) (heddle:xpath-regex-match-p cr "on 2026-08-20") (heddle:xpath-regex-match-p cr "no date here"))
      ;; cold: stay cold through the loop, so it measures the cold path
      (when (plusp heddle:*dfa-warm-work*)
        (setf (heddle::compiled-thompson-regex-work cr) most-negative-fixnum))
      (check (format nil "zero allocation: a match-p of ~a, ~:[cold~;warm~]" p (zerop heddle:*dfa-warm-work*)) t
             (let ((b0 (host:get-bytes-consed)))
               (dotimes (i 50000)
                 (heddle:xpath-regex-match-p cr "on 2026-08-20")
                 (heddle:xpath-regex-match-p cr "no date here"))
               (< (/ (- (host:get-bytes-consed) b0) 100000.0) 1))))))

;;; search DFAs over context asserts: multiline and \b (search-dfa.lisp)

(defun test-context-dfa ()
  (let ((heddle:*search-dfa-enabled* t) (heddle:*dfa-warm-work* 0))
    (%test-context-dfa)))

(defun %test-context-dfa ()
  (flet ((both (make s)
           (flet ((spans (cr)
                    (list (heddle:xpath-regex-match-p cr s)
                          (mapcar (lambda (r) (list (heddle:match-result-start r) (heddle:match-result-end r)
                                                    (coerce (heddle:match-result-groups r) 'list)))
                                  (heddle:xpath-regex-scan-all cr s)))))
             (list (spans (funcall make))
                   (let ((heddle:*search-dfa-enabled* nil)) (spans (funcall make)))))))
    (let ((cr (compiled "^b" :backend :thompson :multiline t)))
      (check "context DFA: m `^` after an inner newline, not a final one" '((2 3))
             (mapcar (lambda (m) (list (heddle:match-result-start m) (heddle:match-result-end m)))
                     (heddle:xpath-regex-scan-all cr (format nil "a~%b~%"))))
      (check "context DFA: a multiline pattern runs on the DFAs" t
             (let ((pair (heddle::compiled-thompson-regex-search cr)))
               (and (consp pair) (heddle::sd-context (car pair)) t))))
    ;; before a newline and at the end, not before a lone return (F&O 3.1
    ;; §5.6.2.1: a newline is #x0A; this expected (0 1) too until 2026-10-10)
    (check "context DFA: m `$` before LF and at the end, not before a lone CR" '((2 3) (4 5))
           (mapcar (lambda (m) (list (heddle:match-result-start m) (heddle:match-result-end m)))
                   (heddle:xpath-regex-scan-all (compiled "x$" :backend :thompson :multiline t)
                                                (format nil "x~cx~%x" #\Return))))
    (check "context DFA: \\b from the s-expression front end" '((5 8))
           (mapcar (lambda (m) (list (heddle:match-result-start m) (heddle:match-result-end m)))
                   (heddle:xpath-regex-scan-all
                    (heddle:compile-sexp-regex '(:sequence :word-boundary "foo" :word-boundary) :backend :thompson)
                    "xfoo foo foox")))
    ;; the differential: DFAs and the Pike VM, over line anchors and word
    ;; boundaries, with inputs of newlines, CRs, words and their edges
    (let ((rs (host:seed-random-state 41)) (checks 0) (first-diff nil))
      (flet ((pick (seq) (elt seq (random (length seq) rs)))
             (input () (coerce (loop repeat (random 14 rs) collect (elt (format nil "ab c~%~c.x1" #\Return) (random 9 rs)))
                               'string)))
        (dotimes (k 150)
          (let ((p (format nil "~{~a~}" (loop repeat (1+ (random 4 rs))
                                              collect (pick '("^" "$" "a" "b+" "(c|x)" "." "\\s" "\\w*" "^a" "b$" "(?:^|x)" "(a|$)"))))))
            (dotimes (q 4)
              (let* ((s (input)) (r (both (lambda () (compiled p :backend :thompson :multiline t)) s)))
                (incf checks)
                (unless (or first-diff (equalp (first r) (second r))) (setf first-diff (list p s r)))))))
        (dotimes (k 150)
          (let* ((tree (cons :sequence (loop repeat (1+ (random 4 rs))
                                             collect (pick '(:word-boundary :non-word-boundary :start-anchor :end-anchor "a" "b"
                                                             (:greedy-repetition 1 nil :word-char-class) :everything)))))
                 (ml (zerop (random 2 rs))))
            (dotimes (q 4)
              (let* ((s (input))
                     (r (both (lambda () (heddle:clear-regex-cache)
                                (heddle:compile-sexp-regex tree :backend :thompson :multi-line-mode ml))
                              s)))
                (incf checks)
                (unless (or first-diff (equalp (first r) (second r))) (setf first-diff (list tree ml s r))))))))
      (check (format nil "context DFA = Pike over ~d comparisons" checks) nil first-diff))))

;;; allocation guards for every path, warm: the matching itself conses
;;; nothing; a scan conses exactly the answer it returns

(defun %bytes-per-call (thunk)
  "Bytes THUNK conses per call once its states are built, over 100,000
   calls: SBCL counts allocation a 64 KB region at a time, so a short loop
   reads a small per-call cons as 0 on one run and 65 bytes on the next."
  (dotimes (i 50) (funcall thunk))
  (let ((b0 (host:get-bytes-consed)))
    (dotimes (i 100000) (funcall thunk))
    (/ (- (host:get-bytes-consed) b0) 100000.0)))

(defun %answer-bytes (m)
  "What building M — a MATCH-RESULT like the one a scan returns, with a
   fresh group vector and fresh (start . end) pairs — conses per call."
  (let ((start (heddle:match-result-start m)) (end (heddle:match-result-end m))
        (groups (heddle:match-result-groups m)) (table (heddle::match-result-table m)))
    (%bytes-per-call
     (lambda ()
       (heddle::make-match-result
        :start start :end end :table table
        :groups (map 'simple-vector (lambda (g) (and g (cons (car g) (cdr g)))) groups))))))

(defun test-allocation-guards ()
  ;; the rows name the paths they measure, so they bind them on
  (let ((heddle:*dfa-warm-work* 0) (heddle:*onepass-enabled* t) (heddle:*search-dfa-enabled* t)
        (heddle:*bounded-backtracker-enabled* t)
        ;; the cached thread lists' states are keyed by an alphabet
        (heddle:*alphabet-compression* t))
    (%test-allocation-guards)))

(defun %test-allocation-guards ()
  (let ((text "the quick brown fox 42 jumps over the lazy dog Σίσυφος"))
    ;; the paths that return no answer: zero
    (dolist (row (list (list "the anchored DFA" "^\\w+( \\w+)*$" nil "abc def")
                       (list "the context DFA (m)" "^z|x$" t text)
                       (list "the context DFA (m), a hit" "^the" t text)))
      (destructuring-bind (label pattern multiline s) row
        (let ((cr (compiled pattern :backend :thompson :multiline multiline)))
          (check (format nil "allocation: a match-p on ~a conses nothing" label) t
                 (< (%bytes-per-call (lambda () (heddle:xpath-regex-match-p cr s))) 1)))))
    (let ((cr (compiled "f\\w+" :backend :thompson)))
      (check "allocation: a span from the search DFAs conses nothing" t
             (< (%bytes-per-call (lambda () (heddle::thompson-run cr text 0 (length text)))) 1)))
    ;; the paths that return a MATCH-RESULT: exactly what building it conses
    ;; a pattern with two threads alive is read by the cached thread lists
    ;; (tracked.lisp), and by the bounded backtracker with those off
    (dolist (row '(("one-pass" "^(\\d{4})-(\\d{2})$" "2026-10" t)
                   ("the cached thread lists" "^(a|ab)(c|bcd)(d*)$" "abcd" t)
                   ("the bounded backtracker" "^(a|ab)(c|bcd)(d*)$" "abcd" nil)
                   ("the search DFAs, pinned for groups" "(\\w)(\\d+)" "ab 12 cd" t)))
      (destructuring-bind (label pattern s tracked) row
        (let* ((heddle:*tracked-enabled* tracked)
               (cr (compiled pattern :backend :thompson))
               (answer (heddle:xpath-regex-scan cr s))
               (scan (%bytes-per-call (lambda () (heddle:xpath-regex-scan cr s))))
               (own (%answer-bytes answer)))
          (check (format nil "allocation: a scan through ~a conses only its answer (~,1f vs ~,1f B)" label scan own)
                 ;; two readings, each up to 65,536/100,000 B off: 4 B of slack,
                 ;; under the 16 B of the smallest cons a leak could add
                 t (<= scan (+ own 4))))))
    ;; and each path is the one named: one-pass answered, the bounded
    ;; backtracker's pattern turned one-pass off
    (check "allocation: the one-pass row ran one-pass" t
           (let ((cr (compiled "^(\\d{4})-(\\d{2})$" :backend :thompson)))
             (dotimes (i 20) (heddle:xpath-regex-scan cr "2026-10"))
             (and (heddle::compiled-thompson-regex-onepass cr)
                  (not (heddle::compiled-thompson-regex-onepass-off cr)))))
    (check "allocation: the bounded row ran the bounded backtracker" t
           (let* ((heddle:*tracked-enabled* nil)
                  (cr (compiled "^(a|ab)(c|bcd)(d*)$" :backend :thompson)))
             (dotimes (i 20) (heddle:xpath-regex-scan cr "abcd"))
             (and (heddle::compiled-thompson-regex-onepass-off cr)
                  (null (heddle::compiled-thompson-regex-tracked cr))
                  (heddle::compiled-thompson-regex-bt cr) t)))
    (check "allocation: the cached thread lists' row ran them, and not the backtracker" t
           (let* ((heddle:*tracked-enabled* t)
                  (cr (compiled "^(a|ab)(c|bcd)(d*)$" :backend :thompson)))
             (dotimes (i 20) (heddle:xpath-regex-scan cr "abcd"))
             (and (heddle::compiled-thompson-regex-onepass-off cr)
                  (heddle::compiled-thompson-regex-tracked cr)
                  (null (heddle::compiled-thompson-regex-bt cr)))))))

;;; the UTF-8 range entry: the same answers, and the same fast path, as a string

(defun %octets (string &optional generic)
  "STRING as UTF-8 octets: a simple octet vector, or with GENERIC an
   adjustable one, which takes the decoder's generic loop."
  (let ((v (host:string-to-octets string :external-format :utf-8)))
    (if generic
        (make-array (length v) :element-type '(unsigned-byte 8) :adjustable t :initial-contents v)
        v)))

(defun test-range-entry ()
  (dolist (warm-work (list heddle:*dfa-warm-work* 0))
    (let ((heddle:*dfa-warm-work* warm-work))
      (%test-range-entry))))

(defun %test-range-entry ()
  (let ((rs (host:seed-random-state 47)) (checks 0) (first-diff nil))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (pattern ()
               (format nil "~a~{~a~}~a" (pick '("" "^" "^"))
                       (loop repeat (1+ (random 3 rs))
                             collect (pick '("\\d+" "\\p{L}+" "[a-z]" "é" "中" "(x|y)" "\\w*" "." "😀" "\\s" "a?")))
                       (pick '("" "$" "$"))))
             (input ()
               (coerce (loop repeat (random 12 rs) collect (pick "ab1 xé中文😀Σ-")) 'string)))
      (dotimes (k 200)
        (let* ((p (pattern))
               (flags (list :multiline (zerop (random 4 rs)) :case-insensitive (zerop (random 5 rs))))
               (cr (apply #'compiled p :backend :thompson flags)))
          ;; a long value first, so later short ones decode over a stale tail
          (heddle:xpath-regex-match-range-p cr (%octets (make-string 40 :initial-element #\中)) 0
                                            (length (%octets (make-string 40 :initial-element #\中))))
          (dotimes (q 5)
            (let* ((s (input)) (expected (heddle:xpath-regex-match-p cr s)))
              (dolist (generic '(nil t))
                (let ((octets (%octets s generic)))
                  (incf checks)
                  (unless (or first-diff
                              (eq (and (heddle:xpath-regex-match-range-p cr octets 0 (length octets)) t)
                                  (and expected t)))
                    (setf first-diff (list p flags s generic))))))))))
    (check (format nil "range entry = string entry over ~d comparisons (~:[cold~;warm~])" checks
                   (zerop heddle:*dfa-warm-work*))
           nil first-diff))
  ;; every backend takes a VECTOR T of octets: the default method (a
  ;; back-reference routes to :native) copies it for OCTETS-TO-STRING
  (let ((octets (coerce (%octets "中é中é") 'simple-vector)))
    (check "range entry: a generic vector, on a backend without the override" '(t nil t)
           (list (and (heddle:xpath-regex-match-range-p (compiled "^(中|é)\\1$" :backend :native) (%octets "éé") 0 4) t)
                 (and (heddle:xpath-regex-match-range-p (compiled "^(中|é)\\1$" :backend :native) octets 0 10) t)
                 (and (heddle:xpath-regex-match-range-p (compiled "^(é)中\\1$" :backend :native) octets 3 10) t))))
  ;; a window inside a larger buffer: START and END are byte offsets
  (let ((cr (compiled "^\\d{4}-\\d{2}$" :backend :thompson))
        (octets (%octets "中2026-10中")))
    (check "range entry: a window of a larger buffer" '(t nil)
           (list (heddle:xpath-regex-match-range-p cr octets 3 10)
                 (heddle:xpath-regex-match-range-p cr octets 0 10))))
  ;; and warm, an XSD-facet-shaped match over octets conses nothing
  (let ((heddle:*dfa-warm-work* 0))
    (let ((cr (compiled "^\\d{4}-\\d{2}-\\d{2}$" :backend :thompson))
          (octets (%octets "2026-10-09")))
      (check "range entry: a warm facet match over octets conses nothing" t
             (< (%bytes-per-call (lambda () (heddle:xpath-regex-match-range-p cr octets 0 (length octets)))) 1)))))

;;; one-pass with context: multiline line anchors and \b (onepass.lisp)

(defun test-onepass-context ()
  ;; unanchored patterns reach one-pass through the search DFAs' span
  (let ((heddle:*onepass-enabled* t) (heddle:*search-dfa-enabled* t) (heddle:*dfa-warm-work* 0))
    (%test-onepass-context)))

(defun %test-onepass-context ()
  (let ((cr (compiled "^\\s*(\\w+):" :backend :thompson :multiline t))
        (log (format nil "  alpha: 1~%beta: 2~%  gamma: 3")))
    (check "one-pass (m): groups of every line" '((0 8 #(nil (2 . 7))) (11 16 #(nil (11 . 15))) (19 27 #(nil (21 . 26))))
           (mapcar (lambda (m) (list (heddle:match-result-start m) (heddle:match-result-end m)
                                     (heddle:match-result-groups m)))
                   (heddle:xpath-regex-scan-all cr log)))
    (check "one-pass (m): it answered, with context" t
           (and (heddle::compiled-thompson-regex-onepass cr)
                (not (heddle::compiled-thompson-regex-onepass-off cr)) t)))
  ;; the differential: one-pass on vs off, groups included, over line
  ;; anchors and word boundaries, scanned from every start
  (let ((rs (host:seed-random-state 53)) (checks 0) (answered 0) (first-diff nil))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (input () (coerce (loop repeat (random 16 rs) collect (elt (format nil "ab c~%~c.x1" #\Return) (random 9 rs)))
                               'string))
             (spans (cr s)
               (loop for st from 0 to (length s)
                     collect (let ((m (heddle:xpath-regex-scan cr s :start st)))
                               (and m (list (heddle:match-result-start m) (heddle:match-result-end m)
                                            (heddle:match-result-groups m))))))
             (both (make s)
               (list (let ((heddle:*onepass-enabled* t))
                       (let ((cr (funcall make)))
                         (prog1 (spans cr s)
                           (when (and (heddle::compiled-thompson-regex-onepass cr)
                                      (not (heddle::compiled-thompson-regex-onepass-off cr)))
                             (incf answered)))))
                     (let ((heddle:*onepass-enabled* nil)) (spans (funcall make) s)))))
      (dotimes (k 150)
        (let ((p (format nil "~{~a~}" (loop repeat (1+ (random 4 rs))
                                            collect (pick '("^" "$" "(a)" "(b+)" "(c|x)" "\\s" "(\\w*)" "^(a)" "(b)$" "(?:^|x)" "(a|$)" "."))))))
          (dotimes (q 4)
            (let* ((s (input)) (r (both (lambda () (compiled p :backend :thompson :multiline t)) s)))
              (incf checks)
              (unless (or first-diff (equalp (first r) (second r))) (setf first-diff (list p s r)))))))
      (dotimes (k 150)
        (let* ((tree (cons :sequence (loop repeat (1+ (random 4 rs))
                                           collect (pick '(:word-boundary :non-word-boundary :start-anchor :end-anchor
                                                           (:register "a") (:register (:greedy-repetition 1 nil :word-char-class))
                                                           "b" :everything (:register (:alternation "c" "x")))))))
               (ml (zerop (random 2 rs))))
          (dotimes (q 4)
            (let* ((s (input))
                   (r (both (lambda () (heddle:clear-regex-cache)
                              (heddle:compile-sexp-regex tree :backend :thompson :multi-line-mode ml))
                            s)))
              (incf checks)
              (unless (or first-diff (equalp (first r) (second r))) (setf first-diff (list tree ml s r))))))))
    (check (format nil "one-pass with context on = off over ~d comparisons" checks) nil first-diff)
    (check (format nil "one-pass with context answered a fair share (~d of ~d)" answered checks)
           t (> answered (floor checks 10)))))

;;; a line-anchored grouped search: one-pass from each line start, not the
;;; search DFAs (thompson.lisp, %LINE-START-RUN)

(defun test-line-start-run ()
  (let ((heddle:*onepass-enabled* t) (heddle:*search-dfa-enabled* t) (heddle:*dfa-warm-work* 0))
    (%test-line-start-run)))

(defun %test-line-start-run ()
  (let ((cr (compiled "^\\s*(\\w+):" :backend :thompson :multiline t)))
    (check "line starts: groups of every line, the search DFAs never built"
           '(((0 8 #(nil (2 . 7))) (11 16 #(nil (11 . 15))) (19 27 #(nil (21 . 26)))) nil)
           (list (mapcar (lambda (m) (list (heddle:match-result-start m) (heddle:match-result-end m)
                                           (heddle:match-result-groups m)))
                         (heddle:xpath-regex-scan-all cr (format nil "  alpha: 1~%beta: 2~%  gamma: 3")))
                 (heddle::compiled-thompson-regex-search cr))))
  ;; more refused line starts than +LINE-START-TRIES+, so the search DFAs
  ;; take over from the last one tried
  (let ((cr (compiled "^(a)(b)" :backend :thompson :multiline t)))
    (check "line starts: the handoff after refusals" '((12 14 #(nil (12 . 13) (13 . 14))) (17 19 #(nil (17 . 18) (18 . 19))))
           (mapcar (lambda (m) (list (heddle:match-result-start m) (heddle:match-result-end m)
                                     (heddle:match-result-groups m)))
                   (heddle:xpath-regex-scan-all cr (format nil "x~%x~%x~%x~%x~%x~%ab~%x~%ab")))))
  (check "line starts: only a pattern whose every branch begins at one" '(t t nil nil)
         (mapcar (lambda (p) (and (heddle::compiled-thompson-regex-line-anchored
                                   (compiled p :backend :thompson :multiline t))
                                  t))
                 '("^(a)" "^(a)|^b" "^(a)|b" "(?:^a)*")))
  ;; the differential: one-pass on (the line-start run) vs off, from every start
  (let ((rs (host:seed-random-state 59)) (checks 0) (first-diff nil))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (input () (coerce (loop repeat (random 24 rs)
                                     collect (elt (format nil "ab ~%~c~%x1" #\Return) (random 8 rs)))
                               'string))
             (spans (cr s)
               (loop for st from 0 to (length s)
                     collect (let ((m (heddle:xpath-regex-scan cr s :start st)))
                               (and m (list (heddle:match-result-start m) (heddle:match-result-end m)
                                            (heddle:match-result-groups m))))))
             (both (make s)
               (list (let ((heddle:*onepass-enabled* t)) (spans (funcall make) s))
                     (let ((heddle:*onepass-enabled* nil)) (spans (funcall make) s)))))
      (dotimes (k 150)
        (let ((p (format nil "^~{~a~}~@[|^~a~]"
                         (loop repeat (random 4 rs)
                               collect (pick '("$" "(a)" "(b+)" "(a|$)" "\\s*" "(\\w*)" "(x|1)" "." "(a)?" "(?:^|b)")))
                         (and (zerop (random 3 rs)) (pick '("(b)" "$" "(\\w+)"))))))
          (dotimes (q 4)
            (let* ((s (input)) (r (both (lambda () (compiled p :backend :thompson :multiline t)) s)))
              (incf checks)
              (unless (or first-diff (equalp (first r) (second r))) (setf first-diff (list p s r)))))))
      ;; cl-ppcre's multiline ^ holds after a trailing newline too
      (dotimes (k 60)
        (let ((tree (list* :sequence :start-anchor
                           (loop repeat (random 3 rs)
                                 collect (pick '((:register "a") (:register (:greedy-repetition 0 nil :word-char-class))
                                                 :end-anchor "b" (:register (:alternation "x" :end-anchor))))))))
          (dotimes (q 4)
            (let* ((s (input))
                   (r (both (lambda () (heddle:clear-regex-cache)
                              (heddle:compile-sexp-regex tree :backend :thompson :multi-line-mode t))
                            s)))
              (incf checks)
              (unless (or first-diff (equalp (first r) (second r))) (setf first-diff (list tree s r))))))))
    (check (format nil "line starts: on = off over ~d comparisons" checks) nil first-diff)))

;;; the idle skip: a search DFA's idle state runs over the ASCII characters
;;; that keep it there (search-dfa.lisp, %SD-SKIP-TABLE)

(defun test-idle-skip ()
  ;; \d+ is a class run, which searches without the DFAs: off, to reach them
  ;; (\w+) (\d+) starts from its space otherwise: off too, for the same reason
  (let ((heddle:*search-dfa-enabled* t) (heddle:*dfa-warm-work* 0) (heddle:*class-run-enabled* nil)
        (heddle:*reverse-inner-enabled* nil))
    (%test-idle-skip)))

(defun %test-idle-skip ()
  (let ((cr (compiled "\\d+" :backend :thompson)))
    (check "idle skip: \\d+ over prose" '((4 6) (11 14))
           (mapcar (lambda (m) (list (heddle:match-result-start m) (heddle:match-result-end m)))
                   (heddle:xpath-regex-scan-all cr "fox 12 dog 345.")))
    (check "idle skip: the idle state skips the non-digits, not the digits" '(1 0)
           (let* ((fwd (car (heddle::compiled-thompson-regex-search cr)))
                  (idle (heddle::%sd-initial fwd :any))
                  (bits (heddle::sds-skip idle)))
             (and (simple-bit-vector-p bits) (list (sbit bits (char-code #\x)) (sbit bits (char-code #\5)))))))
  ;; the probe: a skip that covers ~1 character costs more than it saves
  (let ((prose (with-output-to-string (o) (dotimes (i 300) (format o "the fox ~d jumps. " i)))))
    (check "idle skip: kept where stretches are long, dropped where they are short" '(nil t)
           (mapcar (lambda (p)
                     (let ((cr (compiled p :backend :thompson)))
                       (heddle:xpath-regex-scan-all cr prose)
                       (heddle::sd-skip-off (car (heddle::compiled-thompson-regex-search cr)))))
                   '("\\d+" "(\\w+) (\\d+)"))))
  ;; the differential: search DFAs on vs off over classes, non-ASCII text
  ;; and runs long enough to skip, scanned from every start
  (let ((rs (host:seed-random-state 61)) (checks 0) (first-diff nil))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (input () (coerce (loop repeat (random 30 rs) collect (pick "ab 12xé中.-_Z9")) 'string))
             (spans (cr s)
               (loop for st from 0 to (length s)
                     collect (let ((m (heddle:xpath-regex-scan cr s :start st)))
                               (and m (list (heddle:match-result-start m) (heddle:match-result-end m)
                                            (heddle:match-result-groups m)))))))
      (dotimes (k 200)
        (let ((p (format nil "~{~a~}" (loop repeat (1+ (random 3 rs))
                                            collect (pick '("\\d+" "\\w+" "\\s" "\\p{L}+" "[a-z]+" "é" "中" "(\\d)" "x?" "." "[^a ]" "Z" "(é|9)"))))))
          (dotimes (q 4)
            (let* ((s (input))
                   (on (let ((heddle:*search-dfa-enabled* t)) (spans (compiled p :backend :thompson) s)))
                   (off (let ((heddle:*search-dfa-enabled* nil)) (spans (compiled p :backend :thompson) s))))
              (incf checks)
              (unless (or first-diff (equalp on off)) (setf first-diff (list p s on off))))))))
    (check (format nil "idle skip: search DFAs on = off over ~d comparisons" checks) nil first-diff)))

;;; the class table: a class past ASCII from its block's entry, the same as
;;; the binary search it replaced (charset.lisp, %ALPHABET-BLOCK-CLASS)

(defun test-class-table ()
  (flet ((alphabet-of (p)
           (let ((heddle:*regex-backend* :thompson) (heddle:*alphabet-compression* t))
             (heddle:clear-regex-cache)
             (heddle::program-alphabet
              (heddle::compiled-thompson-regex-program (heddle:compile-xpath-regex p)))))
         (wrong (alphabet rs)
           ;; every code point with a character (on CCL, none for a
           ;; surrogate), in an order that fills blocks from anywhere
           (let ((codes (coerce (loop for c from 0 below char-code-limit when (code-char c) collect c) 'vector)))
             (loop for i from (1- (length codes)) downto 1
                   do (rotatef (aref codes i) (aref codes (random (1+ i) rs))))
             (count-if-not (lambda (c) (= (heddle::char-class-id alphabet (code-char c))
                                          (heddle::%alphabet-search alphabet c)))
                           codes))))
    (let ((rs (host:seed-random-state 67)))
      (check "class table: \\p{L} at every code point, filled in random order" 0
             (wrong (alphabet-of "\\p{L}+\\d") rs))
      ;; more classes than an octet holds: uniform blocks only, the rest searched
      (let ((many (alphabet-of (format nil "~{~c~^|~}" (loop for c from #x100 below #x230 collect (code-char c))))))
        (check "class table: an alphabet of more than 256 classes" '(t 0)
               (list (> (heddle::alpha-count many) 256) (wrong many rs))))))
  (check "class table: a pattern asked only about ASCII makes no block vector" nil
         (let ((heddle:*regex-backend* :thompson) (heddle:*dfa-warm-work* 0)
               (heddle:*alphabet-compression* t) (heddle:*search-dfa-enabled* t))
           (heddle:clear-regex-cache)
           (let ((cr (heddle:compile-xpath-regex "\\p{L}+")))
             (heddle:xpath-regex-scan-all cr "only ascii here")
             (heddle::alpha-blocks (heddle::program-alphabet (heddle::compiled-thompson-regex-program cr)))))))

;;; flags are generalized booleans (api.lisp, COMPILE-XPATH-REGEX)

(defun test-generalized-flags ()
  (heddle:clear-regex-cache)
  (check "flags: any non-NIL value is true, and shares T's cache entry" '(t t t)
         (let ((heddle:*regex-backend* :thompson))
           (let ((a (heddle:compile-xpath-regex "^b" :multiline #\m :case-insensitive "i"))
                 (b (heddle:compile-xpath-regex "^b" :multiline t :case-insensitive t)))
             (list (eq a b)
                   (and (heddle:xpath-regex-match-p a (format nil "a~%B")) t)
                   (and (heddle::compiled-thompson-regex-multiline a) t))))))

;;; a class run: one character class repeated searches as a run of that
;;; class (thompson.lisp, %CLASS-RUN-SPAN)

(defun test-class-run ()
  (let ((heddle:*regex-backend* :thompson))
    (check "class run: only one greedy class, at least once, whole or group 1"
           '(t t t t t nil nil nil nil nil nil)
           (mapcar (lambda (p) (and (heddle::compiled-thompson-regex-class-run (compiled p :backend :thompson)) t))
                   '("[a-z]+" "\\d{2,}" "(\\w+)" "\\p{L}+" "[^,]+"
                     "[a-z]+?" "[a-z]*" "([a-z])+" "[a-z]{2,5}" "^[a-z]+" "a+b")))
    (check "class run: [a-z]+ never builds the search DFAs" '(((4 7) (8 11)) nil)
           (let ((heddle:*search-dfa-enabled* t) (heddle:*dfa-warm-work* 0) (heddle:*class-run-enabled* t))
             (let ((cr (compiled "[a-z]+" :backend :thompson)))
               (list (mapcar (lambda (m) (list (heddle:match-result-start m) (heddle:match-result-end m)))
                             (heddle:xpath-regex-scan-all cr "12, fox dog."))
                     (heddle::compiled-thompson-regex-search cr))))))
  ;; the differential: class run on vs off, groups and all, from every
  ;; start, with the alphabet's class table and without it
  (let ((rs (host:seed-random-state 71)) (checks 0) (first-diff nil))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (input () (coerce (loop repeat (random 30 rs) collect (pick "abZ 12é中,.-_Σσ9x")) 'string))
             (spans (cr s)
               (loop for st from 0 to (length s)
                     collect (let ((m (heddle:xpath-regex-scan cr s :start st)))
                               (and m (list (heddle:match-result-start m) (heddle:match-result-end m)
                                            (heddle:match-result-groups m)))))))
      (dotimes (k 150)
        (let* ((class (pick '("[a-z]" "\\d" "\\w" "\\p{L}" "[^,\\s]" "[é中x]" "\\p{Lu}" "." "σ" "[a-zσ]")))
               (n (1+ (random 3 rs)))
               ;; a lazy one too: not a run, and must not search as one
               (body (cond ((zerop (random 6 rs)) (format nil "~a+?" class))
                           ((= n 1) (format nil "~a+" class))
                           (t (format nil "~a{~d,}" class n))))
               (p (if (zerop (random 2 rs)) (format nil "(~a)" body) body))
               (ci (zerop (random 3 rs)))
               (no-alphabet (zerop (random 4 rs))))
          (dotimes (q 4)
            (let* ((s (input))
                   (r (flet ((with (on)
                               (let ((heddle:*class-run-enabled* on) (heddle:*alphabet-compression* (not no-alphabet)))
                                 (spans (compiled p :backend :thompson :case-insensitive ci) s))))
                        (list (with t) (with nil)))))
              (incf checks)
              (unless (or first-diff (equalp (first r) (second r)))
                (setf first-diff (list p ci s r))))))))
    (check (format nil "class run: on = off over ~d comparisons" checks) nil first-diff)))

;;; finding one character: NEON on arm64, a loop elsewhere (prefilter.lisp,
;;; %FIND-CHAR) — the same answer as the loop at every alignment and window

;;; a name heddle has no table for (a block only cl-unicode knows) has no
;;; charset, negated or not, and every path answers it as :native does
;;; (unicode.lisp, CHAR-NODE-CHARSET; thompson.lisp, %CLASS-RUN-ASCII)

(defun test-tableless-names ()
  (check "table-less: \\P{IsEmoticons} has no charset either" '(nil nil)
         (list (heddle::char-node-charset (heddle::make-rx-property :name "IsEmoticons") nil)
               (heddle::char-node-charset (heddle::make-rx-property :name "IsEmoticons" :negated-p t) nil)))
  (let ((inputs (list (map 'string #'code-char '(72 101 108 108 111 32 128512 128515 128516 32 128156 129446 32 252 228 246 36))
                      (map 'string #'code-char '(128512 120 128156 128512 128512 97 233))
                      "plain ascii, no emoji"))
        (first-diff nil) (checks 0))
    (dolist (p '("\\p{IsEmoticons}+" "\\P{IsEmoticons}+" "(\\p{IsEmoticons}+)" "[\\P{IsEmoticons}x]+"
                 "[^\\p{IsEmoticons}]+" "a\\P{IsEmoticons}" "\\p{IsEmoticons}{2,}"))
      (dolist (s inputs)
        (let ((want (let ((heddle:*regex-backend* :native))
                      (heddle:clear-regex-cache)
                      (let ((cr (heddle:compile-xpath-regex p)))
                        (list (heddle:xpath-regex-replace-all cr s "#")
                              (mapcar (lambda (m) (list (heddle:match-result-start m) (heddle:match-result-end m)))
                                      (heddle:xpath-regex-scan-all cr s)))))))
          (dolist (run '(t nil))
            (dolist (warm '(0 4096))
              (let ((heddle:*regex-backend* :thompson) (heddle:*class-run-enabled* run)
                    (heddle:*dfa-warm-work* warm))
                (heddle:clear-regex-cache)
                (let* ((cr (heddle:compile-xpath-regex p))
                       (got (handler-case
                                (list (heddle:xpath-regex-replace-all cr s "#")
                                      (mapcar (lambda (m) (list (heddle:match-result-start m) (heddle:match-result-end m)))
                                              (heddle:xpath-regex-scan-all cr s)))
                              (error (e) (list :error (princ-to-string e))))))
                  (incf checks)
                  (unless (or first-diff (equal got want))
                    (setf first-diff (list p s run warm got want))))))))))
    (check (format nil "table-less: every path = :native over ~d comparisons" checks) nil first-diff)))

(defun test-find-char ()
  (let ((rs (host:seed-random-state 73)) (checks 0) (first-diff nil))
    (flet ((naive-char (code s start end)
             (loop for i from start below end when (= (char-code (char s i)) code) return i))
           (naive-literal (lit s start end)
             (loop for i from start to (- end (length lit))
                   when (string= lit s :start2 i :end2 (+ i (length lit))) return i)))
      (dotimes (k 3000)
        (let* ((alphabet (if (zerop (random 4 rs)) "abc@ " (coerce (list #\a #\b #\@ #\é #\中 (code-char #x1F600) #\Space) 'string)))
               (len (random 70 rs))
               (s (coerce (loop repeat len collect (char alphabet (random (length alphabet) rs))) 'string))
               ;; now and then a base string, which takes the loop
               (s (if (and (zerop (random 5 rs)) (every (lambda (c) (< (char-code c) 128)) s))
                      (coerce s 'simple-base-string) s))
               (start (random (1+ len) rs))
               (end (+ start (random (1+ (- len start)) rs)))
               (code (char-code (char alphabet (random (length alphabet) rs))))
               (lit (coerce (loop repeat (1+ (random 3 rs)) collect (char alphabet (random (length alphabet) rs))) 'string)))
          (incf checks 2)
          (unless (or first-diff
                      (and (eql (heddle::%find-char code s start end) (naive-char code s start end))
                           ;; on x86-64 each path itself, not only the one this CPU takes
                           #+(and x86-64 heddle-simd)
                           (or (typep s 'base-string)
                               (and (eql (heddle::%find-char-sse2 code s start end) (naive-char code s start end))
                                    (eql (sb-simd:instruction-set-case
                                           (:avx2 (heddle::%find-char-avx2 code s start end))
                                           (:sse2 (naive-char code s start end)))
                                         (naive-char code s start end))))
                           (eql (heddle::%find-literal lit s start end) (naive-literal lit s start end))))
            (setf first-diff (list s start end code lit))))))
    (check (format nil "find char and literal = the loop over ~d searches" checks) nil first-diff)
    ;; sb-simd is optional (simd.lisp): the fast path where it loaded, the
    ;; loop where it did not, and either way the answers above
    (check (format nil "find char: the sb-simd path ~:[off, sb-simd absent~;on~]"
                   (member :heddle-simd *features*))
           (and (find-package "SB-SIMD") (or (member :arm64 *features*) (member :x86-64 *features*)) t)
           (and (member :heddle-simd *features*) t))
    ;; every alignment of one hit in a long run of misses, and a miss
    ;; 200: two of NEON's 64-character steps, then its 16 and 4 and the tail
    (check "find char: one @ at every position of 200, and none" t
           (and (loop for p below 200
                      always (let ((s (make-string 200 :initial-element #\x)))
                               (setf (char s p) #\@)
                               (eql p (heddle::%find-char (char-code #\@) s 0 200))))
                (loop for start below 70
                      always (let ((s (make-string 200 :initial-element #\x)))
                               (setf (char s 150) #\@)
                               (eql 150 (heddle::%find-char (char-code #\@) s start 200))))
                (null (heddle::%find-char (char-code #\@) (make-string 200 :initial-element #\x) 0 200))))))

(defun test-class-ranges ()
  "A class run finds its class's first character with NEON where it can
   (simd-class.lisp): the ranges a class makes, %FIND-IN-RANGES against the
   loop, and class runs on = off over inputs long enough for its blocks."
  (let ((neon (and (member :heddle-simd *features*) (member :arm64 *features*) t))
        (heddle:*regex-backend* :thompson) (heddle:*class-run-enabled* t))
    (flet ((ranges (p)
             (let ((cr (compiled p :backend :thompson)))
               (heddle:xpath-regex-scan-all cr "ab 12")
               (let ((r (heddle::cr-ranges (heddle::compiled-thompson-regex-class-run cr))))
                 (and r (coerce r 'list))))))
      (check (format nil "class ranges: ASCII runs, and past ASCII when the class goes there~:[ (none: no NEON)~;~]" neon)
             (if neon
                 '((48 9 128 1113983) (97 25) (65 25 97 25 128 1113983) (128 1113983) nil nil)
                 '(nil nil nil nil nil nil))
             (mapcar #'ranges '("\\d+" "[a-z]+" "\\p{L}+" "σ+" "[^,\\s]+" "\\w+"))))
    (let ((rs (host:seed-random-state 79)) (checks 0) (first-diff nil))
      (flet ((pick (seq) (elt seq (random (length seq) rs))))
        (when neon
          (dotimes (k 2000)
            (let* ((pool (coerce (list #\a #\m #\z #\0 #\5 #\9 #\Space #\, #\é #\中 (code-char #x1F600) (code-char 127)) 'string))
                   (len (random 90 rs))
                   (s (coerce (loop repeat len collect (pick pool)) 'string))
                   (start (random (1+ len) rs))
                   (end (+ start (random (1+ (- len start)) rs)))
                   (ranges (coerce (loop repeat (1+ (random 4 rs))
                                         append (pick '((97 25) (48 9) (128 1113983) (122 0) (127 0) (0 31) (32 0))))
                                   '(simple-array (unsigned-byte 32) (*))))
                   (naive (loop for i from start below end
                                when (loop for r from 0 below (length ranges) by 2
                                           thereis (<= (aref ranges r) (char-code (char s i))
                                                       (+ (aref ranges r) (aref ranges (1+ r)))))
                                  return i)))
              (incf checks)
              (unless (or first-diff (eql naive (heddle::%find-in-ranges ranges s start end)))
                (setf first-diff (list s start end ranges naive))))))
        (check (format nil "find in ranges = the loop over ~d searches" checks) nil first-diff)
        (setf checks 0 first-diff nil)
        (dotimes (k 120)
          (let* ((class (pick '("\\d" "[a-z]" "\\p{L}" "[0-9a-f]" "\\p{Lu}" "σ" "[é中x]" "[a-z9]")))
                 (p (format nil (pick '("~a+" "(~a+)" "~a{2,}")) class))
                 (ci (zerop (random 3 rs)))
                 (s (coerce (loop repeat (+ 20 (random 100 rs))
                                  collect (pick (coerce (list #\a #\b #\Z #\Space #\1 #\2 #\é #\中 #\, #\Σ #\σ #\x #\9
                                                              (code-char #x1F600) #\. #\.)
                                                        'string)))
                            'string)))
            (flet ((with (on)
                     (let ((heddle:*class-run-enabled* on))
                       (mapcar (lambda (m) (list (heddle:match-result-start m) (heddle:match-result-end m)
                                                 (heddle:match-result-groups m)))
                               (heddle:xpath-regex-scan-all (compiled p :backend :thompson :case-insensitive ci) s)))))
              (incf checks)
              (let ((on (with t)) (off (with nil)))
                (unless (or first-diff (equalp on off))
                  (setf first-diff (list p ci s on off)))))))
        (check (format nil "class ranges: class run on = off over ~d long inputs" checks) nil first-diff)
        ;; the probe: over CJK every character is a candidate for \d, so
        ;; the calls move nothing and the run drops its ranges; over prose
        ;; with a number a sentence they move ~40 and it keeps them
        (check (format nil "class ranges: the probe drops them over CJK, keeps them over prose~:[ (no NEON: none to drop)~;~]" neon)
               (if neon '(nil t) '(nil nil))
               (flet ((kept (text)
                        (let ((cr (compiled "\\d+" :backend :thompson)))
                          (dotimes (i 3) (heddle:xpath-regex-scan-all cr text))
                          (and (heddle::cr-ranges (heddle::compiled-thompson-regex-class-run cr)) t))))
                 (list (kept (coerce (loop for i below 6000 collect (if (zerop (mod i 6)) #\Space #\中)) 'string))
                       (kept (format nil "~{the quick brown fox ~d jumps over the lazy dog. ~}"
                                     (loop for i below 400 collect i))))))))))

(defun test-replace-in-place ()
  "fn:replace builds its answer in one string (%REPLACE-MATCHES): the same
   answer as through streams, a gap and an APPLY-REPLACEMENT at a time, for
   both engines, with groups that took no part, $0, escapes, empty matches,
   text past ASCII and a base string, and pieces short and long."
  (let ((rs (host:seed-random-state 83)) (checks 0) (first-diff nil))
    (flet ((pick (seq) (elt seq (random (length seq) rs)))
           (by-streams (cr input replacement)
             (let* ((groups (let ((table (and (typep cr 'heddle::compiled-thompson-regex)
                                              (heddle::tp-capture-table (heddle::compiled-thompson-regex-program cr)))))
                              (cond (table (heddle::capture-table-group-count table))
                                    ((typep cr 'heddle:compiled-nfa-regex) (heddle::compiled-nfa-regex-num-groups cr))
                                    (t 0))))
                    (parts (heddle:parse-replacement-parts replacement groups))
                    (matches (heddle:xpath-regex-scan-all cr input)))
               (if (null matches)
                   input
                   (with-output-to-string (out)
                     (let ((pos 0))
                       (dolist (m matches)
                         (write-string input out :start pos :end (heddle:match-result-start m))
                         (write-string (heddle:apply-replacement parts input m) out)
                         (setf pos (heddle:match-result-end m)))
                       (write-string input out :start pos)))))))
      (dotimes (k 600)
        (let* ((p (pick '("\\d+" "(\\d)(\\d)?" "([a-z]+)|(\\d+)" "a*" "(é+)(x?)" "([^ ]+) ([^ ]+)" "x" "(b)(c)?(d)?"
                         ;; pieces either side of the 16 characters below
                         ;; which a piece is copied a character at a time
                         "([^1]+)1" "(\\D+)(\\d)" "1([^.]*)")))
               (r (pick '("#" "$0" "[$1]" "$2$1" "\\$1" "\\\\" "" "<$1|$2|$3>" "é$0é" "$10")))
               (backend (pick '(:thompson :native)))
               (s (coerce (loop repeat (random (pick '(40 120)) rs) collect (pick "ab c1 23 éxbcd中.")) 'string))
               (s (if (and (zerop (random 4 rs)) (every (lambda (c) (< (char-code c) 128)) s))
                      (coerce s 'simple-base-string)
                      s))
               (cr (ignore-errors (compiled p :backend backend))))
          (when cr
            (let ((new (handler-case (heddle:xpath-regex-replace-all cr s r) (error (e) (list :error (type-of e)))))
                  (old (handler-case (by-streams cr s r) (error (e) (list :error (type-of e))))))
              (incf checks)
              (unless (or first-diff (equal new old))
                (setf first-diff (list p r backend s new old)))))))
      (check (format nil "replace in place = through streams over ~d replacements" checks) nil first-diff))))

(defun test-dfa-vec ()
  "The anchored DFA's match-p walks its states' vectors once it is warm
   (%DFA-MAKE-VEC): the same answers as the Pike VM, ASCII and past it, and
   the same when a state reached has no vector and the loop goes on by
   %DFA-STEP."
  (let ((heddle:*regex-backend* :thompson) (heddle:*dfa-enabled* t) (heddle:*dfa-warm-work* 0)
        (heddle:*alphabet-compression* t)
        (rs (host:seed-random-state 89)) (checks 0) (first-diff nil))
    (check "dfa vec: a warm anchored regex's start state has one" t
           (let ((cr (compiled "^\\d{4}-\\d{2}$" :backend :thompson)))
             (heddle:xpath-regex-match-p cr "2026-10")
             (and (heddle::dfas-vec (heddle::compiled-thompson-regex-dfa-start cr)) t)))
    (flet ((pick (seq) (elt seq (random (length seq) rs)))
           (pike (cr s) (let ((heddle:*dfa-enabled* nil) (heddle:*search-dfa-enabled* nil))
                          (heddle:xpath-regex-match-p cr s))))
      (dotimes (k 150)
        ;; each pattern with a string it matches: the inputs are that string,
        ;; one character changed, cut short, one longer, or random — random
        ;; alone almost never matches, and a wrong step changes no answer
        (let* ((pair (pick '(("^\\d{4}-\\d{2}-\\d{2}$" "2026-10-09") ("^\\p{L}+$" "καλημέρα") ("^[a-c]*b$" "abcab")
                             ("^(ab|a)c?$" "abc") ("^\\w+@\\w+$" "bob@example") ("^é+x$" "ééx")
                             ("^[^,]{2,4}$" "a中c") ("^a" "abc") ("^(a|b)*abb$" "babb")
                             ("^\\s*\\d+\\s*$" " 12 ") ("^\\d*" "12"))))
               (p (first pair))
               (seed (second pair))
               (cr (compiled p :backend :thompson))
               (strip (zerop (random 3 rs))))
          (dotimes (q 6)
            (let ((s (let ((c (pick "ab c12-é中x@,0")) (n (length seed)))
                       (case (random 5 rs)
                         (0 seed)
                         (1 (if (zerop n) (string c)
                                (let ((s (copy-seq seed))) (setf (char s (random n rs)) c) s)))
                         (2 (subseq seed 0 (random (1+ n) rs)))
                         (3 (concatenate 'string seed (string c)))
                         (t (coerce (loop repeat (random 14 rs) collect (pick "ab c12-é中x@,0")) 'string))))))
              (heddle:xpath-regex-match-p cr s)
              ;; now and then a state with no vector: every state the table
              ;; holds loses its own, and the start's cached steps go
              (when strip
                (let ((table (heddle::compiled-thompson-regex-dfa-states cr))
                      (start (heddle::compiled-thompson-regex-dfa-start cr)))
                  (when table
                    (maphash (lambda (key st) (declare (ignore key))
                               (unless (eq st start) (setf (heddle::dfas-vec st) nil)))
                             table))
                  (when (and start (heddle::dfas-vec start))
                    (let ((v (heddle::dfas-vec start)))
                      (dotimes (j (- (length v) 2)) (setf (svref v j) nil))))))
              (let ((got (heddle:xpath-regex-match-p cr s)) (want (pike cr s)))
                (incf checks)
                (unless (or first-diff (eq (and got t) (and want t)))
                  (setf first-diff (list p s got want strip))))))))
      (check (format nil "dfa vec: match-p = the Pike VM over ~d inputs" checks) nil first-diff))))

(defun test-onepass-vec ()
  "One-pass walks its states' vectors once warm (%ONEPASS-MAKE-VEC): the
   same span and groups as the Pike VM, with steps that stop, that are
   ambiguous (a fallback), whose writes need a copy, and with a state
   reached that has no vector."
  (let ((heddle:*regex-backend* :thompson) (heddle:*onepass-enabled* t) (heddle:*dfa-warm-work* 0)
        (heddle:*alphabet-compression* t) (heddle:*class-run-enabled* nil)
        (rs (host:seed-random-state 97)) (checks 0) (first-diff nil))
    (check "onepass vec: a warm one-pass state has one" t
           (let ((cr (compiled "^(\\d{4})-(\\d{2})$" :backend :thompson)))
             (heddle:xpath-regex-scan cr "2026-10")
             (let ((table (heddle::compiled-thompson-regex-onepass cr)))
               (and (vectorp table)
                    (some (lambda (st) (and st (heddle::ops-vec st) t)) table)))))
    (flet ((pick (seq) (elt seq (random (length seq) rs)))
           (pike (cr s) (let ((heddle:*onepass-enabled* nil) (heddle:*search-dfa-enabled* nil)
                              (heddle:*bounded-backtracker-enabled* nil) (heddle:*tracked-enabled* nil))
                          (let ((m (heddle:xpath-regex-scan cr s)))
                            (and m (list (heddle:match-result-start m) (heddle:match-result-end m)
                                         (heddle:match-result-groups m))))))
           (got (cr s) (let ((m (heddle:xpath-regex-scan cr s)))
                         (and m (list (heddle:match-result-start m) (heddle:match-result-end m)
                                      (heddle:match-result-groups m))))))
      (dotimes (k 150)
        (let* ((pair (pick '(("^(\\d{4})-(\\d{2})-(\\d{2})$" "2026-10-09") ("^(\\w+)\\s(\\w+)$" "ab cd")
                             ("^([a-z]+)@([a-z]+)\\.([a-z]{2,})$" "bob@ex.com") ("^(a|ab)(c|bcd)$" "abcd")
                             ("^((a)b)+c$" "ababc") ("^(é+)(x?)$" "ééx") ("^(\\d+)(\\.\\d+)?$" "12.5")
                             ("^([^,]+),([^,]*)$" "a,b") ("^(x)?(y)?z$" "xyz"))))
               (p (first pair))
               (seed (second pair))
               (cr (compiled p :backend :thompson))
               (strip (zerop (random 3 rs))))
          (dotimes (q 6)
            (let ((s (let ((c (pick "abc d12.-é@x,yz")) (n (length seed)))
                       (case (random 5 rs)
                         (0 seed)
                         (1 (let ((s (copy-seq seed))) (setf (char s (random n rs)) c) s))
                         (2 (subseq seed 0 (random (1+ n) rs)))
                         (3 (concatenate 'string seed (string c)))
                         (t (coerce (loop repeat (random 12 rs) collect (pick "abc d12.-é@x,yz")) 'string))))))
              (got cr s)
              ;; now and then every state loses its vector but the start's,
              ;; and the start's cached steps go
              (when strip
                (let ((table (heddle::compiled-thompson-regex-onepass cr)))
                  (when (vectorp table)
                    (loop for st across table
                          for first = t then nil
                          when st
                            do (let ((v (heddle::ops-vec st)))
                                 (when v
                                   (dotimes (j (- (length v) 2)) (setf (svref v j) nil))))
                               (unless (eq st (aref table (+ (* 4 (heddle::tp-start (heddle::compiled-thompson-regex-program cr))) 2)))
                                 (setf (heddle::ops-vec st) nil))))))
              (let ((a (got cr s)) (b (pike cr s)))
                (incf checks)
                (unless (or first-diff (equalp a b))
                  (setf first-diff (list p s a b strip))))))))
      (check (format nil "onepass vec: scan = the Pike VM over ~d inputs" checks) nil first-diff))))

(defun test-onepass-context-walk ()
  "One-pass with context asserts walks its states' TRANS from step to step
   once warm (%ONEPASS-RUN-CONTEXT): every match and group the same as the
   Pike VM's over multi-line inputs, and the same when the steps lose the
   next state's vector and it goes on through the state."
  (let ((heddle:*regex-backend* :thompson) (heddle:*onepass-enabled* t) (heddle:*dfa-warm-work* 0)
        (heddle:*alphabet-compression* t) (heddle:*class-run-enabled* nil)
        (rs (host:seed-random-state 101)) (checks 0) (first-diff nil))
    (flet ((pick (seq) (elt seq (random (length seq) rs)))
           (all (cr s) (mapcar (lambda (m) (list (heddle:match-result-start m) (heddle:match-result-end m)
                                                 (heddle:match-result-groups m)))
                               (heddle:xpath-regex-scan-all cr s))))
      (dotimes (k 120)
        (let* ((pair (pick '(("^\\s*(\\w+):" "  entry1: v
 x2: w
") ("^(\\d+)$" "12
345
x
") ("^(a|ab)(c|bcd)$" "abcd
ac
") ("^(\\w+)\\s(\\w*)$" "ab cd
é 
") ("^([a-z]+)=(\\d*)" "a=1
bc=
=2
")
                             ;; an accept mid-walk the walk then gives up on
                             ("^(\\d+)(x\\d)?" "12x3
12xa
1x
"))))
               (p (first pair))
               (seed (second pair))
               (cr (compiled p :backend :thompson :multiline t))
               (strip (zerop (random 3 rs))))
          (dotimes (q 5)
            (let ((s (let ((c (pick (coerce (list #\a #\b #\Space #\1 #\: #\= #\Newline #\Return #\é #\x #\c #\d) 'string)))
                           (n (length seed)))
                       (case (random 4 rs)
                         (0 seed)
                         (1 (let ((s (copy-seq seed))) (setf (char s (random n rs)) c) s))
                         (2 (concatenate 'string seed seed (string c)))
                         (t (coerce (loop repeat (random 30 rs)
                                          collect (pick (coerce (list #\a #\b #\Space #\1 #\: #\= #\Newline #\é #\c #\d) 'string)))
                                    'string))))))
              (all cr s)
              ;; now and then no step knows the vector after it
              (when strip
                (let ((table (heddle::compiled-thompson-regex-onepass cr)))
                  (when (vectorp table)
                    (loop for st across table
                          when (and st (typep st 'heddle::onepass-cstate) (heddle::opc-trans st))
                            do (loop for step across (heddle::opc-trans st)
                                     when (typep step 'heddle::onepass-cstep)
                                       do (setf (heddle::opk-next-vec step) nil))))))
              (let ((a (all cr s))
                    (b (let ((heddle:*onepass-enabled* nil) (heddle:*search-dfa-enabled* nil)
                             (heddle:*bounded-backtracker-enabled* nil) (heddle:*tracked-enabled* nil))
                         (all cr s))))
                (incf checks)
                (unless (or first-diff (equalp a b))
                  (setf first-diff (list p s a b strip))))))))
      (check (format nil "onepass context walk: scan-all = the Pike VM over ~d inputs" checks) nil first-diff))))

(defun test-newline-only ()
  "In multiline mode a line breaks at a newline, #x0A, only (F&O 3.1
   §5.6.2.1): a lone return begins and ends no line, and \\r\\n breaks by
   its \\n. On every engine, cold and warm, through every door: match-p,
   scan, scan-all and replace."
  (let ((cr (string #\Return)) (nl (string #\Newline)))
    (flet ((s (&rest parts) (apply #'concatenate 'string parts)))
      (dolist (backend '(:thompson :native))
        (dolist (warm '(nil t))
          (let ((heddle:*regex-backend* backend)
                (heddle:*dfa-warm-work* (if warm 0 4096)))
            (flet ((m (p in) (and (heddle:xpath-regex-match-p (compiled p :backend backend :multiline t) in) t))
                   (spans (p in) (mapcar (lambda (x) (list (heddle:match-result-start x) (heddle:match-result-end x)
                                                           (heddle:match-result-groups x)))
                                         (heddle:xpath-regex-scan-all (compiled p :backend backend :multiline t) in))))
              (check (format nil "newline only (~(~a~)~:[~;, warm~]): ^ and $ beside \\r, \\n, \\r\\n" backend warm)
                     '(nil t nil nil t t nil nil)
                     (list (m "^b" (s "a" cr "b"))
                           (m "^b" (s "a" nl "b"))
                           (m "a$" (s "a" cr "b"))
                           (m "a$" (s "a" cr nl "b"))
                           (m "^b" (s "a" cr nl "b"))
                           (m "a\\r$" (s "a" cr nl "b"))
                           (m "^\\s*b" (s "x" cr " b"))
                           (m "^$" (s "a" cr cr "b"))))
              (check (format nil "newline only (~(~a~)~:[~;, warm~]): scan-all, a line per newline" backend warm)
                     '((0 2 #(nil (0 . 2))) (6 8 #(nil (6 . 8))))
                     (spans "^(\\w+)" (s "ab" cr "cd" nl "ef")))
              (check (format nil "newline only (~(~a~)~:[~;, warm~]): replace" backend warm)
                     (s "[ab]" cr "cd" nl "[ef]" cr)
                     (heddle:xpath-regex-replace-all (compiled "^(\\w+)" :backend backend :multiline t)
                                                     (s "ab" cr "cd" nl "ef" cr) "[$1]")))))))
    ;; the reverse search DFA's mirrors of ^ and $ (CHECK-ASSERT's :REV-*):
    ;; a $ or ^ beside a literal \r or \n inside the match, which only the
    ;; reverse pass reads once the forward pass has found the end
    (let ((heddle:*regex-backend* :thompson) (heddle:*dfa-warm-work* 0) (heddle:*search-dfa-enabled* t))
      (check "newline only: the reverse DFA's ^ and $ beside \\r and \\n"
             '(((1 3)) ((0 3)) ((1 2)) ((0 2)))
             (loop for (p in) in (list (list "(a$)?\\rb" (format nil "a~cb" #\Return))
                                       (list "(a$)?\\nb" (format nil "a~%b"))
                                       (list "(\\r^)?b" (format nil "~cb" #\Return))
                                       (list "(\\n^)?b" (format nil "~%b")))
                   collect (let ((c (compiled p :backend :thompson :multiline t)))
                             (dotimes (i 3) (heddle:xpath-regex-scan-all c in))
                             (mapcar (lambda (x) (list (heddle:match-result-start x) (heddle:match-result-end x)))
                                     (heddle:xpath-regex-scan-all c in))))))
    ;; every engine and door agrees over inputs thick with \r and \n
    (let ((rs (host:seed-random-state 103)) (checks 0) (first-diff nil))
      (flet ((pick (seq) (elt seq (random (length seq) rs))))
        (dotimes (k 200)
          (let* ((p (pick '("^(\\w+)" "(\\w+)$" "^\\s*(\\d+)" "^$" "^(a|b)c?$" "(x)$" "^[^\\n]+$" "^.")))
                 (s (coerce (loop repeat (random 20 rs)
                                  collect (pick (coerce (list #\a #\b #\c #\x #\1 #\Space #\Newline #\Return #\Return) 'string)))
                            'string))
                 (answers (loop for (backend warm) in '((:native nil) (:thompson nil) (:thompson t))
                                collect (let ((heddle:*regex-backend* backend) (heddle:*dfa-warm-work* (if warm 0 4096)))
                                          (let ((c (compiled p :backend backend :multiline t)))
                                            (dotimes (i 3) (heddle:xpath-regex-scan-all c s))
                                            (list (heddle:xpath-regex-match-p c s)
                                                  (mapcar (lambda (x) (list (heddle:match-result-start x) (heddle:match-result-end x)))
                                                          (heddle:xpath-regex-scan-all c s))))))))
            (incf checks)
            (unless (or first-diff (every (lambda (a) (equal a (first answers))) answers))
              (setf first-diff (list p s answers)))))
        (check (format nil "newline only: :native = :thompson cold = warm over ~d inputs" checks) nil first-diff)))))

(defun test-literal-set ()
  "An alternation of plain literals finds them by Teddy (simd-literals.lisp)
   where NEON is: which patterns make a set; %LITERAL-SET-FIND = the
   leftmost-first answer by hand, past ASCII and past 255 too; and the set
   on = off through match-p, scan-all and replace."
  (let ((neon (and (member :heddle-simd *features*) (member :arm64 *features*) t))
        (heddle:*regex-backend* :thompson) (heddle:*literal-set-enabled* t)
        ;; a set is built once its regex is warm (%LITERAL-SET-FOR)
        (heddle:*dfa-warm-work* 0))
    (check (format nil "literal set: only an alternation of plain literals, whole or group 1~:[ (none: no NEON)~;~]" neon)
           ;; case-insensitive, a literal is its spellings: a single one makes a
           ;; set when it has more than one (the plain one has the prefix
           ;; prefilter)
           (if neon '(t t t t nil nil nil nil nil t t nil nil) (make-list 13 :initial-element nil))
           (mapcar (lambda (args)
                     (let ((cr (apply #'compiled (first args) :backend :thompson (rest args))))
                       (heddle:xpath-regex-match-p cr "x")
                       (and (heddle::%literal-set-for cr) t)))
                   '(("alpha|bravo") ("(alpha|bravo)") ("a|b") ("ab|c|déf") ("(a|b)c") ("a|b*")
                     ("^(a|b)") ("((a)|b)") ("a|[bc]") ("ab|cd" :case-insensitive t)
                     ("σοφία" :case-insensitive t) ("abc") ("123" :case-insensitive t))))
    (let ((rs (host:seed-random-state 107)) (checks 0) (first-diff nil)
          (pool (coerce (list #\a #\b #\c #\é #\中 (code-char 255) (code-char 256) (code-char #x1F600) #\Space) 'string)))
      (flet ((pick (seq) (elt seq (random (length seq) rs)))
             (word (n) (coerce (loop repeat n collect (elt pool (random (length pool) rs))) 'string)))
        (when neon
          (dotimes (k 1500)
            (let* ((lits (remove-duplicates (loop repeat (+ 2 (random 12 rs)) collect (word (1+ (random 5 rs)))) :test #'string=))
                   (ls (heddle::%make-literal-set lits nil))
                   (s (word (random 90 rs)))
                   (s (if (and (zerop (random 5 rs)) (every (lambda (c) (< (char-code c) 128)) s)) (coerce s 'simple-base-string) s))
                   (start (random (1+ (length s)) rs))
                   (end (+ start (random (1+ (- (length s) start)) rs)))
                   (naive (loop for j from start below end
                                for li = (position-if (lambda (l) (and (<= (+ j (length l)) end) (string= l s :start2 j :end2 (+ j (length l)))))
                                                      lits)
                                when li return (list j li))))
              (when (and ls (> (length lits) 1))
                (incf checks)
                (let ((got (multiple-value-list (heddle::%literal-set-find ls s start end))))
                  (unless (or first-diff (equal (if (first got) got nil) naive))
                    (setf first-diff (list lits s start end got naive))))))))
        (check (format nil "literal set: find = leftmost-first by hand over ~d searches" checks) nil first-diff)
        (setf checks 0 first-diff nil)
        (dotimes (k 150)
          (let* ((lits (remove-duplicates (loop repeat (+ 2 (random 8 rs)) collect (word (1+ (random 4 rs)))) :test #'string=))
                 (p (format nil (pick '("~{~a~^|~}" "(~{~a~^|~})")) lits))
                 (s (word (+ 10 (random 80 rs)))))
            (when (ignore-errors (compiled p :backend :thompson))
              (flet ((answers (on)
                       (let ((heddle:*literal-set-enabled* on) (cr (compiled p :backend :thompson)))
                         (list (heddle:xpath-regex-match-p cr s)
                               (mapcar (lambda (m) (list (heddle:match-result-start m) (heddle:match-result-end m)
                                                         (heddle:match-result-groups m)))
                                       (heddle:xpath-regex-scan-all cr s))
                               (heddle:xpath-regex-replace-all cr s "<$0>")))))
                (incf checks)
                (let ((on (answers t)) (off (answers nil)))
                  (unless (or first-diff (equalp on off))
                    (setf first-diff (list p s on off))))))))
        (check (format nil "literal set: on = off over ~d patterns" checks) nil first-diff)
        ;; case-insensitive: a literal's spellings, by the compiler's charsets
        ;; (σ and Σ, k and the Kelvin sign, İ, ß), over text of all of them
        (setf checks 0 first-diff nil)
        (let ((ci-pool (coerce (list #\σ #\Σ #\ς #\ο #\Ο #\k #\K (code-char #x212A) #\İ #\i #\I #\ß #\a #\A #\Space) 'string)))
          (flet ((ci-word (n) (coerce (loop repeat n collect (elt ci-pool (random (length ci-pool) rs))) 'string)))
            (dotimes (k 120)
              (let* ((lits (remove-duplicates (loop repeat (1+ (random 4 rs)) collect (ci-word (1+ (random 4 rs)))) :test #'string=))
                     (p (format nil (pick '("~{~a~^|~}" "(~{~a~^|~})")) lits))
                     (s (ci-word (+ 10 (random 80 rs)))))
                (when (ignore-errors (compiled p :backend :thompson :case-insensitive t))
                  (flet ((answers (on)
                           (let ((heddle:*literal-set-enabled* on) (cr (compiled p :backend :thompson :case-insensitive t)))
                             (list (heddle:xpath-regex-match-p cr s)
                                   (mapcar (lambda (m) (list (heddle:match-result-start m) (heddle:match-result-end m)
                                                             (heddle:match-result-groups m)))
                                           (heddle:xpath-regex-scan-all cr s))))))
                    (incf checks)
                    (let ((on (answers t)) (off (answers nil)))
                      (unless (or first-diff (equalp on off))
                        (setf first-diff (list p s on off))))))))))
        (check (format nil "literal set: case-insensitive on = off over ~d patterns" checks) nil first-diff)))))

(defun test-alphabet-low ()
  "An alphabet's octet per code point below +ALPHABET-LOW-LIMIT+ (ALPHA-LOW):
   CHAR-CLASS-ID = the alphabet's own search at every code below the
   limit, over alphabets of random charsets reaching past it; and the
   octets kept exactly when the classes fit one."
  (let ((rs (host:seed-random-state 109)) (checks 0) (first-diff nil))
    (dotimes (k 40)
      (let* ((n (if (zerop (mod k 10)) 300 (1+ (random 12 rs))))
             (charsets (loop repeat n
                             collect (heddle::charset-from-pairs
                                      (loop repeat (1+ (random 3 rs))
                                            collect (let ((a (random 2100 rs))) (cons a (+ a (random 40 rs))))))))
             (alphabet (heddle::build-alphabet charsets)))
        (dotimes (code heddle::+alphabet-low-limit+)
          (incf checks)
          (let ((got (heddle::char-class-id alphabet (code-char code)))
                (want (heddle::%alphabet-search alphabet code)))
            (unless (or first-diff (eql got want))
              (setf first-diff (list k n code got want)))))
        (unless (or first-diff
                    (eq (and (heddle::alpha-low alphabet) t) (<= (heddle::alpha-count alphabet) 256)))
          (setf first-diff (list :low k (heddle::alpha-count alphabet))))))
    (check (format nil "alphabet octets: class = search at ~d code points" checks) nil first-diff)))

(defun test-octet-match ()
  "XPATH-REGEX-MATCH-RANGE-P over UTF-8 octets where they lie
   (%MATCH-P-OCTETS): the string's answer, for anchored and unanchored
   patterns, one to four octets a character, a range inside a longer
   buffer, the flag off, and a range that cuts a sequence short (which the
   decoder answers, as before)."
  (let ((heddle:*regex-backend* :thompson) (heddle:*dfa-warm-work* 0) (heddle:*octet-match-enabled* t)
        (heddle:*search-dfa-enabled* t) (heddle:*dfa-enabled* t) (heddle:*alphabet-compression* t)
        (rs (host:seed-random-state 113)) (checks 0) (handled 0) (first-diff nil))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (pattern ()
               (format nil "~a~{~a~}~a" (pick '("" "" "^"))
                       (loop repeat (1+ (random 3 rs))
                             collect (pick '("\\d+" "\\p{L}+" "[a-z]" "é" "中" "(x|y)" "\\w*" "." "😀" "\\s" "a?"
                                             "foo" "γνώ" "@" "b{2}")))
                       (pick '("" "" "$"))))
             (input () (coerce (loop repeat (random 40 rs) collect (pick "ab1 xé中文😀Σ-foγνώ@b")) 'string)))
      (dotimes (k 250)
        (let* ((p (pattern))
               (flags (list :multiline (zerop (random 5 rs)) :case-insensitive (zerop (random 6 rs))))
               (cr (ignore-errors (apply #'compiled p :backend :thompson flags))))
          (when cr
            (dotimes (q 6)
              (let* ((s (input))
                     (expected (and (heddle:xpath-regex-match-p cr s) t))
                     (o (%octets s))
                     (n (length o))
                     ;; the same octets inside a longer buffer
                     (lead (%octets (pick '("" "x" "é中" "😀"))))
                     (wide (concatenate '(simple-array (unsigned-byte 8) (*)) lead o (%octets "中a")))
                     (got (and (heddle:xpath-regex-match-range-p cr o 0 n) t))
                     (inside (and (heddle:xpath-regex-match-range-p cr wide (length lead) (+ (length lead) n)) t))
                     (off (let ((heddle:*octet-match-enabled* nil)) (and (heddle:xpath-regex-match-range-p cr o 0 n) t))))
                (incf checks)
                (when (nth-value 1 (heddle::%match-p-octets cr o 0 n)) (incf handled))
                (unless (or first-diff (and (eq got expected) (eq inside expected) (eq off expected)))
                  (setf first-diff (list p flags s expected got inside off))))))))
      (check (format nil "octet match: range = string over ~d inputs" checks) nil first-diff)
      (check "octet match: most of them matched as octets, not decoded" t (> handled (* 3/4 checks))))
    ;; a range ending inside a sequence: answered in place, the cut sequence
    ;; read as the decoder reads it (one U+FFFD, no letter)
    (check "octet match: a sequence cut short is read in place as the decoder reads it" '(nil t)
           (let* ((cr (compiled "\\w+\\p{Lo}" :backend :thompson)) (o (%octets "ab中")))
             (heddle:xpath-regex-match-p cr "ab中")
             (multiple-value-list (heddle::%match-p-octets cr o 0 (1- (length o))))))))

(defun test-octet-set ()
  "A literal set over UTF-8 octets (OCTET-SET, simd-literals.lisp): where it
   reads each literal; %OCTET-SET-FIND = the leftmost literal by hand; and a
   literal alternation's match-p over octets = over the string, in ASCII,
   Greek, CJK and case-insensitively."
  (let ((neon (and (member :heddle-simd *features*) (member :arm64 *features*) t))
        (rs (host:seed-random-state 127)) (checks 0) (first-diff nil))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (octets (s) (host:string-to-octets s :external-format :utf-8))
             (word (pool n) (coerce (loop repeat n collect (pick pool)) 'string)))
      ;; ASCII literals read their first three octets; a script's lead
      ;; octets are passed over for its continuations; a short literal
      ;; bounds them all
      (check "octet set: offsets — leading for ASCII, continuations for Greek, inside the shortest"
             '((0 1 2) (1 3 5) (0 1) (1 2 4))
             (mapcar (lambda (strings) (heddle::%os-offsets (map 'vector #'octets strings)))
                     '(("alpha" "bravo") ("σοφός" "γνῶσις") ("ab" "cde") ("中文字" "日本語"))))
      (let ((pool (coerce (list #\a #\b #\c #\σ #\Σ #\ο #\中 #\文 (code-char 255) (code-char #x1F600) #\Space) 'string)))
        (dotimes (k 1500)
          (let* ((lits (remove-duplicates (loop repeat (+ 2 (random 12 rs)) collect (word pool (1+ (random 5 rs))))
                                          :test #'string=))
                 (os (heddle::%make-octet-set lits))
                 (needles (mapcar #'octets lits))
                 (buffer (octets (word pool (random 90 rs))))
                 (start (random (1+ (length buffer)) rs))
                 (end (+ start (random (1+ (- (length buffer) start)) rs)))
                 (naive (loop for j from start below end
                              for li = (position-if (lambda (n) (and (<= (+ j (length n)) end)
                                                                    (not (mismatch n buffer :start2 j :end2 (+ j (length n))))))
                                                    needles)
                              when li return (list j li)))
                 (got (multiple-value-list (heddle::%octet-set-find os buffer start end))))
            (incf checks)
            (unless (or first-diff (equal (if (first got) got nil) naive))
              (setf first-diff (list lits start end got naive))))))
      (check (format nil "octet set: find = the leftmost literal by hand over ~d searches" checks) nil first-diff)
      (setf checks 0 first-diff nil)
      (let ((heddle:*regex-backend* :thompson) (heddle:*dfa-warm-work* 0) (heddle:*octet-match-enabled* t)
            (heddle:*literal-set-enabled* t) (handled 0))
        (dotimes (k 200)
          (let* ((pool (pick (list "abcdex " "σοφίαγνω " "中文字日本語 " "aσ中b ")))
                 (lits (remove-duplicates (loop repeat (+ 2 (random 6 rs)) collect (word (remove #\Space pool) (1+ (random 4 rs))))
                                          :test #'string=))
                 (ci (zerop (random 3 rs)))
                 (cr (and (> (length lits) 1)
                          (ignore-errors (compiled (format nil "~{~a~^|~}" lits) :backend :thompson :case-insensitive ci)))))
            (when cr
              (dotimes (q 4)
                (let* ((s (word pool (+ 10 (random 80 rs)))) (o (octets s)))
                  (incf checks)
                  (unless (or first-diff
                              (eq (and (heddle:xpath-regex-match-p cr s) t)
                                  (and (heddle:xpath-regex-match-range-p cr o 0 (length o)) t)))
                    (setf first-diff (list lits ci s)))
                  ;; asked after the match, which warms the regex
                  (when (nth-value 1 (heddle::%match-p-octets cr o 0 (length o))) (incf handled)))))))
        (check (format nil "octet set: an alternation's match-p over octets = over the string, ~d inputs" checks)
               nil first-diff)
        (check (format nil "octet set: they were matched as octets~:[ (not here: no NEON, so no literal set)~;~]" neon)
               t (or (not neon) (> handled (* 3/4 checks))))))))

(defun test-neon-load ()
  "%NEON-OCTETS and %NEON-CHARS (simd-load.lisp) load a register by an
   sb-simd internal, unchecked, where this SBCL has it. Held here: the
   same lanes as sb-simd's checked accessors at every index a search may
   ask; the internal chosen when the compiler knows it, and the accessor,
   with one style warning a name, when it knows no such name; and THE
   GUARDS that stand in for sb-simd's check — each entry (%FIND-OCTET,
   %FIND-IN-RANGES, %OCTET-SET-FIND) finding within its vector and
   refusing a range past its end, before its start, or a vector of the
   wrong kind. The loops' own bounds are tried by building with
   :HEDDLE-CHECKED-LOADS, under which this test expects the accessors.
   The forms are read at run time, so this file reads where SB-SIMD-NEON
   is not."
  (let ((neon (and (member :heddle-simd *features*) (member :arm64 *features*) t))
        (rs (host:seed-random-state 211)))
    (when neon
      (flet ((fn (text)
               ;; a missing primitive is said at compile time; here it is asked for
               (handler-bind ((style-warning #'muffle-warning))
                 (compile nil (read-from-string text))))
             (head (form)
               (handler-bind ((style-warning #'muffle-warning))
                 (symbol-name (first (macroexpand form))))))
        (let ((octets-raw (fn "(lambda (v i) (declare (type (simple-array (unsigned-byte 8) (*)) v) (type fixnum i))
                                 (multiple-value-list (sb-simd-neon:u8.16-values (heddle::%neon-octets v i))))"))
              (octets-checked (fn "(lambda (v i) (multiple-value-list (sb-simd-neon:u8.16-values (sb-simd-neon:u8.16-aref v i))))"))
              ;; as an sb-simd without the primitive would load
              (octets-fallback (fn "(lambda (v i) (declare (type (simple-array (unsigned-byte 8) (*)) v) (type fixnum i))
                                      (multiple-value-list (sb-simd-neon:u8.16-values (heddle::%neon-load \"%NO-SUCH-LOAD\" \"U8.16-AREF\" v i))))"))
              (chars-raw (fn "(lambda (s i) (declare (type (simple-array character (*)) s) (type fixnum i))
                                (multiple-value-list (sb-simd-neon:u32.4-values (heddle::%neon-chars s i))))"))
              (chars-checked (fn "(lambda (s i) (multiple-value-list (sb-simd-neon:u32.4-values (sb-simd-neon:u32.4-string-ref s i))))"))
              (differ 0) (loads 0))
          (dotimes (k 200)
            (let* ((n (+ 16 (random 80 rs)))
                   (v (make-array n :element-type '(unsigned-byte 8)))
                   (s (make-string n)))
              (dotimes (j n)
                (setf (aref v j) (random 256 rs)
                      (schar s j) (code-char (if (zerop (random 3 rs)) (+ #x4E00 (random 4000 rs)) (+ 32 (random 95 rs))))))
              (loop for i from 0 to (- n 16)
                    do (incf loads 2)
                       (unless (equal (funcall octets-raw v i) (funcall octets-checked v i)) (incf differ))
                       (unless (equal (funcall octets-fallback v i) (funcall octets-checked v i)) (incf differ)))
              (loop for i from 0 to (- n 4)
                    do (incf loads)
                       (unless (equal (funcall chars-raw s i) (funcall chars-checked s i)) (incf differ)))))
          (check (format nil "neon load: ~d loads, each the checked accessor's lanes" loads) 0 differ))
        ;; :HEDDLE-CHECKED-LOADS asks for the accessors, to try the loops'
        ;; bounds against their check
        (let ((checked (and (member :heddle-checked-loads *features*) t)))
          (check (format nil "neon load: sixteen octets by sb-simd's ~:[unchecked primitive~;accessor, as asked~]" checked)
                 (if checked "U8.16-AREF" "%U8.16-LOAD") (head '(heddle::%neon-octets b i)))
          (check (format nil "neon load: four characters by sb-simd's ~:[unchecked primitive~;accessor, as asked~]" checked)
                 (if checked "U32.4-STRING-REF" "%U32.4-LOAD-FROM-STRING") (head '(heddle::%neon-chars s i))))
        (check "neon load: the checked accessor, for a primitive sb-simd has not"
               "U8.16-AREF" (head '(heddle::%neon-load "%NO-SUCH-LOAD" "U8.16-AREF" b i)))
        ;; and the compilation is told, once a name
        (setf heddle::*simd-loads-missing*
              (remove "SB-SIMD-NEON::%NO-SUCH-LOAD-EITHER" heddle::*simd-loads-missing* :test #'string=))
        (flet ((told (name)
                 (let ((count 0))
                   (handler-bind ((style-warning (lambda (c) (incf count) (muffle-warning c))))
                     (macroexpand (list 'heddle::%neon-load name "U8.16-AREF" 'b 'i)))
                   count)))
          ;; (not when the accessors were asked for: no primitive is looked for)
          (check "neon load: a missing primitive is a style warning when the form is expanded"
                 (if (member :heddle-checked-loads *features*) 0 1)
                 (told "%NO-SUCH-LOAD-EITHER"))
          (check "neon load: once a name" 0 (told "%NO-SUCH-LOAD-EITHER"))
          (check "neon load: and none for one sb-simd has" 0 (told "%U8.16-LOAD")))
        ;; the loads being unchecked, a routine's entry asks the bounds
        (let ((digits (make-array 2 :element-type '(unsigned-byte 32) :initial-contents '(48 9)))
              (text (coerce "no digit for forty characters and then 7 at last" '(simple-array character (*)))))
          (check "neon load: a class search within its string finds its digit"
                 (position #\7 text) (heddle::%find-in-ranges digits text 0 (length text)))
          (dolist (bounds (list (list 0 (+ (length text) 64)) (list -8 (length text))))
            (check (format nil "neon load: a class search over [~d, ~d) of ~d characters is refused"
                           (first bounds) (second bounds) (length text))
                   :refused
                   (handler-case (progn (heddle::%find-in-ranges digits text (first bounds) (second bounds))
                                        :searched)
                     (error () :refused)))))
        ;; and so do the two octet searches
        (let* ((octets (host:string-to-octets "no at sign for forty octets and then @ at last, and bravo"
                                              :external-format :utf-8))
               (n (length octets))
               (set (heddle::%make-octet-set '("alpha" "bravo"))))
          (check "neon load: an octet search within its buffer finds its octet"
                 (position 64 octets) (heddle::%find-octet 64 octets 0 n))
          (check "neon load: an octet set within its buffer finds its literal"
                 (search (host:string-to-octets "bravo") octets)
                 (nth-value 0 (heddle::%octet-set-find set octets 0 n)))
          (dolist (bounds (list (list 0 (+ n 64)) (list -8 n)))
            (check (format nil "neon load: an octet search over [~d, ~d) of ~d octets is refused"
                           (first bounds) (second bounds) n)
                   :refused
                   (handler-case (progn (heddle::%find-octet 64 octets (first bounds) (second bounds)) :searched)
                     (error () :refused)))
            (check (format nil "neon load: an octet set's over [~d, ~d) of ~d octets is refused"
                           (first bounds) (second bounds) n)
                   :refused
                   (handler-case (progn (heddle::%octet-set-find set octets (first bounds) (second bounds)) :searched)
                     (error () :refused))))
          (check "neon load: an octet set's over octets in no simple vector is refused"
                 :refused
                 (handler-case (progn (heddle::%octet-set-find
                                       set
                                       (make-array n :element-type '(unsigned-byte 8) :adjustable t
                                                     :initial-contents octets)
                                       0 n)
                                      :searched)
                   (error () :refused))))))))

(defun test-x86-load ()
  "%SSE2-CHARS and %AVX-CHARS (simd-load.lisp) on x86-64, as test-neon-load
   for NEON: the same lanes as sb-simd's checked accessors at every index
   a search may ask, the internal chosen where the compiler knows it (the
   accessor under :HEDDLE-CHECKED-LOADS), and %FIND-CHAR, whose entry is
   the guard, finding what POSITION finds from every start. The AVX half
   runs only where the CPU has AVX2, as %FIND-CHAR's own choice does. The
   forms are read at run time, so this file reads where the x86 packages
   are not. Written on arm64, where it does nothing: first run on x86."
  (when (and (member :heddle-simd *features*) (member :x86-64 *features*))
    (flet ((fn (text)
             (handler-bind ((style-warning #'muffle-warning))
               (compile nil (read-from-string text))))
           (head (form)
             (handler-bind ((style-warning #'muffle-warning))
               (symbol-name (first (macroexpand form))))))
      (let ((rs (host:seed-random-state 223))
            (checked (and (member :heddle-checked-loads *features*) t))
            (avx2 (funcall (fn "(lambda () (sb-simd:instruction-set-case (:avx2 t) (:sse2 nil)))"))))
        (dolist (set (list (list "SSE2" 4 t
                                 "(lambda (s i) (declare (type (simple-array character (*)) s) (type fixnum i))
                                    (multiple-value-list (sb-simd-sse2:u32.4-values (heddle::%sse2-chars s i))))"
                                 "(lambda (s i) (multiple-value-list (sb-simd-sse2:u32.4-values (sb-simd-sse2:u32.4-string-ref s i))))"
                                 '(heddle::%sse2-chars s i) "%U32.4-LOAD-FROM-STRING" "U32.4-STRING-REF")
                           (list "AVX" 8 avx2
                                 "(lambda (s i) (declare (type (simple-array character (*)) s) (type fixnum i))
                                    (multiple-value-list (sb-simd-avx:u32.8-values (heddle::%avx-chars s i))))"
                                 "(lambda (s i) (multiple-value-list (sb-simd-avx:u32.8-values (sb-simd-avx:u32.8-string-ref s i))))"
                                 '(heddle::%avx-chars s i) "%U32.8-LOAD-FROM-STRING" "U32.8-STRING-REF")))
          (destructuring-bind (name width run raw-text checked-text form internal accessor) set
            (check (format nil "x86 load: ~a characters by sb-simd's ~:[unchecked internal~;accessor, as asked~]" name checked)
                   (if checked accessor internal) (head form))
            (when run
              (let ((raw (fn raw-text)) (reference (fn checked-text)) (differ 0) (loads 0))
                (dotimes (k 200)
                  (let* ((n (+ 16 (random 80 rs)))
                         (s (make-string n)))
                    (dotimes (j n)
                      (setf (schar s j) (code-char (if (zerop (random 3 rs))
                                                       (+ #x4E00 (random 4000 rs))
                                                       (+ 32 (random 95 rs))))))
                    (loop for i from 0 to (- n width)
                          do (incf loads)
                             (unless (equal (funcall raw s i) (funcall reference s i)) (incf differ)))))
                (check (format nil "x86 load: ~a, ~d loads, each the checked accessor's lanes" name loads)
                       0 differ)))))
        ;; the routines the loads are in, through their guard: every start
        ;; and several ends of a string long enough to take them
        (let ((text (coerce (with-output-to-string (o)
                              (dotimes (i 40) (format o "the quick brown fox ~d jumps over the lazy dog. " i)))
                            '(simple-array character (*))))
              (wrong 0) (asked 0))
          (dolist (ch (list #\@ #\z #\7 #\q #\.))
            (loop for start from 0 below 200 by 3
                  do (dolist (end (list (length text) (- (length text) 5) (+ start 33) (+ start 70)))
                       (when (<= end (length text))
                         (incf asked)
                         (unless (eql (position ch text :start start :end end)
                                      (heddle::%find-char (char-code ch) text start end))
                           (incf wrong))))))
          (check (format nil "x86 load: %FIND-CHAR is POSITION's answer over ~d searches" asked) 0 wrong))))))

(defun test-reads-octets-p ()
  "XPATH-REGEX-READS-OCTETS-P: whether XPATH-REGEX-MATCH-RANGE-P reads a
   regex's input as octets or makes a string of them first. The linear
   engine reads them; a back-reference pattern, the backtracker's, does
   not — and answers the same from octets all the same."
  (let ((linear (heddle:compile-xpath-regex "\\w+@\\w+"))
        (facet (heddle:compile-xpath-regex "^\\d{4}$" :captures nil))
        (backref (heddle:compile-xpath-regex "(a)\\1b"))
        (octets (host:string-to-octets "xx aab yy" :external-format :utf-8)))
    (check "reads octets: a search on the linear engine" t (heddle:xpath-regex-reads-octets-p linear))
    (check "reads octets: an anchored facet" t (heddle:xpath-regex-reads-octets-p facet))
    (check "reads octets: not a back-reference pattern" nil (heddle:xpath-regex-reads-octets-p backref))
    (check "reads octets: which matches from octets through a string, rightly"
           '(t nil)
           (list (and (heddle:xpath-regex-match-range-p backref octets 0 (length octets)) t)
                 (and (heddle:xpath-regex-match-range-p backref octets 0 5) t)))))

(defun test-range-matcher ()
  "XPATH-REGEX-RANGE-MATCHER: its function answers as the string entry does
   for the same text, cold and warm, the value alone and inside a longer
   buffer; with either flag off; from a buffer that is not a simple octet
   vector; for regexes the anchored DFA does not serve; and after the DFA's
   table is cleared beneath it. A warm facet's ASCII value is walked by the
   function itself, with no call to %MATCH-P-OCTETS and no garbage."
  (let ((texts '("" "2026-10-09" "2026-10-0" "2026-10-09x" "x2026-10-09" "12345" "ab" "abc"
                 "abcx" "abcd" "abcdx" "καλημέρα" "καλη9" "2026-10-09é" "é" "日本語" "αβγx"
                 "αβγδ" "αβ" "a😀b" "ab9" "9" "abé"))
        (patterns '("^\\d{4}-\\d{2}-\\d{2}$" "^\\d*$" "^\\p{L}+$" "^(ab|abcd$)" "^(αβ|αβγδ$)"
                    "^[a-c]+" "^.*$" "^\\p{L}+\\d$" "^(abc|ab$)x?$" "^abé$"
                    ;; not the anchored DFA's: a search, a multiline one, a back-reference
                    "\\d\\d" "^ab" "(a)\\1|^(é)\\2|2026"))
        (calls 0) (decoded 0))
    (flet ((yes (x) (and x t))
           (warm (cr) (heddle:xpath-regex-match-p cr (make-string 2000 :initial-element #\a))))
      (let ((checks 0) (first-diff nil))
        (dolist (p patterns)
          (let* ((cr (if (search "\\1" p)
                         (compiled p)
                         (compiled p :backend :thompson :multiline (string= p "^ab"))))
                 (matcher (heddle:xpath-regex-range-matcher cr)))
            (dolist (phase '(:cold :warm :enabled-off :dfa-off :generic))
              (when (eq phase :warm) (warm cr))
              (dolist (text texts)
                (let* ((expected (yes (heddle:xpath-regex-match-p cr text)))
                       (o (%octets text (eq phase :generic)))
                       (n (length o))
                       (lead (%octets "é9"))
                       (wide (concatenate '(simple-array (unsigned-byte 8) (*)) lead (%octets text) (%octets "中a")))
                       (alone nil) (inside nil))
                  (let ((heddle:*octet-match-enabled* (not (eq phase :enabled-off)))
                        (heddle::*dfa-enabled* (not (eq phase :dfa-off))))
                    (setf alone (yes (funcall matcher o 0 n))
                          inside (yes (funcall matcher wide (length lead) (+ (length lead) n)))))
                  (incf checks)
                  (unless (or first-diff (and (eq alone expected) (eq inside expected)))
                    (setf first-diff (list p phase text expected alone inside))))))))
        (check (format nil "range matcher: its function = the string entry over ~d values" checks) nil first-diff))
      ;; a range ending inside a sequence: whatever the range entry answers
      ;; (the decoded string's, read from the value's start, not from where the walk stopped)
      (let* ((cr (compiled "^ab\\p{Lo}?$" :backend :thompson)) (o (%octets "ab中"))
             (matcher (heddle:xpath-regex-range-matcher cr)))
        (warm cr)
        (dotimes (i 2) (funcall matcher o 0 2))  ; its steps over "ab" made
        (check "range matcher: a sequence cut short answered as the range entry answers it"
               (yes (heddle:xpath-regex-match-range-p cr o 0 (1- (length o))))
               (yes (funcall matcher o 0 (1- (length o))))))
      ;; a state that accepts before the value's end, and steps out of it made by another
      ;; walk (the longest-prefix pass steps past an accept): the function stops at the accept
      (let* ((cr (compiled "^[a-c]+" :backend :thompson :captures nil))
             (matcher (heddle:xpath-regex-range-matcher cr)))
        (warm cr)
        (heddle::%dfa-longest-prefix cr "abcx" 0 4)
        (check "range matcher: an accept before the end, though steps beyond it are made" '(t t nil)
               (list (yes (funcall matcher (%octets "abcx") 0 4)) (yes (funcall matcher (%octets "ax") 0 2))
                     (yes (funcall matcher (%octets "xa") 0 2)))))
      ;; a search regex whose anchored DFA another entry has built: not the function's to walk
      (let* ((cr (compiled "\\d\\d" :backend :thompson :captures nil))
             (matcher (heddle:xpath-regex-range-matcher cr)))
        (warm cr)
        (heddle::%dfa-longest-prefix cr "ab12" 0 4)
        (check "range matcher: a search is searched, whatever anchored DFA the regex has" '(t nil)
               (list (yes (funcall matcher (%octets "ab12") 0 4)) (yes (funcall matcher (%octets "ab1") 0 3)))))
      ;; which calls it makes: none of %MATCH-P-OCTETS for a warm facet's ASCII value.
      ;; (Counted with the flags its own walk depends on: without an alphabet a state
      ;; has no vector, and the function asks the range entry every time, rightly. The
      ;; checks above compare answers, under whatever flags the run has set.)
      (let* ((heddle:*alphabet-compression* t) (heddle::*dfa-enabled* t)
             (heddle:*octet-match-enabled* t)
             (cr (compiled "^\\d{4}-\\d{2}-\\d{2}$" :backend :thompson :captures nil))
             (matcher (heddle:xpath-regex-range-matcher cr))
             (date (%octets "2026-10-09")) (bad (%octets "2026-10-0x")) (greek (%octets "2026-10-0λ")))
        (host:encapsulate 'heddle::%match-p-octets 'count-calls
                          (lambda (f &rest args) (incf calls) (apply f args)))
        (host:encapsulate 'heddle::%match-range-decoded 'count-calls
                          (lambda (f &rest args) (incf decoded) (apply f args)))
        (unwind-protect
             (progn
               (check "range matcher: a cold regex is the range entry's to answer" '(t 1)
                      (list (yes (funcall matcher date 0 10)) calls))
               (warm cr)
               (funcall matcher date 0 10)
               (funcall matcher bad 0 10)
               (setf calls 0)
               (check "range matcher: a warm facet's ASCII values walked with no call to %MATCH-P-OCTETS"
                      '(t nil nil 0)
                      (list (yes (funcall matcher date 0 10)) (yes (funcall matcher bad 0 10))
                            (yes (funcall matcher date 0 9)) calls))
               (setf decoded 0)
               (check "range matcher: nor at an octet past 127, the walk handed on, no string decoded" '(nil 0 0)
                      (list (yes (funcall matcher greek 0 (length greek))) calls decoded))
               ;; either flag off: the range entry's to answer, which reads them too
               (check "range matcher: with *OCTET-MATCH-ENABLED* off it asks the range entry" '(t 1)
                      (list (let ((heddle:*octet-match-enabled* nil)) (yes (funcall matcher date 0 10))) calls))
               (check "range matcher: with *DFA-ENABLED* off it asks the range entry" '(t 2)
                      (list (let ((heddle::*dfa-enabled* nil)) (yes (funcall matcher date 0 10))) calls))
               ;; bounds and kinds it will not walk on: the range entry's errors, not a read
               ;; past the vector (the step past a whole date made first, so a walk that
               ;; ran on past the value would answer, not stop to ask)
               (funcall matcher (%octets "2026-10-09x") 0 11)
               (check "range matcher: bounds outside the buffer, or not fixnums, are the range entry's type errors"
                      '(:type-error :type-error :type-error :type-error :type-error :type-error nil)
                      (flet ((ask (start end)
                               (handler-case (yes (funcall matcher date start end))
                                 (type-error () :type-error)
                                 (error () :error))))
                        (list (ask 0 15) (ask -1 10) (ask 0.0 10) (ask 0d0 10) (ask 0 10.0) (ask 0 10d0)
                              (ask 6 4))))
               (setf calls 0)
               ;; the DFA's table cleared beneath it, as %DFA-INTERN clears it when full
               (clrhash (heddle::compiled-thompson-regex-dfa-states cr))
               (setf (heddle::compiled-thompson-regex-dfa-start cr) nil)
               (check "range matcher: the table cleared beneath it: the range entry once, then itself again"
                      '(t 1 t 1)
                      (list (yes (funcall matcher date 0 10)) calls
                            (yes (funcall matcher date 0 10)) calls)))
          (host:unencapsulate 'heddle::%match-p-octets 'count-calls)
          (host:unencapsulate 'heddle::%match-range-decoded 'count-calls))
        (check "range matcher: a warm facet's value conses nothing" t
               (< (%bytes-per-call (lambda () (funcall matcher date 0 10))) 1))))))

(defun test-octet-skip ()
  "The octet search's skip (simd-skip.lisp; %SEARCH-FORWARD-OCTETS' looks).
   %SKIP-OCTETS = the first octet outside a set, found one at a time, for
   random sets, buffers and bounds, and refuses bounds outside its buffer.
   A search state's set (%OCTET-SKIP-FOR) holds what leaves the state where
   it is. A search over octets answers as the string's does with the skip on
   and off, a match standing anywhere in text the skip passes. And the skip
   is taken where it pays, left alone where it does not, and conses nothing."
  (let ((rs (host:seed-random-state 20261010))
        (neon (and (member :heddle-simd *features*) (member :arm64 *features*) t))
        ;; the path measured, on whatever the run's flags: the skip belongs to the
        ;; octet search, which needs a search DFA whose states are keyed by an alphabet
        (heddle:*regex-backend* :thompson) (heddle:*search-dfa-enabled* t)
        (heddle:*alphabet-compression* t) (heddle:*octet-match-enabled* t)
        (heddle:*octet-skip-enabled* t)
        ;; and the string search stepping: it is what the octet search is held
        ;; to here, and its own looks would make the sets this test counts
        (heddle:*string-skip-enabled* nil)
        ;; and no test from a literal, which would answer for some of these
        ;; patterns before the forward search and its skips were reached
        (heddle:*reverse-inner-enabled* nil))
    ;; 1. %SKIP-OCTETS against one octet at a time
    (let ((asked 0) (wrong nil))
      (dotimes (round 300)
        (let* ((bits (make-array 128 :element-type 'bit :initial-element 0))
               (wide (zerop (random 2 rs)))
               (density (nth (random 4 rs) '(2 8 30 100)))
               (n (nth (random 8 rs) '(0 1 15 16 17 70 150 400)))
               (buffer (make-array n :element-type '(unsigned-byte 8))))
          (dotimes (code 128) (when (< (random 100 rs) 60) (setf (sbit bits code) 1)))
          ;; mostly members, so runs are long; the odd octet outside the set, and past 127
          (dotimes (k n)
            (setf (aref buffer k)
                  (cond ((zerop (random density rs)) (random 256 rs))
                        ((and wide (zerop (random 3 rs))) (+ 128 (random 128 rs)))
                        (t (loop for code = (random 128 rs) when (= 1 (sbit bits code)) return code)))))
          (let ((skip (heddle::make-octet-skip bits wide)))
            (flet ((member-p (b) (if (< b 128) (= 1 (sbit bits b)) wide)))
              (dotimes (q 12)
                (let* ((start (random (1+ n) rs)) (end (+ start (random (1+ (- n start)) rs)))
                       (want (or (position-if-not #'member-p buffer :start start :end end) end))
                       (far (heddle::%skip-sixteens skip buffer start end)))
                  (incf asked)
                  ;; FAR and REGISTERS, how far whole registers went, by %SKIP-SIXTEENS
                  ;; itself and as %SKIP-OCTETS used it: never past an octet outside
                  ;; the set, and with NEON up to the register that holds one, or to
                  ;; where fewer than sixteen octets are left
                  (multiple-value-bind (got registers) (heddle::%skip-octets skip buffer start end)
                    (unless (or wrong
                                (and (eql want got)
                                     (eql far registers)
                                     (<= start far want)
                                     (if neon
                                         (or (< (- end far) 16) (< (- want far) 16))
                                         (= far start))))
                      (setf wrong (list n start end wide want got far registers))))))))))
      (check (format nil "octet skip: %SKIP-OCTETS = one octet at a time over ~d ranges, whole registers passed where there are any" asked)
             nil wrong))
    (check "octet skip: %SKIP-OCTETS refuses bounds outside its buffer" '(:error :error 3)
           (let ((skip (heddle::make-octet-skip (make-array 128 :element-type 'bit :initial-element 1) nil))
                 (buffer (%octets "abc")))
             (flet ((ask (start end)
                      (handler-case (heddle::%skip-octets skip buffer start end) (error () :error))))
               (list (ask -1 3) (ask 0 4) (ask 0 3)))))
    ;; 2. a state's set
    (flet ((idle-set (pattern &optional (after #\a))
             ;; the state a search of PATTERN is in after AFTER, a character that begins no match
             (let* ((cr (compiled pattern :backend :thompson :captures nil)))
               (heddle:xpath-regex-match-p cr (make-string 2000 :initial-element after))
               (let* ((sd (heddle::%search-dfas cr))
                      (state (heddle::%sd-step sd (heddle::%sd-initial sd :start) after)))
                 (heddle::%octet-skip-for sd state))))
           (members (skip string) (map 'list (lambda (c) (sbit (heddle::osk-bits skip) (char-code c))) string)))
      (let ((skip (idle-set "\\p{Lu}\\p{Lu}\\d")))
        (check "octet skip: \\p{Lu}\\p{Lu}\\d idles on ASCII but capitals, not on all past ASCII"
               '((1 1 1 1 1 0 0) nil)
               (list (members skip "az 5.AZ") (heddle::osk-wide skip))))
      (let ((skip (idle-set "[A-Z]{3}\\d")))
        (check "octet skip: [A-Z]{3}\\d idles on ASCII but capitals, and on all past ASCII"
               '((1 1 1 1 0 0) t)
               (list (members skip "az 5AZ") (heddle::osk-wide skip))))
      (check "octet skip: é\\d does not idle on all past ASCII" nil (heddle::osk-wide (idle-set "é\\d")))
      (let ((skip (idle-set "\\p{IsBasicLatin}" #\é)))
        (check "octet skip: \\p{IsBasicLatin} idles on no ASCII code and on all past ASCII: a set all the same"
               '(t nil t)
               (and (heddle::octet-skip-p skip)
                    (list t (find 1 (heddle::osk-bits skip)) (heddle::osk-wide skip)))))
      (let ((skip (idle-set "[\\s\\S]")))
        (check "octet skip: a state every character leaves has the empty set" '(nil nil)
               (list (find 1 (heddle::osk-bits skip)) (heddle::osk-wide skip))))
      ;; a state that loops on a character with a match ending there: inside a starred
      ;; class's run, every character of the class. None of them is in the state's set
      (flet ((in-run (pattern ch)
               ;; (values the search DFA, its state after CH) of PATTERN
               (let ((cr (compiled pattern :backend :thompson :captures nil)))
                 (heddle:xpath-regex-match-p cr (make-string 2000 :initial-element #\a))
                 (let ((sd (heddle::%search-dfas cr)))
                   (values sd (heddle::%sd-step sd (heddle::%sd-initial sd :start) ch)))))
             (loops-accepting-p (sd state ch)
               (multiple-value-bind (next accepted) (heddle::%sd-step sd state ch)
                 (and (eq next state) accepted t))))
        (multiple-value-bind (sd state) (in-run "\\P{IsBasicLatin}*" #\é)
          (check "octet skip: in \\P{IsBasicLatin}*'s run every character past ASCII loops, a match ending there, so they do not all stay"
                 '(t t nil nil)
                 (list (loops-accepting-p sd state #\é) (loops-accepting-p sd state #\中)
                       (heddle::%non-ascii-stays-p sd state)
                       (heddle::osk-wide (heddle::%octet-skip-for sd state)))))
        (multiple-value-bind (sd state) (in-run "\\p{IsBasicLatin}*" #\a)
          (check "octet skip: in \\p{IsBasicLatin}*'s run every ASCII code loops, a match ending there, so none is in the set"
                 '(t t nil)
                 (list (loops-accepting-p sd state #\a) (loops-accepting-p sd state #\5)
                       (find 1 (heddle::osk-bits (heddle::%octet-skip-for sd state))))))))
    ;; 3. the search's answers, a match anywhere in what the skip passes
    (let ((asked 0) (wrong nil))
      (dolist (case '(("\\p{Lu}\\p{Lu}\\d" "AB7") ("(ERROR|WARN) \\d" "WARN 3") ("[A-Z]{3}\\d" "XYZ1")
                      ("foo.*bar\\d" "foo and then bar9") ("(fox|dog) \\d+ [A-Z]" "dog 12 Q")
                      ("\\d+ ms slow" "5 ms slow") ("é\\d" "é4") ("\\d{4}-\\d{2}-\\d{2}Z" "2026-10-09Z")))
        (destructuring-bind (pattern hit) case
          (let ((cr (compiled pattern :backend :thompson :captures nil)))
            (heddle:xpath-regex-match-p cr (make-string 2000 :initial-element #\a))
            (dolist (filler '("the quick brown fox 12 jumps over the lazy dog. " "Η σοφία και η γνώση 12. "
                              "日本語 中文 12 " "naïve café 7, the end. " "x"))
              (dolist (before '(0 1 2 3 5 8 13 21 40 100))
                (dolist (hit-p '(nil t))
                  (dolist (after '(0 3))
                    (let* ((text (with-output-to-string (o)
                                   (dotimes (k before) (write-string filler o))
                                   (when hit-p (write-string hit o))
                                   (dotimes (k after) (write-string filler o))))
                           (expected (and (heddle:xpath-regex-match-p cr text) t))
                           (lead (%octets "é9"))
                           (wide (concatenate '(simple-array (unsigned-byte 8) (*)) lead (%octets text) (%octets "中a")))
                           (start (length lead)) (end (- (length wide) 4)))
                      (dotimes (again 3)
                        (incf asked)
                        (let ((on (and (heddle:xpath-regex-match-range-p cr wide start end) t))
                              (off (let ((heddle:*octet-skip-enabled* nil))
                                     (and (heddle:xpath-regex-match-range-p cr wide start end) t))))
                          (unless (or wrong (and (eq on expected) (eq off expected)))
                            (setf wrong (list pattern filler before hit-p after expected on off)))))))))))))
      (check (format nil "octet skip: the search = the string's, the skip on and off, over ~d asks" asked) nil wrong))
    ;; 4. where it is taken
    (let ((calls 0) (passed 0))
      (host:encapsulate 'heddle::%skip-octets 'count-calls
                        (lambda (f skip buffer start end)
                          (let ((j (funcall f skip buffer start end)))
                            (incf calls) (incf passed (- j start))
                            j)))
      (unwind-protect
           (flet ((ask (pattern text &optional (enabled t))
                    ;; (calls octets-passed) of a warm search of TEXT for PATTERN, which is not there
                    (let ((cr (compiled pattern :backend :thompson :captures nil)) (o (%octets text)))
                      (heddle:xpath-regex-match-p cr (make-string 2000 :initial-element #\a))
                      (dotimes (k 3) (heddle:xpath-regex-match-range-p cr o 0 (length o)))
                      (setf calls 0 passed 0)
                      (let ((heddle:*octet-skip-enabled* enabled))
                        (check (format nil "octet skip: ~a is not in its text" pattern) nil
                               (and (heddle:xpath-regex-match-range-p cr o 0 (length o)) t)))
                      (list calls passed (length o)))))
             (let ((prose (with-output-to-string (o) (dotimes (k 400) (format o "the quick brown fox ~d jumps over the lazy dog. " k))))
                   (cjk (make-string 5000 :initial-element #\中)))
               (destructuring-bind (calls passed n) (ask "\\p{Lu}\\p{Lu}\\d" prose)
                 (check "octet skip: prose with no capital is passed in one skip, all but its first octets"
                        '(1 t) (list calls (> passed (- n 64)))))
               (destructuring-bind (calls passed n) (ask "[A-Z]{3}\\d" cjk)
                 (check "octet skip: text past ASCII is passed where every such character idles"
                        '(1 t) (list calls (> passed (- n 64)))))
               (check "octet skip: none with *OCTET-SKIP-ENABLED* off" 0
                      (first (ask "\\p{Lu}\\p{Lu}\\d" prose nil)))
               (check "octet skip: none in a value under sixteen octets" 0
                      (first (ask "\\p{Lu}\\p{Lu}\\d" "the quick brown")))
               ;; twenty octets: one look, at the sixteenth, finds the state; the walk
               ;; steps to the end in it, where a second look would skip nothing
               (check "octet skip: nor at a value's end, where the walk is not looked at" 0
                      (first (ask "\\p{Lu}\\p{Lu}\\d" "aaaaaaaaaaaaaaaaaaaa")))
               ;; and in a DFA's first search over octets, before a skip at the end
               ;; that passed nothing could have put its later searches' looks off
               (check "octet skip: nor in the first search of a regex" 0
                      (let ((cr (compiled "\\p{Lu}\\p{Lu}\\d" :backend :thompson :captures nil))
                            (o (%octets "aaaaaaaaaaaaaaaaaaaa")))
                        (heddle:xpath-regex-match-p cr (make-string 2000 :initial-element #\a))
                        (setf calls 0)
                        (heddle:xpath-regex-match-range-p cr o 0 (length o))
                        calls))
               ;; a state that changes at every word: tried, found not to pay, and tried
               ;; ever less: about once a kilobyte, not once a word
               (destructuring-bind (calls passed n) (ask "[a-z]+ \\d+x" prose)
                 (declare (ignore passed))
                 (check "octet skip: text that does not pay is looked at ever less" t
                        (< calls (+ 16 (floor n 256)))))
               ;; runs of forty with a capital between: each skip pays, and the next look
               ;; is near enough to pass the next run too
               (destructuring-bind (calls passed n)
                   (ask "\\p{Lu}\\p{Lu}\\d"
                        (with-output-to-string (o)
                          (dotimes (k 200) (write-string "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz A " o))))
                 (check "octet skip: a skip that pays keeps the next look near" '(t t)
                        (list (> calls 100) (> passed (floor n 2)))))
               ;; thirty-two kilobytes that do not pay, then seventeen that do: the
               ;; looks, a kilobyte apart at most, find the seventeen within two
               (destructuring-bind (calls passed n)
                   (ask "[a-z]+ \\d+x"
                        (with-output-to-string (o)
                          (dotimes (k 680) (write-string "the quick brown fox 12 jumps over the lazy dog. " o))
                          (dotimes (k 1400) (write-string "12345 67890 " o))))
                 (declare (ignore calls n))
                 (check "octet skip: after text that does not pay, text that does is found within two kilobytes" t
                        (> passed (- 16800 2400))))
               ;; what a skip leaves behind (%SKIP-KEPT), as test-string-skip has it of
               ;; the string search. Runs of forty with a match begun and failed
               ;; between: the look that finds the walk back in the state the run was
               ;; passed in skips there and then, one skip a run, 39 of its 40
               (destructuring-bind (calls passed n)
                   (ask "(fox|dog) \\d+ [A-Z]"
                        (with-output-to-string (o)
                          (dotimes (k 200) (write-string "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzfox 12 " o))))
                 (check "octet skip: back in the state whose skip last paid, the next look skips: one skip a run, 39 of its 40"
                        '(200 t) (list calls (> passed (floor (* 8 n) 10)))))
               ;; and with twelve octets between that the walk steps through in two
               ;; states turn about, one of which the looks find twice: its skip passes
               ;; nothing, and the state the runs are passed in is kept all the same
               (destructuring-bind (calls passed n)
                   (ask "(ab)+\\d"
                        (with-output-to-string (o)
                          (dotimes (k 200) (write-string "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzabababababab" o))))
                 (check "octet skip: another state's skip that does not pay leaves the state whose skip did"
                        '(399 t) (list calls (> passed (floor (* 65 n) 100)))))
               ;; the DFA's memory (SD-LOOK-FIRST): two skips that pass nothing put the
               ;; first look of its next searches at 64, past the end of a value of 40
               ;; or of 66; one that pays brings it back to 16
               (let* ((cr (compiled "[a-z]+\\d+[xy]" :backend :thompson :captures nil))
                      (value "the quick brown fox 12 jumps over the la")
                      (trace '()))
                 (heddle:xpath-regex-match-p cr (make-string 2000 :initial-element #\a))
                 (flet ((note (text)
                          (let ((o (%octets text)))
                            (setf calls 0)
                            (heddle:xpath-regex-match-range-p cr o 0 (length o))
                            (push (list calls (heddle::sd-look-first (heddle::%search-dfas cr))) trace))))
                   (note value) (note value)
                   (note (concatenate 'string value "zy dog. the quick brown fo"))
                   (note (make-string 2000 :initial-element #\a))
                   (note value) (note value))
                 (check "octet skip: skips that do not pay put a DFA's first look off, and one that pays brings it back"
                        '((2 64) (0 64) (0 64) (1 16) (2 64) (0 64)) (reverse trace)))))
        (host:unencapsulate 'heddle::%skip-octets 'count-calls)))
    ;; a state's set is made only for a state two looks in a row find: here the looks, at
    ;; octets 16 and 20, find the walk in a word and then past its number
    (let ((made 0))
      (host:encapsulate 'heddle::%octet-skip-for 'count-calls
                        (lambda (f sd state) (incf made) (funcall f sd state)))
      (unwind-protect
           (let ((cr (compiled "[a-z]+ \\d+x" :backend :thompson :captures nil))
                 (o (%octets "aaaaaaaaaaaaaaaa 12 bbbb")))
             (heddle:xpath-regex-match-p cr (make-string 2000 :initial-element #\a))
             (dotimes (k 3) (heddle:xpath-regex-match-range-p cr o 0 (length o)))
             (check "octet skip: no set is made for a state one look finds and the next does not" 0 made))
        (host:unencapsulate 'heddle::%octet-skip-for 'count-calls)))
    (let* ((cr (compiled "\\p{Lu}\\p{Lu}\\d" :backend :thompson :captures nil))
           (o (%octets (make-string 3000 :initial-element #\a))))
      (heddle:xpath-regex-match-p cr (make-string 2000 :initial-element #\a))
      (check "octet skip: a warm search that skips conses nothing" t
             (< (%bytes-per-call (lambda () (heddle:xpath-regex-match-range-p cr o 0 (length o)))) 1)))))

;;; a one-pass step's row writes in place, where they allow it (onepass.lisp,
;;; %ONEPASS-IN-PLACE-P). No pattern met so far needs the copy — 2,893 random
;;; ones, 1,953 entries, 2026-10-09 — so the rule is checked on writes made
;;; up for it: in place gives the copy's row wherever it says it may.

(defun test-onepass-in-place ()
  (flet ((writes (&rest pairs) (coerce pairs '(simple-array fixnum (*)))))
    (check "one-pass in place: a write reading a cell an earlier one changed needs the copy"
           '(t t nil)
           (list (heddle::%onepass-in-place-p (writes 0 -1 1 -1))
                 (heddle::%onepass-in-place-p (writes 1 0 0 -1))
                 (heddle::%onepass-in-place-p (writes 0 -1 1 0)))))
  (let ((rs (host:seed-random-state 79)) (checks 0) (refused 0) (first-diff nil))
    (dotimes (k 5000)
      (let* ((w 6)
             (actions (coerce (loop repeat (* 2 (random 4 rs))
                                    for i from 0
                                    collect (if (evenp i) (random w rs) (1- (random (1+ w) rs))))
                              '(simple-array fixnum (*))))
             (src (coerce (loop repeat w collect (random 50 rs)) '(simple-array fixnum (*))))
             (pos 99))
        (if (heddle::%onepass-in-place-p actions)
            (let ((copied (heddle::%onepass-apply (make-array w :element-type 'fixnum) src actions pos))
                  (in-place (heddle::%onepass-apply-in-place (copy-seq src) actions pos)))
              (incf checks)
              (unless (or first-diff (equalp copied in-place))
                (setf first-diff (list actions src copied in-place))))
            (incf refused))))
    (check (format nil "one-pass in place = the copy over ~d write lists (~d refused)" checks refused)
           nil first-diff)))

;;; a prefilter that only rejects stops being asked where its literal is
;;; everywhere, and is kept where it is rare (search-dfa.lisp, %PF-PROBE);
;;; the answers are the same either way (the prefilter differentials)

(defun test-pf-probe ()
  (let ((heddle:*regex-backend* :thompson) (heddle:*search-dfa-enabled* t) (heddle:*dfa-warm-work* 0)
        ;; the paths measured, on whatever the run's flags
        (heddle:*literal-prefilter-enabled* t) (heddle:*inner-literal-prefilter-enabled* t)
        (heddle:*alphabet-compression* t)
        ;; these patterns start from their literal otherwise, never asking it
        (heddle:*reverse-inner-enabled* nil)
        ;; an @ every ~75 characters: rare, but asked about past +PF-PROBE+
        ;; times, so the probe decides it (fewer asks would leave it
        ;; undecided, and on, whatever the rule said)
        (prose (with-output-to-string (o)
                 (dotimes (i 400) (format o "the fox ~d jumps over the lazy dog and runs into the woods, a@b. " i)))))
    (check "pf probe: decided off for a literal everywhere (the space), on for a rare one (@)"
           '((t t) (t nil))
           (mapcar (lambda (p)
                     (heddle:clear-regex-cache)
                     (let ((cr (heddle:compile-xpath-regex p)))
                       (heddle:xpath-regex-scan-all cr prose)
                       (let ((sd (car (heddle::compiled-thompson-regex-search cr))))
                         (list (>= (heddle::sd-pf-asks sd) heddle::+pf-probe+)
                               (and (heddle::sd-pf-off sd) t)))))
                   '("(\\w+) (\\d+)" "(\\w+)@(\\w+)")))))

(defun test-prefilter-scan ()
  "A prefilter's first characters, two or more of them (%FIND-FIRST-CHAR):
   found where POSITION-IF finds them, for sets that are runs of ASCII,
   scattered ASCII and past ASCII, near and far, in character strings and
   base strings; RANGES made only for what %FIND-IN-RANGES can test. The
   search's answers are the same with and without the prefilter. And the
   probe for a prefilter that says where a match can begin (%PF-PROBE):
   off where the places are a few characters apart, mid-search; on where
   they are far apart, and where there are none."
  (let ((heddle:*regex-backend* :thompson) (heddle:*search-dfa-enabled* t) (heddle:*dfa-warm-work* 0)
        (heddle:*literal-prefilter-enabled* t) (heddle:*inner-literal-prefilter-enabled* t)
        (heddle:*alphabet-compression* t) (heddle:*reverse-inner-enabled* nil)
        (neon (and (member :heddle-simd *features*) (member :arm64 *features*) t))
        (rs (host:seed-random-state 7))
        (patterns '("[qz]\\d" "(ERROR|WARN) \\d" "[a-dx-z]\\d" "[acegik]\\d" "[éü]\\d" "[aé]\\d" "[A-F0-5_.]x")))
    (flet ((prefilter (p)
             (heddle:clear-regex-cache)
             (heddle::compiled-thompson-regex-prefilter (heddle:compile-xpath-regex p :captures nil)))
           (pick (seq) (elt seq (random (length seq) rs))))
      ;; 1. the set as the scan holds it
      (check "prefilter scan: a bit vector for every set of two or more; ranges for runs of ASCII, four at most, where NEON is"
             (list (list 2 t (and neon 2)) (list 2 t (and neon 2)) (list 7 t (and neon 2)) (list 6 t nil)
                   (list 2 t nil) (list 2 t nil) (list 14 t (and neon 4)))
             (mapcar (lambda (p)
                       (let ((pf (prefilter p)))
                         (list (length (heddle::pf-chars pf)) (and (heddle::pf-bits pf) t)
                               (and (heddle::pf-ranges pf) (/ (length (heddle::pf-ranges pf)) 2)))))
                     patterns))
      (check "prefilter scan: one first character needs neither" '(nil nil)
             (let ((pf (prefilter "(cat|cow) \\d"))) (list (heddle::pf-bits pf) (heddle::pf-ranges pf))))
      ;; 2. %FIND-FIRST-CHAR against POSITION-IF
      (let ((asked 0) (wrong nil))
        (dolist (p patterns)
          (let* ((pf (prefilter p)) (chars (heddle::pf-chars pf)))
            (dotimes (round 80)
              (let* ((n (pick '(0 1 7 8 9 23 24 25 40 90)))
                     (plain (zerop (random 2 rs)))
                     (text (make-string n)))
                ;; filler none of the sets holds, then a member here and there
                (dotimes (k n) (setf (char text k) (pick (if plain "hjlmnoprstuv 6789" "hjlm 中λ😀7"))))
                (dotimes (k (random 3 rs))
                  (when (plusp n) (setf (char text (random n rs)) (pick chars))))
                (let ((input (if (every (lambda (c) (typep c 'base-char)) text)
                                 (if (zerop (random 2 rs)) (coerce text 'simple-base-string) text)
                                 text)))
                  (dotimes (q 6)
                    (let* ((pos (random (1+ n) rs)) (end (+ pos (random (1+ (- n pos)) rs)))
                           (want (position-if (lambda (c) (find c chars)) input :start pos :end end))
                           (got (heddle::%find-first-char pf input pos end)))
                      (incf asked)
                      (unless (or wrong (eql want got))
                        (setf wrong (list p input pos end want got))))))))))
        (check (format nil "prefilter scan: %FIND-FIRST-CHAR = POSITION-IF over ~d asks" asked) nil wrong))
      ;; a character within eight is found one at a time; one farther off by one call
      ;; to %FIND-IN-RANGES where there are ranges, and by none where there are not
      (let ((calls 0))
        (host:encapsulate 'heddle::%find-in-ranges 'count-calls
                          (lambda (f &rest args) (incf calls) (apply f args)))
        (unwind-protect
             (flet ((found (p text)
                      (setf calls 0)
                      (let ((at (heddle::%find-first-char (prefilter p) text 0 (length text))))
                        (list at calls))))
               (let ((near (concatenate 'string "hhhhhz7" (make-string 60 :initial-element #\h)))
                     (far (concatenate 'string (make-string 40 :initial-element #\h) "z7hhhh")))
                 (check "prefilter scan: a first character within eight is found with no call to %FIND-IN-RANGES"
                        '(5 0) (found "[qz]\\d" near))
                 (check "prefilter scan: one farther off by one call, where the set has ranges"
                        (list 40 (if neon 1 0)) (found "[qz]\\d" far))
                 (check "prefilter scan: and by none where it has not" '(40 0)
                        (found "[acegik]\\d" (substitute #\k #\z far)))
                 (check "prefilter scan: nor in a base string, which %FIND-IN-RANGES does not read" '(40 0)
                        (found "[qz]\\d" (coerce far 'simple-base-string)))))
          (host:unencapsulate 'heddle::%find-in-ranges 'count-calls)))
      ;; 3. the search, with the prefilter and compiled without it
      (let ((asked 0) (wrong nil))
        (dolist (case '(("[qz]\\d" "z7") ("(ERROR|WARN) \\d" "WARN 3") ("[a-dx-z]\\d" "y2") ("[acegik]\\d" "k9")
                        ("[éü]\\d" "ü4") ("[aé]\\d" "é1") ("[A-F0-5_.]x" "_x")))
          (destructuring-bind (p hit) case
            (let ((on (compiled p :backend :thompson))
                  (off (let ((heddle:*literal-prefilter-enabled* nil)) (compiled p :backend :thompson))))
              (dolist (filler '("the moon hung low " "λόγος 中文 " "Zz "))
                (dolist (before '(0 1 2 3 9 40))
                  (dolist (hit-p '(nil t))
                    (let ((text (with-output-to-string (o)
                                  (dotimes (k before) (write-string filler o))
                                  (when hit-p (write-string hit o))
                                  (dotimes (k 2) (write-string filler o)))))
                      (incf asked)
                      (unless (or wrong (equalp (answer on text) (answer off text)))
                        (setf wrong (list p text (answer on text) (answer off text)))))))))))
        (check (format nil "prefilter scan: the search with its prefilter = without, over ~d texts" asked) nil wrong))
      ;; 4. the probe, for a prefilter that says where a match can begin
      (flet ((probed (p texts)
               ;; (asks counted, turned off, calls of PREFILTER-NEXT) after match-p of P over each of TEXTS
               (heddle:clear-regex-cache)
               (let ((cr (heddle:compile-xpath-regex p :captures nil)) (calls 0))
                 (host:encapsulate 'heddle::prefilter-next 'count-calls
                                   (lambda (f &rest args) (incf calls) (apply f args)))
                 (unwind-protect (dolist (text texts) (heddle:xpath-regex-match-p cr text))
                   (host:unencapsulate 'heddle::prefilter-next 'count-calls))
                 (let ((sd (car (heddle::compiled-thompson-regex-search cr))))
                   (list (heddle::sd-pf-asks sd) (and (heddle::sd-pf-off sd) t) calls)))))
        (let ((dense (with-output-to-string (o)
                       (dotimes (i 400) (format o "the quick brown fox ~d jumps over the lazy dog. " i))))
              (sparse (with-output-to-string (o)
                        (dotimes (i 400) (format o "nothing in this line but its own length, which is long enough, E~%"))))
              (short (loop repeat 300 collect "the quick brown")))
          (check "pf probe: an f or a d every 25 characters: off after its 256 asks, and asked no more in that search"
                 (list heddle::+pf-probe+ t heddle::+pf-probe+)
                 (probed "(fox|dog) \\d+ [A-Z]" (list dense)))
          ;; first characters alone, and a prefix alone, with nothing else to say where:
          ;; a q or a z every 24 characters, a "th" every 24
          (check "pf probe: first characters alone are judged so" (list heddle::+pf-probe+ t)
                 (subseq (probed "[qz]\\d" (list dense)) 0 2))
          (check "pf probe: and a prefix alone" (list heddle::+pf-probe+ t)
                 (subseq (probed "th[a-z]+\\d" (list dense)) 0 2))
          ;; the same in the search's other loop, which a regex with no alphabet takes
          (check "pf probe: and so without an alphabet"
                 (list heddle::+pf-probe+ t heddle::+pf-probe+)
                 (let ((heddle:*alphabet-compression* nil))
                   (probed "(fox|dog) \\d+ [A-Z]" (list dense))))
          (check "pf probe: an E every 66 characters: decided, and kept" (list heddle::+pf-probe+ nil)
                 (subseq (probed "(ERROR|WARN) \\d" (list sparse)) 0 2))
          (check "pf probe: 300 short values with no place in them: asked each time, none counted, kept" '(0 nil 300)
                 (probed "(ERROR|WARN) \\d" short))
          (check "pf probe: a search still answers once its prefilter is off" '(t nil)
                 (progn
                   (heddle:clear-regex-cache)
                   (let ((cr (heddle:compile-xpath-regex "(fox|dog) \\d+ [A-Z]" :captures nil)))
                     (heddle:xpath-regex-match-p cr dense)
                     (list (and (heddle:xpath-regex-match-p cr (concatenate 'string dense "the dog 7 Barks")) t)
                           (and (heddle:xpath-regex-match-p cr dense) t))))))))))

(defun test-string-skip ()
  "The string search's skip (simd-skip-chars.lisp; %SEARCH-FORWARD's looks,
   and its start). %SKIP-CHARS = the first character outside a set, found
   one at a time, for random sets, strings and bounds, and refuses bounds
   outside its string. A search answers the same with the skip on and off,
   as a test and as a scan, a match standing anywhere in text the skip
   passes. And the skip is taken where it pays, left alone where it does
   not, remembered by the DFA from one search to the next, and conses
   nothing."
  (let ((rs (host:seed-random-state 20261011))
        (neon (and (member :heddle-simd *features*) (member :arm64 *features*) t))
        ;; the path measured, on whatever the run's flags: the skip belongs to the
        ;; string search's loop over state vectors, which an alphabet makes; and no
        ;; prefilter or literal route, which would carry a search past the places
        ;; the counts below expect a skip
        (heddle:*regex-backend* :thompson) (heddle:*search-dfa-enabled* t) (heddle:*dfa-warm-work* 0)
        (heddle:*alphabet-compression* t) (heddle:*string-skip-enabled* t)
        (heddle:*literal-prefilter-enabled* nil) (heddle:*inner-literal-prefilter-enabled* nil)
        (heddle:*reverse-inner-enabled* nil) (heddle:*literal-groups-enabled* nil)
        (heddle:*literal-set-enabled* nil))
    (flet ((spans (cr text)
             (mapcar (lambda (m) (cons (heddle:match-result-start m) (heddle:match-result-end m)))
                     (heddle:xpath-regex-scan-all cr text)))
           (simple (string) (coerce string '(simple-array character (*)))))
      ;; 1. %SKIP-CHARS against one character at a time
      (let ((asked 0) (wrong nil))
        (flet ((past-ascii ()
                 (case (random 3 rs)
                   (0 (+ 128 (random 128 rs)))
                   (1 (+ #x100 (random #xD700 rs)))
                   (t (+ #x10000 (random #xFFFF rs))))))
          (dotimes (round 300)
            (let* ((bits (make-array 128 :element-type 'bit :initial-element 0))
                   (wide (zerop (random 2 rs)))
                   (ascii-only (zerop (random 4 rs)))
                   (density (nth (random 4 rs) '(2 8 30 100)))
                   (n (nth (random 8 rs) '(0 1 15 16 17 70 150 400)))
                   (string (make-string n)))
              (dotimes (code 128) (when (< (random 100 rs) 60) (setf (sbit bits code) 1)))
              ;; mostly members, so runs are long; the odd character outside the set, and past ASCII
              (dotimes (k n)
                (setf (char string k)
                      (code-char (cond ((zerop (random density rs))
                                        (if (or ascii-only (zerop (random 2 rs))) (random 128 rs) (past-ascii)))
                                       ((and wide (not ascii-only) (zerop (random 3 rs))) (past-ascii))
                                       (t (loop for code = (random 128 rs) when (= 1 (sbit bits code)) return code))))))
              (let ((skip (heddle::make-octet-skip bits wide)))
                (flet ((member-p (ch)
                         (let ((code (char-code ch))) (if (< code 128) (= 1 (sbit bits code)) wide))))
                  ;; as a string of characters, and where it can be one, as a base string,
                  ;; which has no sixteens
                  (dolist (input (if ascii-only (list string (coerce string 'simple-base-string)) (list string)))
                    (let ((wide-chars (typep input '(simple-array character (*)))))
                      (dotimes (q 12)
                        (let* ((start (random (1+ n) rs)) (end (+ start (random (1+ (- n start)) rs)))
                               (want (or (position-if-not #'member-p input :start start :end end) end))
                               (far (if wide-chars (heddle::%skip-char-sixteens skip input start end) start)))
                          (incf asked)
                          ;; FAR and SIXTEENS, how far whole steps of sixteen went, by
                          ;; %SKIP-CHAR-SIXTEENS itself and as %SKIP-CHARS used it: never past
                          ;; a character outside the set, and with NEON up to the sixteen that
                          ;; hold one, or to where fewer than sixteen characters are left
                          (multiple-value-bind (got sixteens) (heddle::%skip-chars skip input start end)
                            (unless (or wrong
                                        (and (eql want got)
                                             (eql far sixteens)
                                             (<= start far want)
                                             (if (and neon wide-chars)
                                                 (or (< (- end far) 16) (< (- want far) 16))
                                                 (= far start))))
                              (setf wrong (list n start end wide wide-chars want got far sixteens)))))))))))))
        (check (format nil "string skip: %SKIP-CHARS = one character at a time over ~d ranges, whole sixteens passed where there are any" asked)
               nil wrong))
      (check "string skip: %SKIP-CHARS refuses bounds outside its string" '(:error :error 3)
             (let ((skip (heddle::make-octet-skip (make-array 128 :element-type 'bit :initial-element 1) nil)))
               (flet ((ask (start end)
                        (handler-case (heddle::%skip-chars skip (simple "abc") start end) (error () :error))))
                 (list (ask -1 3) (ask 0 4) (ask 0 3)))))
      ;; 2. the search's answers, as a test and as a scan, a match anywhere in what the
      ;; skip passes; with no prefilter and with the prefilters heddle would make
      (let ((asked 0) (wrong nil))
        (dolist (prefilters '(nil t))
          (let ((heddle:*literal-prefilter-enabled* prefilters) (heddle:*inner-literal-prefilter-enabled* prefilters))
            (dolist (case '(("\\p{Lu}\\p{Lu}\\d" "AB7") ("(ERROR|WARN) \\d" "WARN 3") ("[A-Z]{3}\\d" "XYZ1")
                            ("foo.*bar\\d" "foo and then bar9") ("(fox|dog) \\d+ [A-Z]" "dog 12 Q")
                            ("\\d+ ms slow" "5 ms slow") ("é\\d" "é4") ("\\d{4}-\\d{2}-\\d{2}Z" "2026-10-09Z")
                            ("\\p{Lu}\\w+" "Zq") ("[A-Z]\\w*|\\d{3}" "Hit")))
              (destructuring-bind (pattern hit) case
                (let ((cr (compiled pattern :backend :thompson)))
                  (dolist (filler '("the quick brown fox 12 jumps over the lazy dog. " "Η σοφία και η γνώση 12. "
                                    "日本語 中文 12 " "naïve café 7, the end. " "x"
                                    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaéaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa "))
                    (dolist (before '(0 1 2 3 5 13 40 100))
                      (dolist (hit-p '(nil t))
                        (dolist (after '(0 3))
                          (let* ((text (simple (with-output-to-string (o)
                                                 (dotimes (k before) (write-string filler o))
                                                 (when hit-p (write-string hit o))
                                                 (dotimes (k after) (write-string filler o)))))
                                 (off (let ((heddle:*string-skip-enabled* nil))
                                        (list (and (heddle:xpath-regex-match-p cr text) t) (spans cr text)))))
                            (dotimes (again 2)
                              (incf asked)
                              (let ((on (list (and (heddle:xpath-regex-match-p cr text) t) (spans cr text))))
                                (unless (or wrong (equal on off))
                                  (setf wrong (list pattern prefilters filler before hit-p after)))))))))))))))
        (check (format nil "string skip: test and scan = the stepping search's, over ~d asks" asked) nil wrong))
      ;; a search of part of a string stops at its END: a match that ends just past it,
      ;; inside the distance to the first look or to the one after, is not found
      (let ((cr (compiled "\\p{Lu}\\p{Lu}\\d" :backend :thompson :captures nil)))
        ;; a first use, which is what makes a regex its search DFAs
        (heddle:xpath-regex-match-p cr (simple (make-string 50 :initial-element #\a)))
        (flet ((found (text end) (and (heddle::search-dfa-match-p cr (simple text) 0 end) t)))
          (check "string skip: no look carries a search past its END" '(nil t nil t)
                 (list (found "aaaaaaaaaaaaAB7zzzz" 12) (found "aaaaaaaaaaaaAB7zzzz" 19)
                       (found "aaaaaaaaaaaaaaaaxAB7" 17) (found "aaaaaaaaaaaaaaaaxAB7" 20)))))
      ;; and over texts of runs, where the longest match is not the first to end
      (let ((asked 0) (wrong nil)
            (patterns (mapcar (lambda (p) (cons p (compiled p :backend :thompson)))
                              '("b+c?" "a{3}b" "[bc]d|e\\d*" "b.*c" "\\d+(é\\d+)?" "(b|bc)(cd)?" "c\\s*d"))))
        (dotimes (round 400)
          (let ((text (simple (with-output-to-string (o)
                                (dotimes (k (random 12 rs))
                                  (dotimes (j (random 70 rs)) (write-char (if (zerop (random 40 rs)) #\Space #\a) o))
                                  (write-string (nth (random 9 rs) '("b" "bc" "bcd" "d" "e12" "é" "1é2" "c d" "ab")) o))))))
            (dolist (pair patterns)
              (incf asked)
              (let ((off (let ((heddle:*string-skip-enabled* nil)) (spans (cdr pair) text)))
                    (on (spans (cdr pair) text)))
                (unless (or wrong (equal on off))
                  (setf wrong (list (car pair) text on off)))))))
        (check (format nil "string skip: a scan over runs = the stepping scan's, over ~d asks" asked) nil wrong))
      ;; 3. where it is taken
      (let ((calls 0) (passed 0))
        (host:encapsulate 'heddle::%skip-chars 'count-calls
                          (lambda (f skip input start end)
                            (let ((j (funcall f skip input start end)))
                              (incf calls) (incf passed (- j start))
                              j)))
        (unwind-protect
             (flet ((ask (pattern text &optional (enabled t))
                      ;; (calls characters-passed length) of a new regex's first search of
                      ;; TEXT for PATTERN, which is not there
                      (let ((cr (compiled pattern :backend :thompson :captures nil)) (text (simple text)))
                        (setf calls 0 passed 0)
                        (let ((heddle:*string-skip-enabled* enabled))
                          (check (format nil "string skip: ~a is not in its text" pattern) nil
                                 (and (heddle:xpath-regex-match-p cr text) t)))
                        (list calls passed (length text)))))
               (let ((prose (with-output-to-string (o) (dotimes (k 400) (format o "the quick brown fox ~d jumps over the lazy dog. " k))))
                     (cjk (make-string 5000 :initial-element #\中)))
                 (destructuring-bind (calls passed n) (ask "\\p{Lu}\\p{Lu}\\d" prose)
                   (check "string skip: prose with no capital is passed in one skip, all but its first characters"
                          '(1 t) (list calls (> passed (- n 64)))))
                 (destructuring-bind (calls passed n) (ask "[A-Z]{3}\\d" cjk)
                   (check "string skip: text past ASCII is passed where every such character idles"
                          '(1 t) (list calls (> passed (- n 64)))))
                 (check "string skip: none with *STRING-SKIP-ENABLED* off" 0
                        (first (ask "\\p{Lu}\\p{Lu}\\d" prose nil)))
                 (check "string skip: none in a value under sixteen characters" 0
                        (first (ask "\\p{Lu}\\p{Lu}\\d" "the quick brown")))
                 ;; twenty characters: one look, at the sixteenth, finds the state; the walk
                 ;; steps to the end in it, where a second look would skip nothing
                 (check "string skip: nor at a value's end, where the walk is not looked at" 0
                        (first (ask "\\p{Lu}\\p{Lu}\\d" "aaaaaaaaaaaaaaaaaaaa")))
                 ;; a state that changes at every word: tried, found not to pay, and tried
                 ;; ever less: about once a kilobyte, not once a word
                 (destructuring-bind (calls passed n) (ask "[a-z]+ \\d+x" prose)
                   (declare (ignore passed))
                   (check "string skip: text that does not pay is looked at ever less" t
                          (< calls (+ 16 (floor n 256)))))
                 ;; runs of forty with a capital between: each skip pays, and the next look
                 ;; is near enough to pass the next run too
                 (destructuring-bind (calls passed n)
                     (ask "\\p{Lu}\\p{Lu}\\d"
                          (with-output-to-string (o)
                            (dotimes (k 200) (write-string "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz A " o))))
                   (check "string skip: a skip that pays keeps the next look near" '(t t)
                          (list (> calls 100) (> passed (floor n 2)))))
                 ;; runs of forty with a match begun and failed between, seven characters
                 ;; of it: the first look after a run finds the walk inside the match, the
                 ;; second finds it back in the state the run was passed in, and skips there
                 ;; and then, 39 of the next 40. Without that state kept (HOME) the skip
                 ;; waits a third look and passes 35; with what the look before left in
                 ;; SEEN not replaced, every other run costs a skip that passes nothing
                 (destructuring-bind (calls passed n)
                     (ask "(fox|dog) \\d+ [A-Z]"
                          (with-output-to-string (o)
                            (dotimes (k 200) (write-string "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzfox 12 " o))))
                   (check "string skip: back in the state whose skip last paid, the next look skips: one skip a run, 39 of its 40"
                          '(200 t) (list calls (> passed (floor (* 8 n) 10)))))
                 ;; the same runs with twelve characters between that the walk steps
                 ;; through in two states turn about: the looks, four apart, find it in
                 ;; one of them twice, and that state's skip passes nothing. The state
                 ;; the runs are passed in is kept all the same, and the look that finds
                 ;; the walk back in it skips: two skips a run, 36 of its 40
                 (destructuring-bind (calls passed n)
                     (ask "(ab)+\\d"
                          (with-output-to-string (o)
                            (dotimes (k 200) (write-string "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzabababababab" o))))
                   (check "string skip: another state's skip that does not pay leaves the state whose skip did"
                          '(400 t) (list calls (> passed (floor (* 65 n) 100)))))
                 ;; a skip of eight characters pays, and one of seven does not: the first
                 ;; leaves the DFA's first look where it was, the second puts it off
                 (flet ((one-skip (run)
                          (let ((cr (compiled "\\p{Lu}\\p{Lu}\\d" :backend :thompson :captures nil)))
                            (setf calls 0 passed 0)
                            (heddle:xpath-regex-match-p
                             ;; the second look, at 20, skips RUN characters to the
                             ;; capital; three more and the value ends, before a third
                             cr (simple (concatenate 'string (make-string (+ 20 run) :initial-element #\a) "A b")))
                            (list calls passed (heddle::sd-look-first (heddle::%search-dfas cr))))))
                   (check "string skip: a skip pays from eight characters" '((1 8 16) (1 7 32))
                          (list (one-skip 8) (one-skip 7))))
                 ;; sixty-seven kilobytes that do not pay, the looks a kilobyte apart by
                 ;; their end and no further; then runs of forty that do, a space between:
                 ;; the first skip that pays brings the looks near again, and the runs are
                 ;; passed
                 (destructuring-bind (calls passed n)
                     (ask "[a-z]+ \\d+x"
                          (with-output-to-string (o)
                            (dotimes (k 1400) (write-string "the quick brown fox 12 jumps over the lazy dog. " o))
                            (dotimes (k 200) (write-string "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz " o))))
                   (declare (ignore calls n))
                   (check "string skip: after text that does not pay, a skip that pays brings the looks near" t
                          (> passed 6000)))
                 ;; the DFA's memory (SD-LOOK-FIRST): two skips that pass nothing put the
                 ;; first look of its next searches at 64, past the end of a value of 40 or
                 ;; of 66; one that pays brings it back to 16
                 (let* ((cr (compiled "[a-z]+ \\d+x" :backend :thompson :captures nil))
                        (value "the quick brown fox 12 jumps over the la")
                        (trace '()))
                   (flet ((note (text)
                            (setf calls 0)
                            (heddle:xpath-regex-match-p cr (simple text))
                            (push (list calls (heddle::sd-look-first (heddle::%search-dfas cr))) trace)))
                     (note value) (note value)
                     (note (concatenate 'string value "zy dog. the quick brown fo"))
                     (note (make-string 2000 :initial-element #\a))
                     (note value) (note value))
                   (check "string skip: skips that do not pay put a DFA's first look off, and one that pays brings it back"
                          '((2 64) (0 64) (0 64) (1 16) (2 64) (0 64)) (reverse trace))
                   ;; many more that do not pay, and it is no further off
                   (heddle:xpath-regex-match-p cr (simple prose))
                   (check "string skip: a DFA's first look is never further off than 64 characters" 64
                          (heddle::sd-look-first (heddle::%search-dfas cr))))
                 ;; 4. a search that starts idle: a scan's, after each match. A run of 44
                 ;; characters to the next capital is handed to %SKIP-CHARS after its first
                 ;; sixteen, once a search; runs of a word are not
                 (let* ((cr (compiled "\\p{Lu}\\w+" :backend :thompson))
                        (far (simple (with-output-to-string (o)
                                       (dotimes (k 50) (format o "The quick brown fox ~d jumps over the lazy dog. " k)))))
                        (near (simple (with-output-to-string (o)
                                        (dotimes (k 50) (write-string "The quick Brown fox. " o))))))
                   (flet ((scan (text)
                            ;; (matches, skips, whether they passed 28 a match, skips with
                            ;; the flag off, whether the matches are the same then)
                            (setf calls 0 passed 0)
                            (let* ((on (spans cr text)) (on-calls calls) (on-passed passed))
                              (setf calls 0)
                              (let ((off (let ((heddle:*string-skip-enabled* nil)) (spans cr text))))
                                (list (length on) on-calls (>= on-passed (* 28 on-calls)) calls (equal on off))))))
                     (check "string skip: a scan's long runs between matches are passed sixteen at a time, once a search, the 28 after their first sixteen"
                            '(50 50 t 0 t) (scan far))
                     (check "string skip: and its runs of a word a character at a time" '(100 0 t 0 t) (scan near))
                     ;; runs of exactly sixteen: asked of the sixteens, which pass nothing;
                     ;; and with the flag off, when nothing bounds the first run at sixteen,
                     ;; not asked though the run ends where that bound would be
                     (check "string skip: a run that ends at its sixteenth character is asked of the sixteens, and not with the flag off"
                            '(20 19 nil 0 t)
                            (scan (simple (with-output-to-string (o)
                                            (dotimes (k 20) (write-string "Ab ccccccccccccccc" o)))))))
                   ;; a run with a character past ASCII in it that the state stays on, but
                   ;; not on every such character: the sixteens stop there, the 128 codes
                   ;; about it become the set's page (TEST-SKIP-PAGE), and the run is
                   ;; passed on by both, to the capital: 63 characters in all, 15 and 32
                   ;; of them sixteen at a time
                   (let* ((cr (compiled "\\p{Lu}\\w+" :backend :thompson))
                          (text (simple (concatenate 'string "Xy " (make-string 30 :initial-element #\a) "é"
                                                     (make-string 30 :initial-element #\a) " Zq"))))
                     (setf calls 0 passed 0)
                     (let ((found (spans cr text)) (sd (heddle::%search-dfas cr)))
                       (check "string skip: a start's run goes on past a character the sixteens stop at"
                              '(((0 . 2) (65 . 67)) 2 47 63)
                              (list found calls passed (heddle::sd-skip-chars sd)))))
                   ;; a search of five characters of a longer run: the start's run is
                   ;; those five, as its count of them says, and no more of the string
                   (let ((sd (heddle::%search-dfas cr))
                         (run (simple (make-string 40 :initial-element #\a))))
                     (setf (heddle::sd-skip-runs sd) 0 (heddle::sd-skip-chars sd) 0)
                     (check "string skip: a start's run ends at the search's END" '(nil 1 5)
                            (list (heddle::%search-forward sd run 10 15 nil t)
                                  (heddle::sd-skip-runs sd) (heddle::sd-skip-chars sd)))))))
          (host:unencapsulate 'heddle::%skip-chars 'count-calls)))
      (let* ((cr (compiled "\\p{Lu}\\p{Lu}\\d" :backend :thompson :captures nil))
             (text (simple (make-string 3000 :initial-element #\a))))
        (check "string skip: a warm search that skips conses nothing" t
               (< (%bytes-per-call (lambda () (heddle:xpath-regex-match-p cr text))) 1))))))

(defun test-skip-page ()
  "A set's page for the string search (simd-skip.lisp: MAKE-PAGED-OCTET-SKIP;
   simd-skip-chars.lisp: %SKIP-CHAR-SIXTEENS-PAGED; search-dfa.lisp:
   %SKIP-CHARS-PAST-PAGE). %SKIP-CHARS with a page = the first character
   outside the set, found one at a time, for random sets, pages, strings
   and bounds. A search answers the same with the skip on and off over text
   of an alphabet past ASCII. And a state's page is made from the first
   such character its text shows that it stays on, holds what the state
   stays on, and is the only one it is given."
  (let ((rs (host:seed-random-state 20261018))
        ;; the path measured, on whatever the run's flags (as TEST-STRING-SKIP)
        (heddle:*regex-backend* :thompson) (heddle:*search-dfa-enabled* t) (heddle:*dfa-warm-work* 0)
        (heddle:*alphabet-compression* t) (heddle:*string-skip-enabled* t)
        (heddle:*literal-prefilter-enabled* nil) (heddle:*inner-literal-prefilter-enabled* nil)
        (heddle:*reverse-inner-enabled* nil) (heddle:*literal-groups-enabled* nil)
        (heddle:*literal-set-enabled* nil))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (simple (string) (coerce string '(simple-array character (*))))
             (random-bits (percent)
               (let ((bits (make-array 128 :element-type 'bit :initial-element 0)))
                 (dotimes (k 128 bits) (when (< (random 100 rs) percent) (setf (sbit bits k) 1))))))
      ;; 1. %SKIP-CHARS with a page against one character at a time
      (let ((asked 0) (wrong nil))
        (dotimes (round 300)
          (let* ((bits (random-bits 70)) (pbits (random-bits 70))
                 (page (* 128 (pick '(1 2 7 8 #x1FF #x21FF))))
                 (skip (heddle::make-paged-octet-skip (heddle::make-octet-skip bits nil) page pbits))
                 (n (pick '(0 1 15 16 17 31 33 70 150 400)))
                 (string (make-string n)))
            (dotimes (k n)
              (setf (schar string k)
                    (code-char (case (random 12 rs)
                                 ;; a code just below the page, just past it, and far off
                                 (0 (max 128 (- page 1 (random 3 rs))))
                                 ;; (the last page ends at the last code: then a code before it)
                                 (1 (if (> (+ page 130) #x10FFFF) (- page 2) (+ page 128 (random 3 rs))))
                                 (2 (pick '(#x4E2D #x1F600 255 256)))
                                 ((3 4 5 6) (let ((code (random 128 rs)))
                                              (if (= 1 (sbit bits code)) code 32)))
                                 ;; a code of the page: now and then whichever comes,
                                 ;; mostly a member, so that runs are long
                                 (7 (+ page (random 128 rs)))
                                 (t (let ((k (random 128 rs)))
                                      (+ page (if (= 1 (sbit pbits k)) k (or (position 1 pbits) 0)))))))))
            (dotimes (q 6)
              (let* ((start (random (1+ n) rs)) (end (+ start (random (1+ (- n start)) rs)))
                     (want (or (position-if-not
                                (lambda (ch)
                                  (let ((code (char-code ch)))
                                    (cond ((< code 128) (= 1 (sbit bits code)))
                                          ((<= page code (+ page 127)) (= 1 (sbit pbits (- code page))))
                                          (t nil))))
                                string :start start :end end)
                               end)))
                (incf asked)
                (unless (or wrong (eql want (heddle::%skip-chars skip (simple string) start end)))
                  (setf wrong (list (coerce bits 'list) page start end want string)))))))
        (check (format nil "skip page: %SKIP-CHARS with a page = the first character outside both, over ~d asks" asked)
               nil wrong))
      ;; how far the sixteens go: through members of either table, to the
      ;; sixteen that holds a character of neither (where there is NEON)
      (let* ((bits (make-array 128 :element-type 'bit :initial-element 0))
             (pbits (make-array 128 :element-type 'bit :initial-element 0))
             (neon (and (member :heddle-simd *features*) (member :arm64 *features*) t)))
        (setf (sbit bits (char-code #\a)) 1 (sbit bits 32) 1 (sbit pbits (- (char-code #\α) #x380)) 1)
        (let ((skip (heddle::make-paged-octet-skip (heddle::make-octet-skip bits nil) #x380 pbits))
              (text (simple (concatenate 'string (make-string 40 :initial-element #\α) "a a " (make-string 36 :initial-element #\α)
                                         "Σ" (make-string 20 :initial-element #\α)))))
          (check "skip page: the sixteens pass members of the set and of its page, to the sixteen that holds neither's"
                 ;; from 3 the sixteen at 67 holds the capital at 80
                 (if neon '((80 80) (80 67) (80 80) (40 32) (7 7)) '((80 0) (80 3) (80 0) (40 0) (7 7)))
                 (list (multiple-value-list (heddle::%skip-chars skip text 0 (length text)))
                       (multiple-value-list (heddle::%skip-chars skip text 3 (length text)))
                       (multiple-value-list (heddle::%skip-chars skip text 0 80))
                       ;; a letter of the page that is no member, at 40
                       (multiple-value-list
                        (heddle::%skip-chars (heddle::make-paged-octet-skip (heddle::make-octet-skip bits nil) #x380 pbits)
                                             (simple (concatenate 'string (make-string 40 :initial-element #\α) "β" (make-string 40 :initial-element #\α)))
                                             0 81))
                       (multiple-value-list (heddle::%skip-chars skip text 7 7))))
          ;; fifteen characters are no sixteen, though a member stands after them
          (check "skip page: a step of sixteen is taken only where sixteen characters are left before the end"
                 (if neon '((15 0) (32 17)) '((15 0) (32 1)))
                 (list (multiple-value-list (heddle::%skip-chars skip text 0 15))
                       (multiple-value-list (heddle::%skip-chars skip text 1 32))))))
      (let* ((plain (heddle::make-octet-skip (random-bits 50) nil))
             (paged (heddle::make-paged-octet-skip plain #x380 (random-bits 50))))
        (check "skip page: a set given a page is a new set, the old one left with none, and the octets it passes the same"
               '(-1 #x380 t)
               (list (heddle::osk-page plain) (heddle::osk-page paged)
                     (let ((o (%octets "the quick brown fox αβγ 12")))
                       (= (heddle::%skip-octets plain o 0 (length o))
                          (heddle::%skip-octets paged o 0 (length o)))))))
      ;; 2. the answers, over text of an alphabet past ASCII
      (let ((asked 0) (wrong nil))
        (dotimes (round 200)
          (let* ((p (format nil "~a~a~a"
                            (pick '("\\p{Lu}" "\\d" "[A-Z]" "\\p{Lu}\\p{Lu}" "[Α-Ω]" "x" "\\p{Lu}+" "\\d+"))
                            (pick '("" "\\d" "\\p{Ll}" "[a-zà-ÿ]" " "))
                            (pick '("" "\\d" "\\p{Lu}" "x"))))
                 (cr (handler-case (compiled p :backend :thompson :captures nil) (error () nil))))
            (when cr
              (dotimes (q 5)
                (let ((text (simple (with-output-to-string (o)
                                      (dotimes (piece (random 12 rs))
                                        (let ((letters (pick '("αβγδεζηθικλμνξοπρστυφχψω" "àâçéèêëîïôùûüÿ" "abcdefg" "абвгдежз" "中文字"))))
                                          (dotimes (j (random 60 rs)) (write-char (pick letters) o)))
                                        (write-string (pick '("" " " "Σ" "É" "7" "Σ7" "ΑΒ1" "x" "Ж" ". ")) o))))))
                  (incf asked)
                  (flet ((answers ()
                           (list (and (heddle:xpath-regex-match-p cr text) t)
                                 (mapcar (lambda (m) (cons (heddle:match-result-start m) (heddle:match-result-end m)))
                                         (heddle:xpath-regex-scan-all cr text)))))
                    (let ((on (answers)) (again (answers))
                          (off (let ((heddle:*string-skip-enabled* nil)) (answers))))
                      (unless (or wrong (and (equal on off) (equal again off)))
                        (setf wrong (list p text on off))))))))))
        (check (format nil "skip page: a search answers the same with the skip on and off, over ~d texts past ASCII" asked)
               nil wrong))
      ;; 3. the page a state is given
      (flet ((pages-after (pattern &rest texts)
               ;; the pages of the DFA's states' sets after tests of TEXTS, in order made
               (let ((cr (compiled pattern :backend :thompson :captures nil)))
                 (dolist (text texts) (heddle:xpath-regex-match-p cr (simple text)))
                 (let ((sd (heddle::%search-dfas cr)) (pages '()))
                   (maphash (lambda (key state)
                              (declare (ignore key))
                              (let* ((v (heddle::sds-vec state))
                                     (skip (and v (svref v (1- (length v))))))
                                (when (and (heddle::octet-skip-p skip) (>= (heddle::osk-page skip) 0))
                                  (push (list (heddle::osk-page skip) (count 1 (heddle::osk-pbits skip))) pages))))
                            (heddle::sd-table sd))
                   pages)))
             (greek (n) (with-output-to-string (o) (dotimes (k n) (write-string "η σοφία της γνώσης και η αλήθεια " o)))))
        (check "skip page: a state stayed on through Greek small letters is given their page, holding the codes it stays on"
               ;; U+0380..U+03FF less its capitals (the unassigned codes stay too)
               (list (list #x380 (let ((capital (compiled "\\p{Lu}" :backend :thompson :captures nil)))
                                   (loop for k below 128
                                         count (not (heddle:xpath-regex-match-p
                                                     capital (string (code-char (+ #x380 k)))))))))
               (pages-after "\\p{Lu}\\p{Lu}\\d" (greek 20)))
        (check "skip page: one page a state, the first its text shows; none where the character stopped at leaves the state, or every character past ASCII stays"
               '(((#x380 t)) nil nil)
               (list (mapcar (lambda (p) (list (first p) (plusp (second p))))
                             (pages-after "\\p{Lu}\\p{Lu}\\d" (greek 20)
                                          (with-output-to-string (o) (dotimes (k 40) (write-string "était très près " o)))))
                     ;; the only characters past ASCII are capitals, which no state here stays on
                     (pages-after "\\p{Lu}\\d" (with-output-to-string (o)
                                                 (dotimes (k 20) (format o "~30,,,'a@aΣ " ""))))
                     (pages-after "[A-Z][A-Z]\\d" (greek 20)))))
      ;; and the passing itself: a long Greek run is passed sixteen at a time
      (let ((calls 0) (passed 0))
        (host:encapsulate 'heddle::%skip-chars 'count-calls
                          (lambda (f skip input start end)
                            (let ((j (funcall f skip input start end)))
                              (incf calls) (incf passed (- j start))
                              j)))
        (unwind-protect
             (let* ((cr (compiled "\\p{Lu}\\p{Lu}\\d" :backend :thompson :captures nil))
                    (text (simple (with-output-to-string (o)
                                    (dotimes (k 200) (write-string "η σοφία της γνώσης και η αλήθεια " o))))))
               (heddle:xpath-regex-match-p cr text)
               (setf calls 0 passed 0)
               (check "skip page: text of an alphabet past ASCII is passed by the page, not stepped through"
                      '(nil t t)
                      (list (and (heddle:xpath-regex-match-p cr text) t)
                            (<= calls 4) (> passed (- (length text) 64)))))
          (host:unencapsulate 'heddle::%skip-chars 'count-calls))))))

(defun test-tracked ()
  "The cached thread lists (tracked.lisp): a pinned run's groups where two
   threads are alive. The same matches and groups as the Pike VM, anchored
   and searched, over random patterns and inputs with long runs in them;
   the groups of the patterns it was made for; that it is what runs for
   them, and is not for a cold regex, one with a context assert, or with
   its flag off; and that a regex whose lists pass their budget stops
   using it and is still answered right."
  (let ((rs (host:seed-random-state 20261012))
        ;; the path measured, on whatever the run's flags: a warm regex, whose
        ;; states an alphabet keys, and the search DFAs to pin a run after
        (heddle:*regex-backend* :thompson) (heddle:*dfa-warm-work* 0)
        (heddle:*alphabet-compression* t) (heddle:*search-dfa-enabled* t)
        (heddle:*bounded-backtracker-enabled* t) (heddle:*tracked-enabled* t)
        ;; one-pass first, as it is tried: the checks of where a run goes
        ;; assume it (the comparison with the Pike VM binds it both ways)
        (heddle:*onepass-enabled* t)
        (heddle:*literal-groups-enabled* nil))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (all (cr s)
               ;; the first match, and every match, each with its groups
               (flet ((seen (m) (and m (list (heddle:match-result-start m) (heddle:match-result-end m)
                                             (coerce (heddle:match-result-groups m) 'list)))))
                 (list (seen (heddle:xpath-regex-scan cr s))
                       (mapcar #'seen (heddle:xpath-regex-scan-all cr s)))))
             (pike (cr s)
               (let ((heddle:*onepass-enabled* nil) (heddle:*search-dfa-enabled* nil)
                     (heddle:*bounded-backtracker-enabled* nil) (heddle:*tracked-enabled* nil))
                 (all cr s)))
             (groups (pattern s)
               (let ((m (heddle:xpath-regex-scan (compiled pattern :backend :thompson) s)))
                 (and m (map 'list (lambda (g) (and g (subseq s (car g) (cdr g))))
                             (subseq (heddle:match-result-groups m) 1)))))
             (tracked-p (cr) (and (heddle::compiled-thompson-regex-tracked cr) t)))
      ;; 1. the Pike VM's answers
      (let ((checks 0) (first-diff nil) (misses 0) (ran 0))
        (dolist (onepass '(t nil))
          (dotimes (round 250)
            (let* ((heddle:*onepass-enabled* onepass)
                   (p (format nil "~:[~;^~]~{~a~}~:[~;$~]" (zerop (random 3 rs))
                              (loop repeat (1+ (random 4 rs))
                                    collect (pick '("(a|ab)" "(c|bcd)" "(d*)" "(a+)" "(\\w+)=" "(.+)/" "(.*)" "([^/]+)"
                                                    "(b|bc)?" "(\\w+)" "(\\d+)" "=" "/" "(a|b)*" "(.)" "((a)|b)+"
                                                    "(a*)(a*)" "((a*)b?)*" "(a|(b))+" "(.*?)" "(a+?)" "(\\w*)(\\w)"
                                                    "((.)(.))*" "(.)?(.+)")))
                              (zerop (random 3 rs))))
                   (cr (handler-case (compiled p :backend :thompson) (error () nil))))
              (when (and cr (not (heddle::compiled-thompson-regex-exact cr)))
                (dotimes (q 6)
                  (let ((s (coerce (with-output-to-string (o)
                                     (dotimes (piece (random 6 rs))
                                       (let ((c (pick "abcd1=/")))
                                         (dotimes (j (random (pick '(2 4 12 40)) rs)) (write-char c o)))
                                       (dotimes (j (random 3 rs)) (write-char (pick "abcd1=/ é") o))))
                                   'simple-string)))
                    (incf checks)
                    (let ((mine (all cr s)) (again (all cr s)) (want (pike cr s)))
                      (unless (or first-diff (and (equal mine want) (equal again want)))
                        (setf first-diff (list p onepass s mine want))))))
                (incf misses (heddle::compiled-thompson-regex-tracked-misses cr))
                (when (tracked-p cr) (incf ran))))))
        (check (format nil "tracked: scan and scan-all = the Pike VM over ~d inputs" checks) nil first-diff)
        (check "tracked: no run found the search's match missing" 0 misses)
        (check (format nil "tracked: the cached lists answered a fair share of those patterns (~d of 500)" ran)
               t (> ran 150)))
      ;; 2. the groups it was made for
      (check "tracked: (\\w+)=(\\d+), where = is a word character too" '(("key12" "36") ("a=b" "3"))
             (list (groups "(\\w+)=(\\d+)" "see key12=36;") (groups "(\\w+)=(\\d+)" "a=b=3")))
      (check "tracked: (.+)/([^/]+), the last / of a path" '("usr/local/lib" "file.txt")
             (groups "^(.+)/([^/]+)$" "usr/local/lib/file.txt"))
      (check "tracked: (a|ab)(c|bcd)(d*), the first alternative that leads to a match" '("a" "bcd" "")
             (groups "^(a|ab)(c|bcd)(d*)$" "abcd"))
      (check "tracked: a group the match did not go through is unset, and one it left keeps what it had"
             '((nil "b") ("b" "a"))
             (list (groups "^(?:(a)|(b))$" "b") (groups "^((a)|b)+$" "ab")))
      ;; a run of one transition whose cells take two steps to settle: the short
      ;; step, taken one application sooner, leaves group 3 unset and gives its
      ;; character to group 4 (found by a search for an input that would tell)
      (check "tracked: a run's short step waits for the cells that settle" '("a" nil "d" "dccc" "1")
             (groups "^(a|(b))+(.)?(.+)(.+)/" "aaddccc1/"))
      ;; 3. where it runs
      (flet ((after (pattern s &rest flags)
               (let ((cr (apply #'compiled pattern :backend :thompson flags)))
                 (dotimes (k 40) (heddle:xpath-regex-scan cr s))
                 (list (tracked-p cr) (and (heddle::compiled-thompson-regex-bt cr) t)
                       (heddle::compiled-thompson-regex-tracked-off cr)))))
        (check "tracked: an ambiguous pattern is read by the cached lists, not the backtracker" '(t nil nil)
               (after "(\\w+)=(\\d+)" "see key12=36;"))
        (check "tracked: a one-pass pattern never comes to them" '(nil nil nil)
               (after "(\\d+)-(\\d+)" "on 2026-10 it"))
        ;; a line anchor reads the character before its position, which a
        ;; thread list here does not hold
        (check "tracked: nor does one with a context assert" nil
               (first (after "^(\\w+)=(\\d+)$" (format nil "see~%key12=36~%more") :multiline t)))
        (check "tracked: nor any with *TRACKED-ENABLED* off" '(nil t nil)
               (let ((heddle:*tracked-enabled* nil)) (after "(\\w+)=(\\d+)" "see key12=36;")))
        ;; (the Pike VM reads it: no search DFAs yet to pin a run for the backtracker)
        (check "tracked: nor a regex that is not warm" '(nil nil nil)
               (let ((heddle:*dfa-warm-work* 1000000)) (after "(\\w+)=(\\d+)" "see key12=36;")))
        ;; nor an anchored one, whose run is pinned with no search before it
        (check "tracked: nor an anchored regex that is not warm" nil
               (let ((heddle:*dfa-warm-work* 1000000)) (first (after "^(\\w+)=(\\d+)$" "key12=36")))))
      ;; a state per thread list, and few: the lists of (\w+)=(\d+) over its text
      (let ((cr (compiled "(\\w+)=(\\d+)" :backend :thompson)))
        (dotimes (k 3) (heddle:xpath-regex-scan-all cr "key1=2; another=345; a=b=6 x==7"))
        (check "tracked: (\\w+)=(\\d+) keeps a handful of thread lists" t
               (<= 3 (hash-table-count (heddle::tkb-states (heddle::compiled-thompson-regex-tracked cr))) 8))
        ;; and the transitions of its runs, from a list to itself, have fewer
        ;; cells to write than their maps hold: the \w+ of "another", the \d+ of 345
        (check "tracked: a run's transition has its volatile cells, fewer than its map's" t
               (let ((short 0))
                 (loop for v being the hash-values of (heddle::tkb-states (heddle::compiled-thompson-regex-tracked cr))
                       do (loop for tr across v
                                when (and (simple-vector-p tr) (= (length tr) 4) (svref tr 2)
                                          (eq (svref tr 0) v)
                                          (< (length (svref tr 2)) (length (svref tr 1))))
                                  do (incf short)))
                 (>= short 2))))
      ;; a transition taken again and again: which of its map's cells go on
      ;; changing, and how many steps the others take to settle
      (flet ((cells (&rest map)
               (multiple-value-bind (volatile depth)
                   (heddle::%tracked-loop-cells (coerce map '(simple-array fixnum (*))))
                 (list (coerce volatile 'list) depth))))
        (check "tracked: cells that copy themselves settle at once; the position's cell, and one that copies it, never; a chain to a settled cell in its length; a ring of cells never"
               '((() 0) ((1) 1) ((3 4) 2) ((0 1) 0))
               (list (cells 0 1 2) (cells 0 -1 0) (cells 0 0 1 -1 3) (cells 1 0 2))))
      ;; a map's writes as moves made one after another in the rows themselves
      ;; (%TRACKED-MOVES): the rows a map makes all at once, for random maps,
      ;; with cells that copy one another round a ring among them
      (let ((asked 0) (wrong nil))
        (dotimes (round 400)
          (let* ((n (1+ (random 12 rs)))
                 (map (make-array n :element-type 'fixnum))
                 (before (make-array (1+ n) :element-type 'fixnum))
                 (at 1000))
            (dotimes (x n)
              (setf (aref map x) (if (zerop (random 5 rs)) -1 (random n rs))
                    (aref before x) (random 100 rs)))
            ;; now and then a ring, of all the cells or of two of them
            (case (random 6 rs)
              (0 (dotimes (x n) (setf (aref map x) (mod (1+ x) n))))
              (1 (when (> n 1) (setf (aref map 0) 1 (aref map 1) 0))))
            (let ((want (make-array n))
                  (rows (copy-seq before))
                  (moves (heddle::%tracked-moves
                          map (loop for x below n unless (= (aref map x) x) collect x) n)))
              (dotimes (x n)
                (setf (svref want x) (if (minusp (aref map x)) at (aref before (aref map x)))))
              (loop for i from 0 below (length moves) by 2
                    do (let ((source (aref moves (1+ i))))
                         (setf (aref rows (aref moves i)) (if (minusp source) at (aref rows source)))))
              (incf asked)
              (unless (or wrong (every #'eql want (subseq rows 0 n)))
                (setf wrong (list (coerce map 'list) (coerce moves 'list)))))))
        (check (format nil "tracked: a map's moves, made in place one after another, give the rows the map gives at once, over ~d maps" asked)
               nil wrong))
      ;; 4. the budget: a pattern whose lists are many. It stops using them, and
      ;; is answered the same before and after
      (let ((cr (compiled "^((a|b)*)a(a|b)(a|b)(a|b)(a|b)(a|b)(a|b)(a|b)(a|b)(a|b)(a|b)(a|b)$" :backend :thompson))
            (wrong nil) (asked 0))
        (dotimes (round 600)
          (let ((s (coerce (loop repeat (+ 10 (random 22 rs)) collect (pick "ab")) 'simple-string)))
            (incf asked)
            (unless (or wrong (equal (all cr s) (pike cr s)))
              (setf wrong s))))
        (check (format nil "tracked: a regex whose lists pass ~d stops using them" heddle::+tracked-max-states+) t
               (and (heddle::compiled-thompson-regex-tracked-off cr) t))
        (check (format nil "tracked: and is answered as the Pike VM answers before and after, over ~d inputs" asked)
               nil wrong)))))

(defun test-tracked-search ()
  "The cached thread lists seeded at every position (tracked.lisp:
   TRACKED-SEARCH): a search's match and its groups in one pass. The same
   matches and groups as with it off, over random patterns and texts with
   gaps between the matches; that it is what runs where matches come close
   together, and the search DFAs where they do not; that a pass which reads
   its budget with no match gives up and is counted; and where it is not
   asked at all."
  (let ((rs (host:seed-random-state 20261016))
        ;; the path measured, on whatever the run's flags
        (heddle:*regex-backend* :thompson) (heddle:*dfa-warm-work* 0)
        (heddle:*alphabet-compression* t) (heddle:*search-dfa-enabled* t)
        (heddle:*bounded-backtracker-enabled* t) (heddle:*tracked-enabled* t)
        (heddle::*tracked-search-enabled* t)
        ;; one-pass would be tried first, and the lists not searched by
        (heddle:*onepass-enabled* nil)
        (heddle:*literal-groups-enabled* nil)
        (searches 0) (answered 0) (spans 0))
    (host:encapsulate 'heddle::tracked-search 'count-calls
                      (lambda (f &rest args)
                        (let ((values (multiple-value-list (apply f args))))
                          (incf searches)
                          (unless (eq (first values) :fallback) (incf answered))
                          (values-list values))))
    (host:encapsulate 'heddle::search-dfa-span 'count-calls
                      (lambda (f &rest args) (incf spans) (apply f args)))
    (unwind-protect
         (labels ((pick (seq) (elt seq (random (length seq) rs)))
                  (simple (string) (coerce string '(simple-array character (*))))
                  (all (cr s)
                    (mapcar (lambda (m) (list (heddle:match-result-start m) (heddle:match-result-end m)
                                              (coerce (heddle:match-result-groups m) 'list)))
                            (heddle:xpath-regex-scan-all cr s)))
                  (counts (cr s)
                    ;; (matches, searches by the lists, answered by them, by the DFAs)
                    (setf searches 0 answered 0 spans 0)
                    (list (length (all cr s)) searches answered spans))
                  (sums (cr)
                    (list (heddle::compiled-thompson-regex-search-gaps cr)
                          (heddle::compiled-thompson-regex-search-lens cr)
                          (heddle::compiled-thompson-regex-search-seen cr))))
           ;; 1. the answers
           (let ((asked 0) (wrong nil))
             (setf searches 0 answered 0)
             (dotimes (round 300)
               (let* ((p (format nil "~{~a~}~:[~;$~]"
                                 (loop repeat (1+ (random 4 rs))
                                       collect (pick '("(a|ab)" "(c|bcd)" "(d*)" "(a+)" "(\\w+)=" "(.+)/" "(.*)" "([^/]+)"
                                                       "(b|bc)?" "(\\w+)" "(\\d+)" "=" "/" "(a|b)*" "(.)" "((a)|b)+"
                                                       "(a*)(a*)" "((a*)b?)*" "(a|(b))+" "(.*?)" "(a+?)" "(\\w*)(\\w)"
                                                       "(\\S+)\\s*" "(x|$)" "(é|b)")))
                                 (zerop (random 4 rs))))
                      (cr (handler-case (compiled p :backend :thompson) (error () nil))))
                 (when (and cr (not (heddle::compiled-thompson-regex-exact cr)))
                   (dotimes (q 6)
                     (let ((s (simple (with-output-to-string (o)
                                        (dotimes (piece (random 8 rs))
                                          (let ((c (pick "abcd1=/x")))
                                            (dotimes (j (random (pick '(2 4 12)) rs)) (write-char c o)))
                                          (write-string (pick (list "" " " "; " (string #\Newline) "é" "  ,  "
                                                                    (make-string (random 200 rs) :initial-element #\Space)))
                                                        o))))))
                       (incf asked)
                       (let ((mine (all cr s)) (again (all cr s))
                             (want (let ((heddle::*tracked-search-enabled* nil)) (all cr s))))
                         (unless (or wrong (and (equal mine want) (equal again want)))
                           (setf wrong (list p s mine want)))))))))
             (check (format nil "tracked search: the matches and groups of the search DFAs and a pinned pass, over ~d texts" asked)
                    nil wrong)
             (check "tracked search: and most of those searches were the lists', and answered by them"
                    t (and (> searches 2000) (> (* 2 answered) searches))))
           ;; 2. where it runs
           (let ((pairs (simple (with-output-to-string (o) (dotimes (k 200) (format o "key~d=~d; " k (* 3 k))))))
                 (sparse (simple (with-output-to-string (o)
                                   (dotimes (k 40) (format o "~300@a key~d=~d;" "" k (* 3 k)))))))
             ;; (\w+)=(\w+), not (\w+)=(\d+): that one's groups follow from
             ;; its last = (%LITERAL-GROUPS), and the lists are not asked
             (let ((cr (compiled "(\\w+)=(\\w+)" :backend :thompson)))
               (check "tracked search: the groups of (\\w+)=(\\w+), and the start of a match that is not where the search began"
                      '((2 9 (nil (2 . 6) (7 . 9))) (11 19 (nil (11 . 15) (16 . 19))))
                      (all cr (simple "; key1=36; key2=372")))
               ;; 200 matches and the search that finds no more
               (check "tracked search: matches that come close together are each found and read in one pass, the search DFAs not asked"
                      '(200 201 201 0) (counts cr pairs)))
             (let ((cr (compiled "(\\w+)=(\\w+)" :backend :thompson)))
               ;; the first search reads its budget of 64 and gives up; the
               ;; sums then say a long gap, and the rest go to the DFAs
               (check "tracked search: a pass that reads its budget with no match gives up, is counted, and the search DFAs answer from then"
                      ;; four budgets for the pass given up, then the DFAs' match,
                      ;; 301 characters in and 6 long
                      '((40 1 0 41) (557 6 2) nil)
                      (list (counts cr sparse)
                            (progn (let ((fresh (compiled "(\\w+)=(\\w+)x?" :backend :thompson)))
                                     (heddle:xpath-regex-scan fresh sparse)
                                     (sums fresh)))
                            (heddle::%tracked-search-wanted-p cr)))
               ;; and close together again, they come back: the DFAs' matches
               ;; are counted too, and the sums halved now and then
               (check "tracked search: matches that come close together again are the lists' again"
                      t (progn (dotimes (k 12) (all cr pairs))
                               (equal '(200 201 201 0) (counts cr pairs)))))
             (check "tracked search: not with its flag off, nor while one-pass is tried, nor for an anchored pattern"
                    '((200 0 0 201) (199 0 0 200) (1 0 0 0))
                    (list (let ((heddle::*tracked-search-enabled* nil))
                            (counts (compiled "(\\w+)=(\\d+)" :backend :thompson) pairs))
                          (let ((heddle:*onepass-enabled* t))
                            (counts (compiled "(\\d+); (k)" :backend :thompson) pairs))
                          (counts (compiled "^(\\w+)=(\\d+)" :backend :thompson) pairs))))
           ;; 3. the sums
           (let ((cr (compiled "(\\w+)=(\\d+)" :backend :thompson)))
             (flet ((wanted-after (gap len times)
                      (setf (heddle::compiled-thompson-regex-search-gaps cr) 0
                            (heddle::compiled-thompson-regex-search-lens cr) 0
                            (heddle::compiled-thompson-regex-search-seen cr) 0)
                      (dotimes (k times) (heddle::%tracked-search-note cr gap len))
                      (and (heddle::%tracked-search-wanted-p cr) t)))
               (check "tracked search: wanted while the characters before a match are no more than those in it and sixteen"
                      '(t t nil t nil)
                      (list (wanted-after 0 0 0) (wanted-after 26 10 20) (wanted-after 27 10 20)
                            (wanted-after 16 0 5) (wanted-after 17 0 5)))
               (check "tracked search: the sums are halved at 256 matches"
                      '(2550 5100 255 1280 2560 128)
                      (progn (wanted-after 10 20 255)
                             (append (sums cr) (progn (heddle::%tracked-search-note cr 10 20) (sums cr)))))))
           ;; a pattern only `$` can begin: no thread at a place that is not
           ;; the end, so nothing to search by, and the DFAs answer
           (check "tracked search: a search with no thread to begin with, or none left before a match, is the search DFAs'"
                  '(((2 2 (nil (2 . 2)))) (1 1 0 1) ((2 2 (nil (2 . 2) (2 . 2)))) (1 1 0 1))
                  (let ((ends (compiled "$(a?)" :backend :thompson))
                        (either (compiled "(^a|$)(b?)" :backend :thompson)))
                    (list (all ends (simple "ab")) (counts ends (simple "ab"))
                          (all either (simple "cc")) (counts either (simple "cc")))))
           ;; a match longer than the budget is not given up once it is in hand,
           ;; and the budget grows with the matches: 64, and twice what a match
           ;; and the characters before it have come to
           (let ((tails (simple (with-output-to-string (o)
                                  (dotimes (k 30) (format o "k=~150,,,'x@a~%" "")))))
                 (heads (simple (with-output-to-string (o)
                                  (dotimes (k 30) (format o "~150,,,'k@a=1; " ""))))))
             (check "tracked search: a match in hand is read to its end whatever the budget, and the sums count it"
                    ;; a newline before each match but the first
                    '((30 31 31 0) (29 4560 30))
                    (let ((cr (compiled "(\\w+)=(.*)" :backend :thompson)))
                      (list (counts cr tails) (sums cr))))
             (check "tracked search: the budget grows to twice what the matches have come to"
                    ;; the first search gives up at 64, the DFAs answer it and
                    ;; the next, and the rest are the lists'
                    '(30 30 29 2)
                    (counts (compiled "(\\w+)=(\\w+)" :backend :thompson) heads)))
           ;; the state budget: the lists of a pattern with many, searched by
           (let ((cr (compiled "((a|b)*)a(a|b)(a|b)(a|b)(a|b)(a|b)(a|b)(a|b)(a|b)(a|b)(a|b)(a|b)c" :backend :thompson))
                 (wrong nil) (asked 0))
             (dotimes (round 600)
               (let ((s (simple (format nil "~{~a~}c ~{~a~}c"
                                        (loop repeat (+ 10 (random 22 rs)) collect (pick "ab"))
                                        (loop repeat (+ 10 (random 22 rs)) collect (pick "ab"))))))
                 (incf asked)
                 (unless (or wrong (equal (all cr s) (let ((heddle::*tracked-search-enabled* nil)) (all cr s))))
                   (setf wrong s))))
             (check (format nil "tracked search: a regex whose seeded lists pass ~d stops searching by them, and is not asked again"
                            heddle::+tracked-max-states+)
                    '(t 0)
                    (list (and (heddle::compiled-thompson-regex-tracked-search-off cr) t)
                          ;; its sums would have it asked
                          (progn (setf (heddle::compiled-thompson-regex-search-gaps cr) 0)
                                 (second (counts cr (simple "abababababababababc"))))))
             (check (format nil "tracked search: and is answered the same before and after, over ~d inputs" asked)
                    nil wrong)))
      (host:unencapsulate 'heddle::tracked-search 'count-calls)
      (host:unencapsulate 'heddle::search-dfa-span 'count-calls))))

(defun test-reverse-other ()
  "A test for a match from a literal its prefix may hold (search-dfa.lisp:
   %AST-REVERSE-OTHER, %REVERSE-OTHER-MATCH-P). %FIND-LITERAL finds the same
   place whichever of the literal's characters it seeks. The literal chosen
   is the rarest-looking of those after the first, and none where the
   pattern does not allow it. match-p answers as it does with the search
   from literals off, over random patterns and texts, the probe and the
   budget turning it off along the way. And it is used where it pays, left
   where it does not, and given up on a text that would make it quadratic."
  (let ((rs (host:seed-random-state 20261013))
        ;; the path measured, on whatever the run's flags
        (heddle:*regex-backend* :thompson) (heddle:*dfa-warm-work* 0)
        (heddle:*search-dfa-enabled* t) (heddle:*reverse-inner-enabled* t)
        (heddle:*alphabet-compression* t)
        ;; from the literals: a class would be tried before them
        ;; (TEST-REVERSE-CLASS)
        (heddle:*reverse-class-enabled* nil))
    (flet ((pick (seq) (elt seq (random (length seq) rs)))
           (simple (string) (coerce string '(simple-array character (*))))
           (other (cr) (heddle::compiled-thompson-regex-reverse-other cr))
           (first-ri (cr) (heddle::compiled-thompson-regex-reverse-inner cr)))
      ;; 1. %FIND-LITERAL by any of the literal's characters. Called, not
      ;; compiled in here as its INLINE declamation would have it: a copy made
      ;; when this file was compiled is not the function a later load defines
      ;; (a mutant of it passed this check until this was declared)
      (let ((asked 0) (wrong nil))
        (declare (notinline heddle::%find-literal))
        (dotimes (round 600)
          (let* ((literal (simple (coerce (loop repeat (1+ (random 5 rs)) collect (pick "ab z")) 'string)))
                 (text (simple (coerce (loop repeat (random 60 rs) collect (pick "ab z")) 'string)))
                 (from (random (1+ (length text)) rs))
                 (end (+ from (random (1+ (- (length text) from)) rs)))
                 (want (search literal text :start2 from :end2 end)))
            (dotimes (anchor (length literal))
              (incf asked)
              (unless (or wrong (eql want (heddle::%find-literal literal text from end anchor)))
                (setf wrong (list literal text from end anchor want))))))
        (check (format nil "reverse other: %FIND-LITERAL finds the same place by any of the literal's characters, over ~d asks" asked)
               nil wrong))
      (check "reverse other: a literal's rarest-looking character is the one sought, the first of them where several are as rare"
             '(8 0 2 0 1 0)
             (mapcar #'heddle::%literal-anchor (list " at hostz" "x" "ing" " " "eZe" "aa")))
      ;; 2. the literal chosen
      (flet ((chosen (pattern &rest flags)
               (let ((ri (other (apply #'compiled pattern :backend :thompson :captures nil flags))))
                 (and ri (heddle::ri-literal ri)))))
        (check "reverse other: the rarest-looking literal after the first, a rare one before a long one; none for one run, a pattern that begins with a literal or with ^, or a prefix that is not plain in any branch"
               '("x" " at hostz" "x" "z9" "z" nil nil nil nil nil)
               (mapcar #'chosen '("[a-z]+ \\d+x" "\\w+: value \\d+ at hostz" "(\\w+) (\\d+)x" "\\d+ab\\d+z9\\d+ab"
                                  "\\d+q\\d+aaaa\\d+z\\d"
                                  "[a-z]+ing" "foo\\d+bar" "^\\w+ \\d+x" "(^|a)b+ \\d+x" "(a|^)b+ \\d+x")))
        ;; %FIND-LITERAL compares characters as they are
        (check "reverse other: none for a pattern that ignores case" nil
               (chosen "[a-z]+ \\d+x" :case-insensitive t)))
      ;; 3. the answers
      (let ((asked 0) (wrong nil) (used 0))
        (dotimes (round 300)
          (let* ((p (format nil "~a~a~a~a~a"
                            (pick '("[a-z]+" "\\w+" "(a|ab)*c" "[ax]+" "\\d+" ".*" ".+?" "(x|y)+"))
                            (pick '("x" "ab" " z" "=" "-"))
                            (pick '("" "\\d+" "[a-z]*" "\\s*"))
                            (pick '("x" "y" " at z" "b=" ""))
                            (pick '("" "\\d" "[a-z]*" "$"))))
                 (cr (handler-case (compiled p :backend :thompson :captures nil) (error () nil))))
            (when cr
              (dotimes (q 8)
                (let* ((text (simple (with-output-to-string (o)
                                       (dotimes (piece (random 30 rs))
                                         (write-string (pick '("a" "ab" "x" "y" " " "7" "=" "-" " at z" "abx" "c" "b=" "xx" "z")) o)
                                         (when (zerop (random 6 rs)) (dotimes (j (random 20 rs)) (write-char (pick "ax ") o)))))))
                       (off (let ((heddle:*reverse-inner-enabled* nil))
                              (and (heddle:xpath-regex-match-p cr text) t))))
                  (incf asked)
                  (unless (or wrong (eq off (and (heddle:xpath-regex-match-p cr text) t)))
                    (setf wrong (list p text off)))))
              (when (or (other cr) (first-ri cr)) (incf used)))))
        (check (format nil "reverse other: match-p = the search with no literal to start from, over ~d asks (~d of 300 patterns had one)" asked used)
               nil wrong))
      ;; 4. where it is used
      (let ((calls 0) (decided 0))
        (host:encapsulate 'heddle::%reverse-other-match-p 'count-calls
                          (lambda (f ri fwd input start end)
                            (multiple-value-bind (hit sure) (funcall f ri fwd input start end)
                              (incf calls) (when sure (incf decided))
                              (values hit sure))))
        (unwind-protect
             (flet ((after (pattern text n)
                      ;; (answer calls decided other-off first-off) after N tests of TEXT
                      (let ((cr (compiled pattern :backend :thompson :captures nil)) (text (simple text)) (answer nil))
                        (setf calls 0 decided 0)
                        (dotimes (k n) (setf answer (and (heddle:xpath-regex-match-p cr text) t)))
                        (list answer calls decided
                              (and (other cr) (heddle::ri-off (other cr)) t)
                              (and (first-ri cr) (heddle::ri-off (first-ri cr)) t)))))
               (let ((prose (with-output-to-string (o) (dotimes (k 400) (format o "the quick brown fox ~d jumps over the lazy dog. " k)))))
                 ;; the first test starts from the first literal, the space, and
                 ;; gives it up when what it has read, back and forward, passes the
                 ;; text's length (%REVERSE-INNER-SPAN); then, in the same test, from
                 ;; the x, as are the four after it, and each is answered
                 (check "reverse other: [a-z]+ \\d+x is tested from its x once its space has been given up, a miss and a hit"
                        '((nil 5 5 nil t) (t 5 5 nil t))
                        (list (after "[a-z]+ \\d+x" prose 5)
                              (after "[a-z]+ \\d+x" (concatenate 'string prose "abc 12x") 5)))
                 (check "reverse other: a literal that comes every few characters is tried once and dropped by its probe"
                        '(nil 1 0 t t) (after "(fox|dog) \\d+ [A-Z]" prose 5))
                 (check "reverse other: a pattern's one literal, which its prefix can hold, is started from too"
                        '(nil 5 5 nil nil) (after "[a-z]+ing" prose 5))
                 (check "reverse other: none with *REVERSE-INNER-ENABLED* off" 0
                        (second (let ((heddle:*reverse-inner-enabled* nil)) (after "[a-z]+ \\d+x" prose 5))))
                 ;; every x of this text has letters and spaces behind it back to the
                 ;; start, and no digit: reading back from each would be the square of
                 ;; the length. The reading is counted, and past the text's length the
                 ;; literal is given up, long before its probe would have spoken
                 (flet ((given-up (lead start)
                          ;; (answer calls decided off, and before its probe spoke) of one
                          ;; test of the text, LEAD before it, from START
                          (let* ((cr (compiled "\\d[a-z ]*x" :backend :thompson :captures nil))
                                 (text (simple (with-output-to-string (o)
                                                 (write-string lead o)
                                                 (dotimes (k 300) (write-string "ab x cd x " o))))))
                            ;; a first use, which is what makes a regex its search DFAs
                            (heddle:xpath-regex-match-p cr (simple "zz"))
                            (setf calls 0 decided 0)
                            (list (and (heddle::search-dfa-match-p cr text start (length text)) t) calls decided
                                  (and (heddle::ri-off (first-ri cr)) t)
                                  (< (heddle::ri-seen (first-ri cr)) heddle::+ro-probe+)))))
                   ;; read back to the input's start; to a search's start past it; and to
                   ;; a character that ends the reading, each time
                   (check "reverse other: a text that would make the reading quadratic is answered by stepping, and the literal given up"
                          '((nil 1 0 t t) (nil 1 0 t t) (nil 1 0 t t))
                          (list (given-up "" 0) (given-up "" 10) (given-up "!" 0))))))
          (host:unencapsulate 'heddle::%reverse-other-match-p 'count-calls)))
      ;; 5. the same over UTF-8 octets (%REVERSE-OTHER-MATCH-P-OCTETS), which
      ;; reads the prefix backwards a sequence at a time
      (let ((heddle:*octet-match-enabled* t))
        ;; the character before a place, against the forward reading: at every
        ;; boundary the forward reading makes, and none inside a sequence or
        ;; with the floor past its lead
        (let ((asked 0) (wrong nil))
          (dotimes (round 300)
            (let* ((s (coerce (loop repeat (random 12 rs) collect (pick "aé中😀 z")) 'string))
                   (o (%octets s))
                   (starts (let ((i 0) (seen '()))
                             (loop while (< i (length o))
                                   do (push i seen) (incf i (nth-value 1 (heddle::%utf8-char-at o i (length o)))))
                             (nreverse (cons (length o) seen)))))
              (loop for (a b) on starts while b
                    do (incf asked)
                       (multiple-value-bind (ch at) (heddle::%utf8-char-before o b 0)
                         (unless (or wrong (and (eql ch (heddle::%utf8-char-at o a (length o))) (eql at a)
                                                (or (= b (1+ a)) (null (heddle::%utf8-char-before o b (1+ a))))
                                                (null (heddle::%utf8-char-before o b b))))
                           (setf wrong (list s a b ch at)))))
              (dotimes (i (length o))
                (unless (member i starts)
                  (incf asked)
                  (unless (or wrong (null (heddle::%utf8-char-before o i 0)))
                    (setf wrong (list :inside s i)))))))
          (check (format nil "reverse other: the character before a place in UTF-8 octets = the forward reading's, over ~d asks" asked)
                 nil wrong))
        ;; %FIND-OCTETS-BY by any of the needle's octets
        (let ((asked 0) (wrong nil))
          (dotimes (round 300)
            (let* ((needle (%octets (coerce (loop repeat (1+ (random 4 rs)) collect (pick "ab z")) 'string)))
                   (buffer (%octets (coerce (loop repeat (random 60 rs) collect (pick "ab z")) 'string)))
                   (from (random (1+ (length buffer)) rs))
                   (end (+ from (random (1+ (- (length buffer) from)) rs)))
                   (want (search needle buffer :start2 from :end2 end)))
              (dotimes (anchor (length needle))
                (incf asked)
                (unless (or wrong (eql want (heddle::%find-octets-by needle buffer from end anchor)))
                  (setf wrong (list needle buffer from end anchor want))))))
          (check (format nil "reverse other: %FIND-OCTETS-BY finds the same place by any of the needle's octets, over ~d asks" asked)
                 nil wrong))
        ;; the answers: a range of octets, with octets before and after it, as
        ;; the string it encodes with no literal to start from
        (let ((asked 0) (wrong nil))
          (dotimes (round 300)
            (let* ((p (format nil "~a~a~a~a~a"
                              (pick '("[a-z]+" "\\w+" "(a|ab)*c" "[ax]+" "\\d+" ".*" ".+?" "(x|y)+" "\\p{L}+" "[^ ]+"))
                              (pick '("x" "ab" " z" "=" "-" "é" "中="))
                              (pick '("" "\\d+" "[a-z]*" "\\s*"))
                              (pick '("x" "y" " at z" "b=" "" "é"))
                              (pick '("" "\\d" "[a-z]*" "$"))))
                   (cr (handler-case (compiled p :backend :thompson :captures nil) (error () nil))))
              (when cr
                (dotimes (q 8)
                  (let* ((text (with-output-to-string (o)
                                 (dotimes (piece (random 30 rs))
                                   (write-string (pick '("a" "ab" "x" "y" " " "7" "=" "-" " at z" "abx" "c" "b=" "xx" "z"
                                                         "é" "中" "中=" "😀"))
                                                 o)
                                   (when (zerop (random 6 rs))
                                     (dotimes (j (random 20 rs)) (write-char (pick "ax é") o))))))
                         (lead (%octets "é9"))
                         (wide (concatenate '(simple-array (unsigned-byte 8) (*)) lead (%octets text) (%octets "中a")))
                         (start (length lead)) (end (- (length wide) 4))
                         (want (let ((heddle:*reverse-inner-enabled* nil))
                                 (and (heddle:xpath-regex-match-p cr text) t))))
                    (dotimes (again 2)
                      (incf asked)
                      (unless (or wrong (eq want (and (heddle:xpath-regex-match-range-p cr wide start end) t)))
                        (setf wrong (list p text want)))))))))
          (check (format nil "reverse other: over octets, match-p = the string's with no literal to start from, over ~d asks" asked)
                 nil wrong))
        ;; the forward search over octets, anchored at a place in the value: only
        ;; a match that starts there, and what stands before the place as it is
        ;; told (a line's start after a newline, not after a letter)
        (let* ((cr (compiled "^b\\d" :backend :thompson :captures nil :multiline t))
               (o (%octets (format nil "ab1~%b2 b3"))))
          (heddle:xpath-regex-match-p cr (simple (format nil "zz~%zz")))
          (let ((fwd (heddle::%search-dfas cr)))
            (flet ((at (start anchored prev)
                     (and (heddle::%search-forward-octets fwd o start (length o) anchored prev) t)))
              (check "reverse other: the forward search over octets, anchored, finds only a match at its start, and reads what stands before as told"
                     '(t nil t nil t)
                     (list (at 1 nil :word)       ; a search from the b of ab1 finds b2
                           (at 1 t :word)         ; anchored there, after a letter: no line starts
                           (at 4 t :newline)      ; anchored at b2, after the newline
                           (at 7 t :other)        ; anchored at b3, after a space
                           (at 1 t :start))))))   ; and told the b of ab1 begins the value
        ;; where it is used
        (let ((calls 0) (decided 0))
          (host:encapsulate 'heddle::%reverse-other-match-p-octets 'count-calls
                            (lambda (f ri fwd buffer start end)
                              (multiple-value-bind (hit sure) (funcall f ri fwd buffer start end)
                                (incf calls) (when sure (incf decided))
                                (values hit sure))))
          (unwind-protect
               (flet ((after (pattern text n &optional (lead ""))
                        ;; (answer calls decided other-off first-off) after N tests of
                        ;; TEXT's octets, LEAD's standing before the range
                        (let* ((cr (compiled pattern :backend :thompson :captures nil))
                               (o (%octets (concatenate 'string lead text)))
                               (start (length (%octets lead)))
                               (answer nil))
                          (heddle:xpath-regex-match-p cr (simple "zz"))
                          (setf calls 0 decided 0)
                          (dotimes (k n)
                            (setf answer (and (heddle:xpath-regex-match-range-p cr o start (length o)) t)))
                          (list answer calls decided
                                (and (other cr) (heddle::ri-off (other cr)) t)
                                (and (first-ri cr) (heddle::ri-off (first-ri cr)) t))))
                      (given-up (text lead)
                        ;; AFTER one test, and whether the first literal was given up
                        ;; before its probe had seen enough to speak
                        (let* ((cr (compiled "\\d[a-z ]*x" :backend :thompson :captures nil))
                               (o (%octets (concatenate 'string lead text)))
                               (start (length (%octets lead))))
                          (heddle:xpath-regex-match-p cr (simple "zz"))
                          (setf calls 0 decided 0)
                          (list (and (heddle:xpath-regex-match-range-p cr o start (length o)) t) calls decided
                                (and (heddle::ri-off (first-ri cr)) t)
                                (< (heddle::ri-seen (first-ri cr)) heddle::+ro-probe+)))))
                 (let ((prose (with-output-to-string (o) (dotimes (k 400) (format o "the quick brown fox ~d jumps over the lazy dog. " k))))
                       (quadratic (with-output-to-string (o) (dotimes (k 300) (write-string "ab x cd x " o)))))
                   (check "reverse other: over octets [a-z]+ \\d+x is tested from its x, a miss and a hit"
                          '((nil 5 5 nil nil) (t 5 5 nil nil))
                          (list (after "[a-z]+ \\d+x" prose 5)
                                (after "[a-z]+ \\d+x" (concatenate 'string prose "abc 12x") 5)))
                   ;; both spaces tried in the first test, the later one first, and dropped
                   (check "reverse other: over octets a literal that comes every few characters is dropped by its probe"
                          '(nil 2 0 t t) (after "(fox|dog) \\d+ [A-Z]" prose 5))
                   (check "reverse other: over octets the first literal is started from though its prefix is free of it"
                          '(t 5 5 nil nil) (after "\\w+@\\w+" (concatenate 'string prose "bob@example") 5))
                   ;; a literal of two octets, once a line, with a letter of two, three
                   ;; or four octets before it: the prefix is read back over that
                   ;; letter and a start found, the pattern run forward from there to
                   ;; no match; and with a digit after one é, to a match
                   (check "reverse other: over octets a prefix past ASCII is read backwards a sequence at a time"
                          '((nil 5 5 nil nil) (t 5 5 nil nil))
                          (let ((greek (with-output-to-string (o)
                                         (dotimes (k 200)
                                           (format o "καλή μέρα σε όλους τους ανθρώπους του κόσμου ~aé 12 "
                                                   (nth (mod k 3) '("αβγ" "日本中" "𝒳𝒴")))))))
                            (list (after "\\p{L}+é\\d" greek 5)
                                  (after "\\p{L}+é\\d" (concatenate 'string greek "ωé7") 5))))
                   ;; an octet that is no whole sequence, where the prefix read back
                   ;; from the x next wants a letter (a continuation octet with no
                   ;; lead): the reading says nothing, and the answer is the forward
                   ;; search's, which reads the octets its own way
                   (let* ((cr (compiled "[a-z]+ \\d+x" :backend :thompson :captures nil))
                          (o (concatenate '(simple-array (unsigned-byte 8) (*))
                                          (%octets "12 ") #(#x80) (%octets " 12x"))))
                     (heddle:xpath-regex-match-p cr (simple "zz"))
                     (setf calls 0 decided 0)
                     (check "reverse other: over octets, octets that are no whole sequence are left to the forward reading"
                            ;; asked from the x and then from the space, neither decided
                            (list (let ((heddle:*reverse-inner-enabled* nil))
                                    (and (heddle:xpath-regex-match-range-p cr o 0 (length o)) t))
                                  2 0)
                            (list (and (heddle:xpath-regex-match-range-p cr o 0 (length o)) t) calls decided)))
                   (check "reverse other: over octets none with *REVERSE-INNER-ENABLED* off" 0
                          (second (let ((heddle:*reverse-inner-enabled* nil)) (after "[a-z]+ \\d+x" prose 5))))
                   ;; as over a string: read back to the range's start, at 0 and past
                   ;; it, and to a character that ends the reading
                   (check "reverse other: over octets a text that would make the reading quadratic is given up, by the count of what was read"
                          '((nil 1 0 t t) (nil 1 0 t t) (nil 1 0 t t))
                          (list (given-up quadratic "") (given-up quadratic "é!")
                                (given-up (concatenate 'string "!" quadratic) "")))
                   ;; the octet sought is the rarest character's first, wherever in the
                   ;; literal's octets that falls
                   (check "reverse other: a literal's octets, and its rarest character's place among them" '(3 2)
                          (multiple-value-bind (needle anchor)
                              (heddle::%ri-octets (heddle::make-reverse-inner :literal "éz" :anchor 1))
                            (list (length needle) anchor)))))
            (host:unencapsulate 'heddle::%reverse-other-match-p-octets 'count-calls))))
      ;; an occurrence the character before it turns away is not read back
      ;; from (%RO-FIRST-VEC): the x of fox, after an o, where a digit must be
      (let ((reads 0))
        (flet ((count-read (f &rest args) (incf reads) (apply f args)))
          (host:encapsulate 'heddle::%search-reverse 'count-calls #'count-read)
          (host:encapsulate 'heddle::%search-reverse-octets 'count-calls #'count-read))
        (unwind-protect
             (flet ((reads-of (pattern text &optional octets)
                      ;; (answer, readings back) of the sixth test of TEXT
                      (let ((cr (compiled pattern :backend :thompson :captures nil))
                            (text (simple text)) (o (%octets text)) (answer nil))
                        (flet ((ask ()
                                 (and (if octets
                                          (heddle:xpath-regex-match-range-p cr o 0 (length o))
                                          (heddle:xpath-regex-match-p cr text))
                                      t)))
                          (dotimes (k 5) (ask))
                          (setf reads 0 answer (ask))
                          (list answer reads)))))
               (let ((prose (with-output-to-string (o) (dotimes (k 400) (format o "the quick brown fox ~d jumps over the lazy dog. " k)))))
                 (check "reverse other: an occurrence with no prefix's end before it is not read back from, in a string or in octets"
                        '((nil 0) (nil 0) (t 1) (t 1))
                        (list (reads-of "[a-z]+ \\d+x" prose) (reads-of "[a-z]+ \\d+x" prose t)
                              (reads-of "[a-z]+ \\d+x" (concatenate 'string prose "abc 12x"))
                              (reads-of "[a-z]+ \\d+x" (concatenate 'string prose "abc 12x") t)))
                 ;; and a search that finds no occurrence makes no state of the
                 ;; reversed prefix: a regex used for one search would pay for it
                 (let ((cr (compiled "[a-z]+tion" :backend :thompson :captures nil)))
                   (check "reverse other: a search with no occurrence of the literal makes no state to read back from"
                          '(nil t)
                          (list (and (heddle:xpath-regex-match-p cr (simple prose)) t)
                                (let ((sd (heddle::ri-sd (first-ri cr))))
                                  (and sd (every #'null (heddle::sd-starts sd)))))))
                 ;; one whose prefix may be empty starts at any occurrence, and
                 ;; one at the value's beginning has no character before it
                 (check "reverse other: a prefix that can be empty is read at every occurrence, and so is an occurrence at the beginning"
                        '((t 1) (t 1) (nil 1) (nil 1) (nil 1))
                        (list (reads-of "[a-w]*x\\d" "the quick  x7") (reads-of "[a-w]*x\\d" "the quick  x7" t)
                              (reads-of "[a-w]+x\\d" "x. the quick fo")
                              (reads-of "[a-w]+x\\d" "x. the quick fo" t)
                              ;; and a character past ASCII before it is the reading's to judge
                              (reads-of "[a-w]+x\\d" "the quick éx" t)))))
          (host:unencapsulate 'heddle::%search-reverse 'count-calls)
          (host:unencapsulate 'heddle::%search-reverse-octets 'count-calls)))
      ;; the probe's sum
      (flet ((probed (gap read)
               (let ((ri (heddle::make-reverse-inner :literal "x")))
                 (dotimes (k heddle::+ro-probe+) (heddle::%ro-probe ri gap read))
                 (and (heddle::ri-off ri) t))))
        (check "reverse other: the probe keeps a literal whose occurrences let twice their cost be passed, and drops one that does not"
               '(nil t nil t) (list (probed 48 1) (probed 5 1) (probed 18 1) (probed 17 1)))))))

(defun test-reverse-class ()
  "A test for a match from a CLASS of the pattern (search-dfa.lisp:
   %AST-REVERSE-CLASS, %RO-CLASS-READY). The class chosen is the one whose
   commonest ASCII member is rarest, and none where a small letter or a
   space is in every one. match-p answers as it does with the class off,
   over random patterns and texts, in strings and in octets. And it is used
   where the class is rare, dropped by its probe where it is not, and given
   up for a search over text past ASCII that it cannot pass."
  (let ((rs (host:seed-random-state 20261017))
        ;; the path measured, on whatever the run's flags
        (heddle:*regex-backend* :thompson) (heddle:*dfa-warm-work* 0)
        (heddle:*search-dfa-enabled* t) (heddle:*reverse-inner-enabled* t)
        (heddle:*alphabet-compression* t) (heddle:*octet-match-enabled* t)
        (heddle:*reverse-class-enabled* t))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (simple (string) (coerce string '(simple-array character (*))))
             (class-ri (cr) (heddle::compiled-thompson-regex-reverse-class cr))
             (chosen (pattern)
               ;; how many nodes stand before the class chosen, or NIL
               (let* ((cr (compiled pattern :backend :thompson :captures nil)) (ri (class-ri cr)))
                 (and ri (heddle::%ro-class-ready ri) (length (heddle::ri-prefix ri))))))
      ;; 1. the class chosen
      (check "reverse class: the class whose commonest ASCII member is rarest, the earliest of equals; none for letters, spaces, a class that comes first, or a prefix that is not plain"
             '(4 2 1 1 3 nil nil nil nil nil)
             (mapcar #'chosen '("(fox|dog) \\d+ [A-Z]" "[a-z]+ \\d+x" "\\w+[0-9][0-9]" "a(\\d+)b" "[a-z]+ :\\p{Lu}"
                                "[a-z]+ \\w+" "\\d+ [a-z]+" "foo bar" "(^|a) \\d" "\\w+\\s\\S")))
      ;; a class that need not be there is no place to start: a match of
      ;; [a-z]+ \d*Q may hold no digit
      (check "reverse class: not a class repeated none or more, whose match may hold none of it; nor one that only comes first, nor under the i flag"
             '(nil t t nil nil t)
             (let ((maybe (compiled "[a-z]+ \\d*Q" :backend :thompson :captures nil)))
               (list (chosen "[a-z]+ \\d*Q")
                     (and (heddle:xpath-regex-match-p maybe (simple "abc Q")) t)
                     (and (heddle:xpath-regex-match-range-p maybe (%octets "abc Q") 0 5) t)
                     (class-ri (compiled "\\d+x" :backend :thompson))
                     (class-ri (compiled "(fox|dog) \\d+ [A-Z]" :backend :thompson :case-insensitive t))
                     (and (heddle:xpath-regex-match-p
                           (compiled "(fox|dog) \\d+ [A-Z]" :backend :thompson :case-insensitive t :captures nil)
                           (simple "the fox 12 jumps"))
                          t))))
      (let ((ri (class-ri (compiled "[a-z]+ \\w+" :backend :thompson))))
        (check "reverse class: a pattern with no class worth starting from is turned off the first time it is asked"
               '(nil t) (list (heddle::%ro-class-ready ri) (and (heddle::ri-off ri) t))))
      (let ((class (heddle::%ro-class-ready (class-ri (compiled "x+ [A-C]" :backend :thompson)))))
        (check "reverse class: the set passed is every ASCII code outside the class, and every code past ASCII when the class has none there"
               '(125 t nil)
               (list (count 1 (heddle::osk-bits (car class))) (heddle::osk-wide (car class))
                     (heddle::osk-wide (car (heddle::%ro-class-ready
                                             (class-ri (compiled "x+ \\d" :backend :thompson))))))))
      ;; 2. the answers
      (let ((asked 0) (wrong nil) (had 0))
        (dotimes (round 300)
          (let* ((p (format nil "~a~a~a~a"
                            (pick '("[a-z]+" "\\w+" "(a|ab)*c" "(fox|dog)" "x" ".*" ".+?" "(x|y)+" "\\d"))
                            (pick '(" " "" "=" "\\s*" "[a-z]*"))
                            (pick '("\\d+" "[A-Z]" "\\d" "[0-9A-F]+" "\\p{Lu}" "[=;]" "(\\d)" "[A-Z]{2,}" "\\p{Nd}+"))
                            (pick '("" "x" " [A-Z]" "$" "\\d" "[a-z]*"))))
                 (cr (handler-case (compiled p :backend :thompson :captures nil) (error () nil))))
            (when cr
              (dotimes (q 8)
                (let* ((text (simple (with-output-to-string (o)
                                       (dotimes (piece (random 30 rs))
                                         (write-string (pick '("a" "ab" "x" "y" " " "7" "=" ";" "fox " "dog" "c" "A" "B7"
                                                               "xx" "z" "É" "中" "٣" " 42 Q"))
                                                       o)
                                         (when (zerop (random 6 rs)) (dotimes (j (random 20 rs)) (write-char (pick "ax é") o)))))))
                       (o (%octets text))
                       (off (let ((heddle:*reverse-class-enabled* nil))
                              (and (heddle:xpath-regex-match-p cr text) t))))
                  (incf asked)
                  (unless (or wrong
                              (and (eq off (and (heddle:xpath-regex-match-p cr text) t))
                                   (eq off (and (heddle:xpath-regex-match-range-p cr o 0 (length o)) t))))
                    (setf wrong (list p text off)))))
              (when (and (class-ri cr) (consp (heddle::ri-class (class-ri cr)))) (incf had)))))
        (check (format nil "reverse class: match-p = the test with no class to start from, in strings and octets, over ~d asks" asked)
               nil wrong)
        (check "reverse class: and most of those patterns had a class to start from" t (> had 150)))
      ;; 3. where it is used
      (let ((calls 0) (decided 0))
        (flet ((count-call (f ri &rest args)
                 (multiple-value-bind (hit sure) (apply f ri args)
                   (when (heddle::ri-class-pending ri)
                     (incf calls) (when sure (incf decided)))
                   (values hit sure))))
          (host:encapsulate 'heddle::%reverse-other-match-p 'count-calls #'count-call)
          (host:encapsulate 'heddle::%reverse-other-match-p-octets 'count-calls #'count-call))
        (unwind-protect
             (flet ((after (pattern text n &optional octets)
                      ;; (answer, tests from the class, decided by it, the class off) after N tests
                      (let ((cr (compiled pattern :backend :thompson :captures nil))
                            (text (simple text)) (o (%octets text)) (answer nil))
                        (setf calls 0 decided 0)
                        (dotimes (k n)
                          (setf answer (and (if octets
                                                (heddle:xpath-regex-match-range-p cr o 0 (length o))
                                                (heddle:xpath-regex-match-p cr text))
                                            t)))
                        (list answer calls decided (and (heddle::ri-off (class-ri cr)) t)))))
               (let ((prose (with-output-to-string (o) (dotimes (k 400) (format o "the quick brown fox ~d jumps over the lazy dog. " k))))
                     (titled (with-output-to-string (o) (dotimes (k 400) (format o "The quick brown fox ~d jumps over the lazy dog. " k)))))
                 (check "reverse class: (fox|dog) \\d+ [A-Z] is tested from its capital, where there is none, where one begins every sentence, and where one matches"
                        ;; six tests: the first is the space's, whose probe then drops it
                        '((nil 5 5 nil) (nil 5 5 nil) (nil 5 5 nil) (nil 5 5 nil) (t 5 5 nil) (t 5 5 nil))
                        (list (after "(fox|dog) \\d+ [A-Z]" prose 6) (after "(fox|dog) \\d+ [A-Z]" prose 6 t)
                              (after "(fox|dog) \\d+ [A-Z]" titled 6) (after "(fox|dog) \\d+ [A-Z]" titled 6 t)
                              (after "(fox|dog) \\d+ [A-Z]" (concatenate 'string titled "dog 12 X") 6)
                              (after "(fox|dog) \\d+ [A-Z]" (concatenate 'string titled "dog 12 X") 6 t)))
                 ;; a digit every fourteen characters, a word read back from
                 ;; the first of each run and the pattern run forward again
                 (check "reverse class: the digits of [a-z]+ \\d+x are tried and dropped by the probe, which counts the run forward too"
                        '((nil 1 0 t) (nil 1 0 t))
                        (list (after "[a-z]+ \\d+x" prose 5) (after "[a-z]+ \\d+x" prose 5 t)))
                 (check "reverse class: none with *REVERSE-CLASS-ENABLED* or *REVERSE-INNER-ENABLED* off" '(0 0)
                        (list (second (let ((heddle:*reverse-class-enabled* nil)) (after "(fox|dog) \\d+ [A-Z]" prose 5)))
                              (second (let ((heddle:*reverse-inner-enabled* nil)) (after "(fox|dog) \\d+ [A-Z]" prose 5)))))
                 ;; \d has members past ASCII, so the passing stops at every
                 ;; character there: past sixty-four that are no digit the
                 ;; search is given up, each time, and the class kept
                 (let ((greek (with-output-to-string (o) (dotimes (k 200) (write-string "καλή μέρα σε όλους " o)))))
                   (check "reverse class: text past ASCII that the class cannot pass is left to the stepping, and a digit there is found"
                          ;; (\p{L}|x)+ before the space, which it can hold: no
                          ;; search from the space, which would answer first
                          ;; given up four times, and then turned off
                          '((nil 3 0 nil) (nil 4 0 t) (nil 4 0 t) (t 5 5 nil) (t 5 5 nil))
                          (list (after "[\\p{L} ]+ \\d\\d" greek 3)
                                (after "[\\p{L} ]+ \\d\\d" greek 6) (after "[\\p{L} ]+ \\d\\d" greek 6 t)
                                (after "[\\p{L} ]+ \\d\\d" "καλή ٣٣ μέρα" 5) (after "[\\p{L} ]+ \\d\\d" "καλή ٣٣ μέρα" 5 t)))
                   ;; and they are counted through a search, across the digits
                   ;; found on the way: each search is given up at sixty-four,
                   ;; and the fourth turns the class off (the probe, were they
                   ;; not counted so, would have seen its 256 digits in the
                   ;; first search and dropped the class there)
                   (check "reverse class: the characters it cannot pass are counted across the occurrences between them"
                          '((nil 4 0 t) (nil 4 0 t))
                          (let ((mixed (with-output-to-string (o) (dotimes (k 300) (write-string "é1 " o)))))
                            (list (after "[\\p{L} ]+ \\d\\d" mixed 5) (after "[\\p{L} ]+ \\d\\d" mixed 5 t)))))))
          (host:unencapsulate 'heddle::%reverse-other-match-p 'count-calls)
          (host:unencapsulate 'heddle::%reverse-other-match-p-octets 'count-calls)))
      ;; the finding itself
      (let ((class (heddle::%ro-class-ready (class-ri (compiled "x+ \\d" :backend :thompson)))))
        (check "reverse class: an occurrence is found past ASCII and not, and the strays counted on from one call to the next"
               '((5 2) (nil 3) (:strays 65) (7 2) (nil 1))
               (list (multiple-value-list (heddle::%ro-find-class class (simple "abéλ ٣ 7") 0 8 0))
                     (multiple-value-list (heddle::%ro-find-class class (simple "abéλ ٣ 7") 0 5 1))
                     (multiple-value-list (heddle::%ro-find-class class (simple "é") 0 1 64))
                     (multiple-value-list (heddle::%ro-find-class-octets class (%octets "abéλ ٣ 7") 0 11 0))
                     ;; a sequence that the range's end cuts: one U+FFFD, as
                     ;; the decoder reads it, no member and one stray
                     (multiple-value-list (heddle::%ro-find-class-octets class (%octets "ab ٣") 0 4 0))))))))

(defun test-scan-range ()
  "XPATH-REGEX-SCAN-RANGE: a match's span over UTF-8 octets, as indexes into
   the buffer. Every match of random patterns, found one after another by
   :FROM, is the string scan's, with octets before and after the range, the
   search from a literal on and off, the octet path off, and a backend with
   no octet path; the indexes count octets; `^` and a line's start are read
   as they stand in the value; and the octets are read where they lie where
   they can be, from the pattern's literal where it serves, with nothing
   consed."
  (let ((rs (host:seed-random-state 20261015))
        ;; the path measured, on whatever the run's flags
        (heddle:*regex-backend* :thompson) (heddle:*dfa-warm-work* 0)
        (heddle:*search-dfa-enabled* t) (heddle:*reverse-inner-enabled* t)
        (heddle:*alphabet-compression* t) (heddle:*octet-match-enabled* t)
        (heddle:*octet-skip-enabled* t))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (octet-spans (cr octets start end)
               ;; every match's (start . end), from one to the next as a scan goes:
               ;; after an empty match, from the next character
               (let ((from start) (spans '()))
                 (loop
                   (when (> from end) (return))
                   (multiple-value-bind (s e) (heddle:xpath-regex-scan-range cr octets start end :from from)
                     (unless s (return))
                     (push (cons s e) spans)
                     (setf from (cond ((/= s e) e)
                                      ((< e end) (+ e (nth-value 1 (heddle::%utf8-char-at octets e end))))
                                      (t (1+ e))))))
                 (nreverse spans)))
             (map-spans (cr octets start end)
               ;; the same from the one call, and its count the number of them
               (let* ((spans '())
                      (count (heddle:xpath-regex-map-range (lambda (s e) (push (cons s e) spans))
                                                           cr octets start end)))
                 (if (= count (length spans)) (nreverse spans) (list :count count))))
             (string-spans (cr text lead)
               ;; the string scan's matches, as octet indexes past LEAD octets
               (flet ((at (i) (+ lead (length (%octets (subseq text 0 i))))))
                 (mapcar (lambda (m) (cons (at (heddle:match-result-start m)) (at (heddle:match-result-end m))))
                         (heddle:xpath-regex-scan-all cr text)))))
      ;; 1. the string scan's matches
      (let ((asked 0) (wrong nil))
        (dotimes (round 250)
          (let* ((p (format nil "~a~a~a~a"
                            (pick '("[a-z]+" "\\w+" "[ax]+" "\\d+" ".*" ".+?" "\\p{L}+" "[^ ]+" "(a|ab)" "x*" "^" "(b|é)?"
                                    "(^|a)" "(^|\\d)"))
                            (pick '("x" "ab" " z" "=" "é" "中=" "" "\\d"))
                            (pick '("" "\\d+" "[a-z]*" "\\s*" "(c|bcd)"))
                            (pick '("" "\\d" "$" "é" "x"))))
                 (flags (if (zerop (random 3 rs)) '(:multiline t) '()))
                 (cr (handler-case (apply #'compiled p :backend :thompson flags) (error () nil)))
                 (native (and cr (zerop (random 5 rs))
                              (handler-case (apply #'compiled p :backend :native flags) (error () nil)))))
            (when cr
              (dotimes (q 6)
                (let* ((text (with-output-to-string (o)
                               (dotimes (piece (random 8 rs))
                                 (let ((c (pick "abcx1 é中")))
                                   (dotimes (j (random 12 rs)) (write-char c o)))
                                 (write-string (pick (list "" "x" "ab" " z" "=" "é" "中=" (string #\Newline) "7" "😀")) o))))
                       (lead (%octets "é9"))
                       (wide (concatenate '(simple-array (unsigned-byte 8) (*)) lead (%octets text) (%octets "中a")))
                       (start (length lead)) (end (- (length wide) 4))
                       (want (let ((heddle:*reverse-inner-enabled* nil)) (string-spans cr text start))))
                  (incf asked)
                  (unless (or wrong
                              (and (equal want (octet-spans cr wide start end))
                                   (equal want (octet-spans cr wide start end))
                                   (equal want (let ((heddle:*reverse-inner-enabled* nil)) (octet-spans cr wide start end)))
                                   (equal want (let ((heddle:*octet-match-enabled* nil)) (octet-spans cr wide start end)))
                                   (equal want (let ((heddle:*class-run-enabled* (not heddle:*class-run-enabled*)))
                                                 (octet-spans cr wide start end)))
                                   (equal want (map-spans cr wide start end))
                                   (or (null native)
                                       (and (equal want (octet-spans native wide start end))
                                            (equal want (map-spans native wide start end))))))
                    (setf wrong (list p flags text want (octet-spans cr wide start end)))))))))
        (check (format nil "scan range: every match by :FROM = the string scan's, over ~d texts" asked) nil wrong))
      ;; 2. indexes count octets, and the value is read as it stands
      (flet ((spans (pattern text &rest flags)
               ;; of a regex that has been used, so that its search DFAs read the
               ;; octets: one that has not is decoded, which is not what these ask
               ;; about (two mutants of the reading passed them until it was)
               (let ((cr (apply #'compiled pattern :backend :thompson flags)) (o (%octets text)))
                 (heddle:xpath-regex-match-p cr "zz")
                 (octet-spans cr o 0 (length o)))))
        (check "scan range: a match's start and end are indexes into the octets" '((2 . 4) (9 . 11))
               (spans "\\d+" "é12 αβ34"))
        (check "scan range: an empty match at each place, the end among them" '((0 . 0) (2 . 2) (3 . 3))
               (spans "x*" "éa"))
        ;; the start of a match that ends before the value does is read back
        ;; with `$` not holding there: ba$ does not reach back from the first a
        (check "scan range: a match's start is read back from its end as the end stands in the value" '((1 . 2) (2 . 3))
               (spans "ba$|a" "baa"))
        ;; a search from past the range is the caller's mistake, as for a string
        (check "scan range: FROM past END is an error" :error
               (let* ((cr (compiled "\\d+" :backend :thompson)) (o (%octets "a 1 b 22")))
                 (heddle:xpath-regex-match-p cr "zz")
                 (handler-case (heddle:xpath-regex-scan-range cr o 0 3 :from 5) (error () :error))))
        (let* ((cr (compiled "^a" :backend :thompson)) (o (%octets "aXa")))
          (check "scan range: ^ is the value's start, not where the search begins" '((0 1) nil)
                 (list (multiple-value-list (heddle:xpath-regex-scan-range cr o 0 3))
                       (heddle:xpath-regex-scan-range cr o 0 3 :from 1))))
        (let* ((cr (compiled "^b" :backend :thompson :multiline t)) (o (%octets (format nil "ab~%b"))))
          ;; and a range is a value of its own: its first octet begins a line
          (check "scan range: a line's start is read from what stands before the search's, and a range's start is one"
                 '((3 4) (3 4) (1 2))
                 (list (multiple-value-list (heddle:xpath-regex-scan-range cr o 0 4))
                       (multiple-value-list (heddle:xpath-regex-scan-range cr o 0 4 :from 1))
                       (multiple-value-list (heddle:xpath-regex-scan-range cr o 1 2))))))
      ;; 3. where the octets are read as they lie
      (let ((dfa 0) (answered 0) (literal 0))
        (host:encapsulate 'heddle::search-dfa-span-octets 'count-calls
                          (lambda (f &rest args)
                            (multiple-value-bind (s e handled) (apply f args)
                              (incf dfa) (when handled (incf answered))
                              (values s e handled))))
        (host:encapsulate 'heddle::%reverse-inner-span-octets 'count-calls
                          (lambda (f &rest args) (incf literal) (apply f args)))
        (unwind-protect
             (flet ((counts (pattern text &rest flags)
                      ;; (matches, searches the DFAs were asked, answered, from the literal)
                      (let ((cr (apply #'compiled pattern :backend :thompson flags)) (o (%octets text)))
                        (heddle:xpath-regex-match-p cr "zz")
                        (setf dfa 0 answered 0 literal 0)
                        (list (length (octet-spans cr o 0 (length o))) dfa answered literal))))
               (let ((mail (with-output-to-string (o)
                             (dotimes (k 40) (format o "contact ~a about item ~d. " (if (zerop (mod k 10)) "bob@example" "someone") k)))))
                 ;; four matches and the search that finds no fifth
                 (check "scan range: (\\w+)@(\\w+) is searched from its @, each search answered by the DFAs"
                        '(4 5 5 5) (counts "(\\w+)@(\\w+)" mail))
                 (check "scan range: a pattern with no literal is searched forward and its start read backwards"
                        '(40 41 41 0) (let ((heddle:*class-run-enabled* nil)) (counts "\\d+" mail)))
                 (check "scan range: a pattern that is one class repeated is read by its own loop, the DFAs not asked"
                        '(40 0 0 0) (let ((heddle:*class-run-enabled* t)) (counts "\\d+" mail)))
                 (check "scan range: not from a literal with *REVERSE-INNER-ENABLED* off" '(4 5 5 0)
                        (let ((heddle:*reverse-inner-enabled* nil)) (counts "(\\w+)@(\\w+)" mail)))
                 (check "scan range: decoded with *OCTET-MATCH-ENABLED* off, the DFAs not asked" '(40 0 0 0)
                        (let ((heddle:*octet-match-enabled* nil)) (counts "\\d+" mail)))
                 (check "scan range: decoded for a regex that is not warm" '(2 0 0 0)
                        (let ((heddle:*dfa-warm-work* 1000000) (heddle:*class-run-enabled* nil))
                          (counts "\\d+" "a 1 b 22")))
                 (check "scan range: an anchored pattern has no search DFAs, and is decoded" '(1 2 0 0)
                        (counts "^\\d+" "12 a"))
                 ;; every search answered by the DFAs, none handed back to the
                 ;; decoder: a pattern with context, whose verdicts ride on the
                 ;; step; text past ASCII, stepped back over a sequence at a
                 ;; time; and a start read back past, to the value's own start,
                 ;; with nothing more found there
                 (flet ((all-answered (pattern text &rest flags)
                          (destructuring-bind (matches asked answered literal) (apply #'counts pattern text flags)
                            (declare (ignore literal))
                            (list matches (= asked answered)))))
                   (check "scan range: the DFAs answer every search of a multiline pattern, of text past ASCII, and of a start read back past"
                          '((40 t) (80 t) (3 t))
                          (list (all-answered "^\\s*(\\w+):"
                                              (with-output-to-string (o)
                                                (dotimes (k 40) (format o "  entry~d: value ~d~%" k (* 7 k))))
                                              :multiline t)
                                (all-answered "\\p{L}+" (with-output-to-string (o)
                                                           (dotimes (k 20) (write-string "καλή μέρα σε όλους " o))))
                                (all-answered "(xy)?b" "yb zb xyb"))))))
          (host:unencapsulate 'heddle::search-dfa-span-octets 'count-calls)
          (host:unencapsulate 'heddle::%reverse-inner-span-octets 'count-calls)))
      ;; a sequence the range's END cuts short: read in place as the decoder
      ;; reads it (U+FFFD, no letter), not handed back
      (let* ((cr (compiled "a\\p{L}" :backend :thompson)) (o (%octets "xxaé")))
        (heddle:xpath-regex-match-p cr "zz")
        (check "scan range: octets cut short by END are read by the DFAs as the decoder reads them" '(nil nil t)
               (multiple-value-list (heddle::search-dfa-span-octets cr o 0 (1- (length o)) 0))))
      ;; a pattern that is one class repeated, by its own loop over the octets
      ;; (%CLASS-RUN-SPAN-OCTETS)
      (let ((heddle:*class-run-enabled* t))
        (flet ((run-span (pattern octets end &optional (from 0))
                 (let* ((cr (compiled pattern :backend :thompson))
                        (run (heddle::compiled-thompson-regex-class-run cr)))
                   (multiple-value-list
                    (heddle::%class-run-span-octets cr run (heddle::%class-run-ascii run) octets from end)))))
          (let ((far (%octets (format nil "1~40@aé~40@a23 4" "" ""))))
            (check "scan range: a class's run is found past the octets outside it, ASCII and not, and the search ends where they do"
                   '((0 1 t) (83 85 t) (86 87 t) (83 84 t) (nil nil t))
                   (list (run-span "\\d+" far (length far)) (run-span "\\d+" far (length far) 1)
                         (run-span "\\d+" far (length far) 85) (run-span "\\d+" far 84 1)
                         (run-span "\\d+" far 83 1))))
          ;; the octets passed sixteen at a time are the ASCII ones outside the
          ;; class: a letter past ASCII stops the passing, and is asked
          (check "scan range: a run past ASCII is found beyond a long gap of ASCII"
                 '(30 36 t) (run-span "\\p{L}+" (%octets (format nil "~30@a中中 1" "")) 38))
          (let* ((cr (compiled "\\d+" :backend :thompson))
                 (run (heddle::compiled-thompson-regex-class-run cr))
                 (o (%octets (format nil "~40@a7" ""))))
            (heddle:xpath-regex-scan-range cr o 0 (length o))
            (check "scan range: the set passed between runs is the ASCII octets outside the class, and none past ASCII"
                   '(40 0 0)
                   (let ((outside (heddle::cr-outside run)))
                     (list (heddle::%skip-octets outside o 0 (length o))
                           (heddle::%skip-octets outside (%octets (format nil "~40,,,'7@a" "")) 0 40)
                           (heddle::%skip-octets outside (%octets (format nil "~40,,,'é@a" "")) 0 40)))))
          (check "scan range: a run's least length is counted in characters, not octets"
                 '((5 9 t) (nil nil t))
                 (list (run-span "\\p{L}{2,}" (%octets "é 1 éé") 9) (run-span "\\p{L}{3,}" (%octets "é 1 éé") 9)))
          (check "scan range: a sequence that END cuts, after a run or between two, is read as U+FFFD, no member"
                 '((0 2 t) (nil nil t) (0 2 t))
                 (list (run-span "\\d+" (%octets "12é") 3) (run-span "\\d+" (%octets "ab中1") 4)
                       (run-span "\\d+" (%octets "12 é") 4)))
          (let* ((cr (compiled "\\d+" :backend :thompson)) (o (%octets "ab 12é")))
            (check "scan range: and what is handed back is answered by the decoder" '(3 5)
                   (multiple-value-list (heddle:xpath-regex-scan-range cr o 0 (1- (length o))))))))
      ;; and that loop is asked only where octets are read as they lie
      (let ((asked 0) (heddle:*class-run-enabled* t))
        (host:encapsulate 'heddle::%class-run-span-octets 'count-calls
                          (lambda (f &rest args) (incf asked) (apply f args)))
        (unwind-protect
             (flet ((asks (octets)
                      (let ((cr (compiled "\\d+" :backend :thompson)))
                        (setf asked 0)
                        (list (length (octet-spans cr octets 0 (length octets))) asked))))
               (check "scan range: the class's loop is asked once a search, and not with *OCTET-MATCH-ENABLED* off or of octets that are not a simple vector"
                      '((2 3) (2 0) (2 0))
                      (list (asks (%octets "a 1 b 22"))
                            (let ((heddle:*octet-match-enabled* nil)) (asks (%octets "a 1 b 22")))
                            (asks (make-array 8 :element-type '(unsigned-byte 8) :adjustable t
                                                :initial-contents (coerce (%octets "a 1 b 22") 'list))))))
          (host:unencapsulate 'heddle::%class-run-span-octets 'count-calls)))
      ;; every match from one call (XPATH-REGEX-MAP-RANGE)
      (let ((o (%octets "éa")) (seen '()))
        (flet ((note (s e) (push (list s e) seen)))
          (check "scan range: one call gives every match in order and returns their number, an empty one at each place"
                 '(3 ((0 0) (2 2) (3 3)))
                 (list (heddle:xpath-regex-map-range #'note (compiled "x*" :backend :thompson) o 0 3)
                       (reverse seen)))
          (check "scan range: one call over a range of the octets, nothing found, and a backend with no octet path"
                 '(1 0 2)
                 (let ((digits (%octets "1 22 é3")))
                   (list (heddle:xpath-regex-map-range #'note (compiled "\\d+" :backend :thompson) digits 1 4)
                         (heddle:xpath-regex-map-range #'note (compiled "z" :backend :thompson) digits 0 8)
                         (heddle:xpath-regex-map-range #'note (compiled "\\d+" :backend :native) digits 0 4))))
          ;; decoded, each search from the last match's end; and the empty match
          ;; at the range's end, after one that ended there
          (let ((digits (%octets "1 22 é3")))
            (check "scan range: one call with the octet path off finds each match once"
                   '((0 . 1) (2 . 4) (7 . 8))
                   (let ((heddle:*octet-match-enabled* nil))
                     (map-spans (compiled "\\d+" :backend :thompson) digits 0 8))))
          (check "scan range: one call finds the empty match at the end, on either backend"
                 '(((0 . 0) (1 . 2) (2 . 2)) ((0 . 0) (1 . 2) (2 . 2)))
                 (list (map-spans (compiled "x*" :backend :thompson) (%octets "ax") 0 2)
                       (map-spans (compiled "x*" :backend :native) (%octets "ax") 0 2)))
          (check "scan range: a scan goes on from an empty match past the character there, by its lead octet, and past the end at the end"
                 '(1 3 6 10 11)
                 (let ((o (%octets "aé中😀")))
                   (list (heddle::%after-empty-match o 0 10) (heddle::%after-empty-match o 1 10)
                         (heddle::%after-empty-match o 3 10) (heddle::%after-empty-match o 6 10)
                         (heddle::%after-empty-match o 10 10))))))
      ;; a search that begins with nothing under way passes its state's octets
      ;; at once (%SPAN-START-SKIP): to the next digit here; not from the
      ;; value's beginning, at the range's end, with the skip off, or once
      ;; its probe has turned it away
      (let* ((cr (compiled "\\d+" :backend :thompson))
             (o (%octets "ab 12 cdefghijklmnopqrstuvwxyz 34")))
        (heddle:xpath-regex-match-p cr "zz")
        (let ((fwd (heddle::%search-dfas cr)) (n (length o)))
          (check "scan range: a search that starts idle begins where its state's octets end"
                 '(31 (5 1) 33 5 5)
                 (list (heddle::%span-start-skip fwd o 5 n :any)
                       ;; and the value's beginning is no try for the probe to count
                       (list (heddle::%span-start-skip fwd o 5 n :start) (heddle::sd-start-tries fwd))
                       (heddle::%span-start-skip fwd o n n :any)
                       (let ((heddle:*octet-skip-enabled* nil)) (heddle::%span-start-skip fwd o 5 n :any))
                       (progn (setf (heddle::sd-start-off fwd) t)
                              (heddle::%span-start-skip fwd o 5 n :any))))))
      ;; its probe: digits forty octets apart keep it, digits three apart lose
      ;; it after sixty-four tries, and the matches are the same either way
      (flet ((probed (text)
               (let ((cr (compiled "\\d+" :backend :thompson)) (o (%octets text))
                     ;; by the DFAs, not the class's own loop
                     (heddle:*class-run-enabled* nil))
                 (heddle:xpath-regex-match-p cr "zz")
                 (let ((found (octet-spans cr o 0 (length o))) (fwd (heddle::%search-dfas cr)))
                   (list (length found) (heddle::sd-start-tries fwd) (and (heddle::sd-start-off fwd) t)
                         (equal found (let ((heddle:*octet-match-enabled* nil)) (octet-spans cr o 0 (length o)))))))))
        (check "scan range: the start's skip is kept where it passes sixteen octets and more, and dropped where it does not"
               '((100 64 nil t) (100 64 t t) (100 64 t t) (150 64 nil t))
               (list (probed (with-output-to-string (o)
                               (dotimes (k 100) (format o "the quick brown fox jumps over the lazy ~d " (mod k 10)))))
                     (probed (with-output-to-string (o) (dotimes (k 100) (format o "a~d " (mod k 10)))))
                     ;; twelve octets apart: more than a look's skip must pass, not enough here
                     (probed (with-output-to-string (o) (dotimes (k 100) (format o "abcdefghijk~d " (mod k 10)))))
                     ;; two in three far apart: more than half pay, and it is kept
                     (probed (with-output-to-string (o)
                               (dotimes (k 50) (format o "a~d the quick brown fox jumps ~d over the lazy dog and so ~d "
                                                       (mod k 10) (mod k 10) (mod k 10))))))))
      ;; an octet that is no whole sequence, behind a literal the search starts
      ;; from: the reading back says nothing, and the answer is the decoder's,
      ;; which takes the stray octet and the q after it for one character, a
      ;; digit as it happens, and finds the match the forward reading would
      (let* ((cr (compiled "(\\w+)@(\\w+)" :backend :thompson))
             (o (concatenate '(simple-array (unsigned-byte 8) (*)) (%octets "ab") #(#x80) (%octets "q@d"))))
        (heddle:xpath-regex-match-p cr "zz")
        (check "scan range: octets that are no whole sequence are left to the decoder, from a literal too" '(t t)
               (let ((read (multiple-value-list (heddle:xpath-regex-scan-range cr o 0 (length o)))))
                 (list (and (first read) t)
                       (equal read (let ((heddle:*octet-match-enabled* nil))
                                     (multiple-value-list (heddle:xpath-regex-scan-range cr o 0 (length o)))))))))
      (let* ((cr (compiled "\\d+" :backend :thompson)) (o (%octets "the quick brown fox 12 jumps over")))
        (heddle:xpath-regex-match-p cr "zz")
        (check "scan range: a warm search over octets conses nothing" t
               (< (%bytes-per-call (lambda () (heddle:xpath-regex-scan-range cr o 0 (length o)))) 1))))))

;;; starting from an inner literal (search-dfa.lisp, %REVERSE-INNER-SPAN):
;;; only where the prefix cannot hold the literal's first character, the
;;; same answers as the search DFAs, and off where the literal is everywhere

(defun test-reverse-inner ()
  (let ((heddle:*regex-backend* :thompson) (heddle:*search-dfa-enabled* t) (heddle:*dfa-warm-work* 0)
        (heddle:*alphabet-compression* t) (heddle:*class-run-enabled* nil)
        (heddle:*reverse-inner-enabled* t))
    (flet ((ready (p)
             (heddle:clear-regex-cache)
             (let ((ri (heddle::compiled-thompson-regex-reverse-inner (heddle:compile-xpath-regex p))))
               (and ri (heddle::%ri-ready-p ri) t))))
      (check "reverse inner: only a prefix that cannot hold the literal's first character"
             '(t t t nil nil nil nil)
             ;; (?:x|@)@z: the literal is @z and the prefix can be @; a@b has
             ;; no prefix before its literal (the prefix prefilter's case)
             (mapcar #'ready '("(\\w+)@(\\w+)" "(\\w+) (\\d+)" "\\d+@\\w" "[a-z@]+@x" ".*@x" "a@b" "(?:x|@)@z"))))
    ;; An occurrence the character before it turns away is not read back
    ;; from, and the probe weighs what an occurrence let the search pass
    ;; against what it cost: the x of \d+x over prose comes every 48
    ;; characters and is turned away by the o before it, so the literal is
    ;; kept; the space of \w+ \d+x comes every few, and each is a word read back
    ;; and a run forward, so it is dropped
    (let ((reads 0)
          (prose (coerce (with-output-to-string (o)
                           (dotimes (k 400) (format o "the quick brown fox ~d jumps over the lazy dog. " k)))
                         '(simple-array character (*)))))
      (host:encapsulate 'heddle::%search-reverse 'count-calls
                        (lambda (f &rest args) (incf reads) (apply f args)))
      (unwind-protect
           (flet ((after (pattern)
                    ;; (answer, readings back in the last of six tests, the literal off)
                    (let ((cr (compiled pattern :backend :thompson :captures nil)) (answer nil))
                      (dotimes (k 5) (heddle:xpath-regex-match-p cr prose))
                      (setf reads 0 answer (and (heddle:xpath-regex-match-p cr prose) t))
                      (list answer reads
                            (and (heddle::ri-off (heddle::compiled-thompson-regex-reverse-inner cr)) t)))))
             (check "reverse inner: a literal turned away by the character before it is kept and not read back from; one read back at every word is dropped"
                    '((nil 0 nil) (nil 0 t))
                    (list (after "\\d+x") (after "\\w+ \\d+x"))))
        (host:unencapsulate 'heddle::%search-reverse 'count-calls)))
    ;; the differential: on vs off from every start, over prefixes that can
    ;; and cannot hold the literal, and inputs thick with its characters
    (let ((rs (host:seed-random-state 83)) (checks 0) (used 0) (first-diff nil))
      (labels ((pick (seq) (elt seq (random (length seq) rs)))
               (spans (cr s)
                 (list (heddle:xpath-regex-match-p cr s)
                       (loop for st from 0 to (length s)
                             collect (let ((m (heddle:xpath-regex-scan cr s :start st)))
                                       (and m (list (heddle:match-result-start m) (heddle:match-result-end m)
                                                    (heddle:match-result-groups m))))))))
        (dotimes (k 300)
          ;; literals as XPath writes them (no backslash before @ = a, which
          ;; would be an invalid escape), and rests that often fail right
          ;; after the literal, so a prefix found backwards is often not a match
          (let* ((literal (pick '("@" "@x" "=" "ab" "a" "\\.")))
                 (p (format nil "~a~a~a"
                            (pick '("(\\w+)" "\\d+" "[a-c]*" "(x|y)+" "[^@=]+" "(\\w*)" "b+" "[a@]+" "(.)" "x?"))
                            literal
                            (pick '("(\\w+)" "" "\\d" "(b|@)*" "x" "(.)?" "(\\w+)\\." "1"))))
                 (p (if (zerop (random 4 rs)) (format nil "(~a)" p) p)))
            (when (ignore-errors (let ((heddle:*regex-backend* :thompson)) (heddle:compile-xpath-regex p)))
              (dotimes (q 4)
                (let* ((s (coerce (loop repeat (random 24 rs) collect (pick "ab@x=1 b@ax ., .")) 'string))
                       (on (let ((heddle:*reverse-inner-enabled* t))
                             (heddle:clear-regex-cache)
                             (let ((cr (heddle:compile-xpath-regex p)))
                               (prog1 (spans cr s)
                                 (let ((ri (heddle::compiled-thompson-regex-reverse-inner cr)))
                                   (when (and ri (eq (heddle::ri-checked ri) :yes)) (incf used)))))))
                       (off (let ((heddle:*reverse-inner-enabled* nil))
                              (heddle:clear-regex-cache)
                              (spans (heddle:compile-xpath-regex p) s))))
                  (incf checks)
                  (unless (or first-diff (equalp on off))
                    (setf first-diff (list p s on off))))))))
        (check (format nil "reverse inner on = off over ~d comparisons (~d through it)" checks used)
               nil first-diff)
        (check "reverse inner: the differential went through it" t (> used (floor checks 4)))))
    ;; the probe: off where the literal is everywhere, on where it is rare
    (let ((dense (with-output-to-string (o) (dotimes (i 400) (format o "a b c d e ~d " i))))
          ;; an @ every ~130 characters, past +RI-MIN-GAP+
          (rare (with-output-to-string (o) (dotimes (i 400) (format o "the quick brown fox ~d jumps over the lazy dog, runs out of the yard, across the field and into the dark woods by the river, a@b. " i)))))
      (check "reverse inner probe: off for a literal everywhere, on for a rare one" '(t nil)
             (loop for (p s) in (list (list "(\\w+) (\\d+)" dense) (list "(\\w+)@(\\w+)" rare))
                   collect (progn (heddle:clear-regex-cache)
                                  (let ((cr (heddle:compile-xpath-regex p)))
                                    (heddle:xpath-regex-scan-all cr s)
                                    (and (heddle::ri-off (heddle::compiled-thompson-regex-reverse-inner cr)) t))))))))

;;; the groups from where the literal is (search-dfa.lisp, %LITERAL-GROUPS):
;;; only when every group is the whole pattern, prefix or rest, and the same
;;; groups as the capture pass

(defun test-literal-groups ()
  (let ((heddle:*regex-backend* :thompson) (heddle:*search-dfa-enabled* t) (heddle:*dfa-warm-work* 0)
        (heddle:*alphabet-compression* t) (heddle:*class-run-enabled* nil))
    (flet ((plan (p)
             (heddle:clear-regex-cache)
             (let ((ri (heddle::compiled-thompson-regex-reverse-inner (heddle:compile-xpath-regex p))))
               ;; from the first of the literal's first character, or the last
               (and ri (heddle::ri-plan ri)
                    (cond ((heddle::%ri-prefix-free-p ri) :first)
                          ((heddle::%ri-suffix-free-p ri) :last))))))
      (check "literal groups: only groups that are the whole pattern, prefix or rest"
             '(:first :first :first :first nil nil nil :last)
             (mapcar #'plan '("(\\w+) (\\d+)" "((\\w+)@(\\w+))" "(\\w+)@x\\d" "\\w+@(\\d*)"
                              "(\\w)(\\w*)@x" "((\\w)\\w*)@x" "(\\w+)@(x)?" "([a@]+)@(\\w+)")))
      ;; XPath's \w holds = (a symbol); a suffix that can hold the
      ;; character, or a literal that holds it again, gives no split
      (check "literal groups: from the last, where only the suffix cannot hold it"
             '(:last nil nil nil)
             (mapcar #'plan '("(\\w+)=(\\d+)" "(\\w+)=(\\w+)" "(\\w+)==(\\d+)" "([a@]+)@x@(\\d)"))))
    (let ((rs (host:seed-random-state 89)) (checks 0) (first-diff nil))
      (labels ((pick (seq) (elt seq (random (length seq) rs)))
               (spans (cr s)
                 (loop for st from 0 to (length s)
                       collect (let ((m (heddle:xpath-regex-scan cr s :start st)))
                                 (and m (list (heddle:match-result-start m) (heddle:match-result-end m)
                                              (heddle:match-result-groups m)))))))
        (dotimes (k 400)
          (let ((p (format nil (pick '("(~a)~a(~a)" "((~a)~a(~a))" "(~a)~a~a" "~a~a(~a)" "(~a)(x?)~a~a"))
                           (pick '("\\w+" "[a-c]*" "\\d+" "[^@ ]+" "[a@]+" "b|x"))
                           (pick '("@" "@x" " " "ab" "=" "@x@" "=="))
                           (pick '("\\w+" "\\d" "" "[a@]*" "x|y" "\\d+")))))
            (when (ignore-errors (heddle:compile-xpath-regex p))
              (dotimes (q 4)
                (let* ((s (coerce (loop repeat (random 24 rs) collect (pick "ab@x 1 a@b@x .=1=a==")) 'string))
                       (r (flet ((with (on) (let ((heddle:*literal-groups-enabled* on))
                                              (heddle:clear-regex-cache)
                                              (spans (heddle:compile-xpath-regex p) s))))
                            (list (with t) (with nil)))))
                  (incf checks)
                  (unless (or first-diff (equalp (first r) (second r)))
                    (setf first-diff (list p s r))))))))
        (check (format nil "literal groups on = off over ~d comparisons" checks) nil first-diff)))))

(defun test-brief-printers ()
  "A warm regex and every part of its DFA graphs prints as a short #<…>
   (print.lisp): printed by default they follow the graphs' cycles until the
   stack runs out. Printed here under *PRINT-LEVEL* and *PRINT-LENGTH*, so a
   printer gone missing shows as a long print, not a dead image."
  (let ((heddle:*regex-backend* :thompson) (heddle:*search-dfa-enabled* t) (heddle:*dfa-warm-work* 0)
        (heddle:*alphabet-compression* t) (heddle:*class-run-enabled* t) (heddle:*reverse-inner-enabled* t)
        (heddle:*onepass-enabled* t) (heddle:*dfa-enabled* t) (heddle:*literal-prefilter-enabled* t)
        (heddle:*inner-literal-prefilter-enabled* t)
        (text "the quick brown fox 12 jumps a@b over. ")
        (parts '()))
    (flet ((keep (x) (when x (push x parts)))
           (warm (cr) (heddle:xpath-regex-scan-all cr text) (heddle:xpath-regex-match-p cr "2026-10-09") cr))
      (dolist (p '("(\\w+) (\\d+)" "(\\w+)@(\\w+)" "[a-z]+" "^(\\d{4})-(\\d{2})-(\\d{2})$" "^\\d{4}-\\d{2}-\\d{2}$"))
        (let ((cr (warm (compiled p :backend :thompson))))
          (keep cr)
          (keep (heddle::compiled-thompson-regex-program cr))
          (keep (heddle::compiled-thompson-regex-sim cr))
          (keep (heddle::compiled-thompson-regex-dfa-start cr))
          (keep (heddle::compiled-thompson-regex-reverse-inner cr))
          (keep (heddle::compiled-thompson-regex-class-run cr))
          (let ((op (heddle::compiled-thompson-regex-onepass cr)))
            (when (vectorp op) (keep (find-if-not #'null op))))
          (let ((pair (heddle::compiled-thompson-regex-search cr)))
            (when (consp pair)
              (dolist (sd (list (car pair) (cdr pair)))
                (keep sd)
                (keep (heddle::sd-alphabet sd))
                (maphash (lambda (k v) (declare (ignore k)) (keep v)) (heddle::sd-table sd)))))))
      (let ((cr (warm (compiled "(a|b)*\\1" :backend :native))))
        (keep cr)
        (keep (heddle::compiled-nfa-regex-start-state cr))))
    (let ((*print-level* 6) (*print-length* 20) (*print-circle* nil) (*print-pretty* t))
      (check "brief printers: every graph part met"
             (mapcar #'string '(alphabet class-run compiled-nfa-regex compiled-thompson-regex dfa-state nfa-state
                                onepass-state reverse-inner sd-state search-dfa thompson-program tsim))
             (sort (remove-duplicates (mapcar (lambda (x) (symbol-name (type-of x))) parts) :test #'string=)
                   #'string<))
      (check "brief printers: each part prints as a short #<…>" nil
             (loop for x in parts
                   for printed = (prin1-to-string x)
                   unless (and (< (length printed) 120) (string= "#<" printed :end2 2))
                     collect (list (type-of x) (length printed))))
      (check "brief printers: an error holding a warm regex prints in a line" t
             (< (length (princ-to-string (make-condition 'type-error :datum (find-if (lambda (x) (typep x 'heddle::compiled-thompson-regex)) parts)
                                                                     :expected-type 'string)))
                200)))))

(defun test-regex40-syntax ()
  "F&O 4.0's additions to the pattern syntax that are the parser's alone
   (parser.lisp, the 4.0 rows of +REGEX-DIALECT-FEATURES+; editor's draft of
   2026-09-15, §6.1): named groups and their numbers and names, `\\k<name>`,
   the escape `\\#`, comments under the c flag, and the quantifier an
   assertion may no longer take. Each is what the draft says, on every
   backend; each is refused below 4.0, as QT3 and the XSLT 2.0 and 3.0 twin
   sets require; and a pattern compiled under one dialect does not answer
   under another."
  (labels ((spans (backend pattern text &rest flags)
             ;; each match as (start end group…), a group as its text or NIL
             (mapcar (lambda (m)
                       (list* (heddle:match-result-start m) (heddle:match-result-end m)
                              (map 'list (lambda (g) (and g (subseq text (car g) (cdr g))))
                                   (subseq (heddle:match-result-groups m) 1))))
                     (heddle:xpath-regex-scan-all (apply #'compiled pattern :backend backend flags) text)))
           (on-all (pattern text &rest flags)
             ;; the answer every backend gives, or the list of them where they
             ;; differ; :thompson is not asked a back-reference, which it refuses
             (let ((answers (mapcar (lambda (backend) (apply #'spans backend pattern text flags))
                                    (if (or (search "\\k<" pattern) (search "\\1" pattern))
                                        '(:native :auto)
                                        '(:thompson :native :auto)))))
               (if (every (lambda (a) (equal a (first answers))) answers)
                   (first answers)
                   (cons :differ answers))))
           (refused (pattern &rest flags)
             (handler-case (progn (apply #'compiled pattern flags) nil) (error () t)))
           (under (dialect thunk)
             (let ((heddle:*regex-dialect* dialect)) (funcall thunk))))
    ;; 1. named groups
    (check "regex 4.0: a named group captures as the group of its number, among groups with none"
           '((0 11 "Chapter" "12" "b"))
           (on-all "(?<kind>Chapter|Appendix)\\s+(\\d+)(?<part>[a-z])?" "Chapter 12b"))
    (check "regex 4.0: each group's name by its number, NIL for one with none; and a pattern with no names"
           '(#(nil "kind" nil "part") #(nil nil nil) #(nil))
           (list (heddle:regex-group-names "(?<kind>a|b)(c)(?<part>[a-z])?")
                 (heddle:regex-group-names "(a)(?:b)(c)")
                 (heddle:regex-group-names "(?<kind>a)" :quote t)))
    (check "regex 4.0: a nested named group keeps its place in the numbering and in the nesting"
           '(#(nil "outer" "inner" nil) #(0 0 1 0))
           (list (heddle:regex-group-names "(?<outer>a(?<inner>b))(c)")
                 (heddle:regex-group-parents "(?<outer>a(?<inner>b))(c)")))
    (check "regex 4.0: a name used twice, a name that is no groupName, and an unclosed name are refused"
           '(t t t t t t nil)
           (list (refused "(?<n>a)(?<n>b)") (refused "(?<first_name>a)") (refused "(?<1a>a)")
                 (refused "(?<>a)") (refused "(?<n a)") (refused "(?<é>a)")
                 (refused "(?<A1b2>a)")))
    (check "regex 4.0: replace reads a named group by its number"
           '("12 Chapter" "12 Chapter" "12 Chapter")
           (mapcar (lambda (backend)
                     (heddle:xpath-regex-replace-all
                      (compiled "(?<kind>[A-Za-z]+) (?<nr>\\d+)" :backend backend) "Chapter 12" "$2 $1"))
                   '(:thompson :native :auto)))
    ;; 2. \k<name>
    (check "regex 4.0: \\k<name> is the back-reference of the group's number"
           '(((0 4 "ab") (5 7 "c")) ((0 4 "ab") (5 7 "c")))
           (list (on-all "(?<w>[a-z]+)\\k<w>" "abab cc d") (on-all "([a-z]+)\\1" "abab cc d")))
    (check "regex 4.0: \\k of no group, of a group not yet closed, and of a malformed name are refused"
           '(t t t t t nil)
           (list (refused "(?<w>a)\\k<v>") (refused "\\k<w>(?<w>a)") (refused "(?<w>a\\k<w>)")
                 (refused "(?<w>a)\\k<w") (refused "(?<w>a)\\kw")
                 (refused "(?<w>a)(?<v>b)\\k<v>\\k<w>")))
    ;; 3. \#
    (check "regex 4.0: \\# is the character #, in a class and out, with the c flag or without"
           '(((1 2)) ((0 1) (1 2)) ((1 2)))
           (list (on-all "\\#" "a#b") (on-all "[\\#a]" "a#b") (on-all "\\#" "a#b" :comments t)))
    ;; 4. comments
    (check "regex 4.0: under the c flag a comment runs from a # to the next, or to the end, and is not there"
           '(((0 2)) ((0 2)) ((0 2)) ((0 1)))
           (list (on-all "a#first#b" "ab" :comments t)
                 (on-all "a#one#b#two" "ab" :comments t)
                 (on-all "#lead#ab#" "ab" :comments t)
                 (on-all "a#b" "ab" :comments t)))
    (check "regex 4.0: a # in a class, in a class subtracted, or escaped is no comment; one after an escaped backslash is"
           '(((1 2)) ((1 2)) ((1 2)) ((0 2)))
           (list (on-all "[#]" "a#b" :comments t)
                 (on-all "[a-z#-[a-z]]" "a#b" :comments t)
                 (on-all "\\#" "a#b" :comments t)
                 (on-all "\\\\#x#b" "\\b" :comments t)))
    (check "regex 4.0: without the c flag a # is a character, and with q the flag does nothing"
           '(((0 3)) ((0 3)) ((0 1)))
           (list (on-all "a#b" "a#b") (on-all "a#b" "a#b" :comments t :quote t)
                 (on-all "a#b" "a#b" :comments t)))
    (check "regex 4.0: comments go before the x flag's white space, and a comment may hold a group's parenthesis"
           '(((0 2)) ((0 2 "b")) #(nil "n") #(0 0))
           (list (on-all "a #a b# b" "ab" :comments t :extended t)
                 (on-all "a#(#(b)" "ab" :comments t)
                 (heddle:regex-group-names "#(?<m>#(?<n>b)" :comments t)
                 (heddle:regex-group-parents "#(#(b)" :comments t)))
    (check "regex 4.0: the routing is asked of the pattern less its comments"
           '(:thompson :native)
           (list (heddle:regex-routing-info "(a)#\\1#" :comments t)
                 (heddle:regex-routing-info "(a)#x#\\1" :comments t)))
    ;; 5. an assertion and a quantifier
    (check "regex 4.0: an assertion followed by a quantifier is refused from 4.0 up, and taken below it"
           '((t t t t) (t t t t) (nil nil nil nil))
           (mapcar (lambda (dialect)
                     (under dialect (lambda ()
                                      (mapcar #'refused '("alp^?ha" "^{2}alpha" "alpha$+" "a$*")))))
                   '(:maximal :xpath-4.0 :xpath-3.0)))
    (check "regex 4.0: a group that holds an assertion may still be repeated"
           '(nil ((0 1))) (list (refused "(^)*a") (on-all "(?:^)?a" "a")))
    ;; 6. below 4.0
    (dolist (dialect '(:xpath-3.0 :xpath-2.0))
      (check (format nil "regex 4.0: under ~(~a~) each of them is refused, as it was" dialect)
             '(t t t t t t)
             (under dialect
                    (lambda ()
                      (list (refused "(?<n>a)") (refused "(a)\\k<a>") (refused "\\#") (refused "[\\#]")
                            (refused "a#b#" :comments t)
                            (handler-case (progn (heddle:regex-group-names "(?<n>a)") nil)
                              (error () t)))))))
    (check "regex 4.0: under 4.0 by name each is taken, as under the default"
           '(nil nil nil nil)
           (under :xpath-4.0
                  (lambda ()
                    (list (refused "(?<n>a)") (refused "(?<n>a)\\k<n>") (refused "\\#")
                          (refused "a#b#" :comments t)))))
    ;; 7. the cache does not carry one dialect's answer to another
    (heddle:clear-regex-cache)
    (check "regex 4.0: a pattern compiled under 4.0 is still refused under 3.0, and compiled again under 4.0"
           '(t t t)
           (list (and (heddle:compile-xpath-regex "(?<n>a)\\#") t)
                 (under :xpath-3.0
                        (lambda () (handler-case (progn (heddle:compile-xpath-regex "(?<n>a)\\#") nil)
                                     (error () t))))
                 (and (heddle:compile-xpath-regex "(?<n>a)\\#") t)))
    (check "regex 4.0: the c flag is part of what a compiled pattern is recalled by"
           '(t nil)
           (progn (heddle:clear-regex-cache)
                  (list (and (heddle:xpath-regex-match-p (heddle:compile-xpath-regex "a#b#" :comments t) "a") t)
                        (and (heddle:xpath-regex-match-p (heddle:compile-xpath-regex "a#b#") "a") t))))))

(defun test-regex40-word-boundary ()
  "F&O 4.0's `\\b` and `\\B` (§6.1.8.2), by XPath's own \\w: a symbol, a mark
   and any digit are word characters and `_` is not, which is where it
   parts from cl-ppcre's. The draft's four conditions, on every backend;
   the cases the XSLT 4.0 corpus pins the difference with; every engine
   route agreeing with the backtracker over random patterns and texts, as
   strings and as octets; cl-ppcre's own boundary left as it was; and both
   refused below 4.0, in a class, and before a quantifier."
  (let ((rs (host:seed-random-state 20261019)))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (spans (backend pattern text &rest flags)
               (mapcar (lambda (m) (cons (heddle:match-result-start m) (heddle:match-result-end m)))
                       (heddle:xpath-regex-scan-all (apply #'compiled pattern :backend backend flags) text)))
             (on-all (pattern text)
               (let ((answers (mapcar (lambda (backend) (spans backend pattern text))
                                      '(:thompson :native :auto))))
                 (if (every (lambda (a) (equal a (first answers))) answers)
                     (first answers)
                     (cons :differ answers))))
             (refused (pattern)
               (handler-case (progn (compiled pattern) nil) (error () t))))
      ;; 1. the four conditions
      (check "word boundary: \\b at the start and the end where a word character stands there, and between a word character and one that is none"
             '(((0 . 0) (2 . 2) (3 . 3) (5 . 5)) ((1 . 1) (4 . 4)) nil ((0 . 0))
               ((0 . 0) (1 . 1) (2 . 2)) ((0 . 0) (2 . 2)))
             (list (on-all "\\b" "ab cd") (on-all "\\B" "ab cd")
                   ;; "the string is not empty": no boundary in the empty string
                   (on-all "\\b" "") (on-all "\\B" "")
                   ;; nor anywhere in a string of no word character
                   (on-all "\\B" "  ") (on-all "\\b" "ab")))
      ;; 2. XPath's \w, not cl-ppcre's
      (check "word boundary: `_` is no word character and a symbol is one"
             '(((0 . 1) (5 . 6)) ((1 . 2)) ((3 . 4)) ((0 . 3) (4 . 13)))
             (list (on-all "\\ba\\b" "a ba a_b a$") (on-all "\\b_" "a_ _") (on-all "\\b\\$" "a$ $")
                   (on-all "\\b\\w+\\b" "one two+three")))
      (check "word boundary: the corpus's cases, where punctuation follows a boundary or does not"
             '(((1 . 5)) ((1 . 5)) ((6 . 10)) ((1 . 2)) ((0 . 7)) ((0 . 1)))
             (list (on-all "\\b@foo" "a@foo @foo") (on-all "\\b,foo" "a,foo ,foo")
                   (on-all "\\B@foo" "a@foo @foo") (on-all "\\By\\b" "xy y")
                   (on-all ".*\\b(\\w+)\\b" "one two") (on-all "\\bé" "é aé")))
      (check "word boundary: cl-ppcre's \\b, for the s-expression front end, is still its own"
             '(((0 . 1)) ((0 . 1) (5 . 6)))
             (flet ((sexp-spans (text)
                      (mapcar (lambda (m) (cons (heddle:match-result-start m) (heddle:match-result-end m)))
                              (heddle:xpath-regex-scan-all
                               (heddle:compile-sexp-regex '(:sequence :word-boundary #\a :word-boundary))
                               text))))
               ;; `_` is a word character there, so a_b has no boundary after its a
               (list (sexp-spans "a ba a_b") (spans :thompson "\\ba\\b" "a ba a_b"))))
      ;; 3. every route against the backtracker
      (let ((asked 0) (wrong nil)
            (heddle:*dfa-warm-work* 0))
        (dotimes (round 300)
          (let* ((p (format nil "~a~a~a~a~a"
                            (pick '("" "\\b" "\\B" "(\\w+)" "\\w*" "x" "[a-z]+ "))
                            (pick '("\\b" "\\B" "\\b\\b" "\\B\\b"))
                            (pick '("\\w+" "a" "(a|_)" "\\$" "." "[^ ]*" "(\\w+)=(\\d+)" ""))
                            (pick '("" "\\b" "\\B" "$"))
                            (pick '("" "x" "\\s" "\\d"))))
                 (thompson (handler-case (compiled p :backend :thompson) (error () nil)))
                 (bare (and thompson (handler-case (compiled p :backend :thompson :captures nil) (error () nil))))
                 (native (and thompson (handler-case (compiled p :backend :native) (error () nil)))))
            (when native
              (dotimes (q 6)
                (let* ((text (coerce (with-output-to-string (o)
                                       (dotimes (piece (random 14 rs))
                                         (write-string (pick '("a" "ab" "x" "_" "$" " " "=" "7" "é" "a=1" "+" "中" "." "x_"
                                                               "  " "a$" "٣"))
                                                       o)))
                                     '(simple-array character (*))))
                       (o (%octets text))
                       (want (mapcar (lambda (m) (list (heddle:match-result-start m) (heddle:match-result-end m)
                                                       (coerce (heddle:match-result-groups m) 'list)))
                                     (heddle:xpath-regex-scan-all native text))))
                  (flet ((scan (cr)
                           (mapcar (lambda (m) (list (heddle:match-result-start m) (heddle:match-result-end m)
                                                     (coerce (heddle:match-result-groups m) 'list)))
                                   (heddle:xpath-regex-scan-all cr text))))
                    (incf asked)
                    (unless (or wrong
                                (and (equal want (scan thompson)) (equal want (scan thompson))
                                     (eq (and want t) (and (heddle:xpath-regex-match-p bare text) t))
                                     (eq (and want t)
                                         (and (heddle:xpath-regex-match-range-p bare o 0 (length o)) t))))
                      (setf wrong (list p text want (scan thompson)
                                        (and (heddle:xpath-regex-match-p bare text) t)
                                        (and (heddle:xpath-regex-match-range-p bare o 0 (length o)) t))))))))))
        (check (format nil "word boundary: the automaton routes = the backtracker, scans with groups and tests over strings and octets, over ~d texts" asked)
               nil wrong))
      ;; a boundary is a zero-length match of a pattern that does not match
      ;; the empty string: a place to split at, on every backend
      (check "word boundary: split takes \\b's zero-length matches, and still refuses a pattern that matches the empty string"
             '(("" "abc" "") ("" "abc" "") ("" "abc" "") ("" "ab" " " "cd" "") t t)
             (flet ((split (backend pattern text)
                      (handler-case (heddle:xpath-regex-split (compiled pattern :backend backend) text)
                        (error () t))))
               (list (split :thompson "\\b" "abc") (split :native "\\b" "abc") (split :auto "\\b" "abc")
                     (split :thompson "\\b" "ab cd")
                     (split :thompson "\\B" "abc") (split :thompson "x*" "abc"))))
      ;; 4. where it is refused
      (check "word boundary: refused below 4.0, in a class, and before a quantifier"
             '((t t) (t t) (t t t t) nil)
             (list (let ((heddle:*regex-dialect* :xpath-3.0)) (list (refused "a\\b") (refused "\\Ba")))
                   (list (refused "[\\b]") (refused "[a\\B]"))
                   (list (refused "\\b?a") (refused "a\\B*") (refused "\\b{2}") (refused "\\b+"))
                   (refused "(?:\\b)?a"))))))

(defun test-regex40-lookaround ()
  "F&O 4.0's four look-arounds (§6.1.8.3 to 6), which only the backtracker
   runs (compiler.lisp: %COMPILE-LOOKAROUND; executor.lisp: the :LOOK state).
   The draft's own examples and the QT4 cases booked on them; what a
   lookahead captures, keeps, and gives back; a lookbehind's alternatives
   of different lengths; each against a pattern without the assertion that
   must agree with it, over random patterns and texts; where a pattern with
   one is routed, and that :thompson refuses it; and what is refused as
   syntax, at 4.0 and below it."
  (let ((rs (host:seed-random-state 20261020))
        ;; the backtracker's look-arounds: a lookahead that ends its pattern
        ;; would be the automaton's (TEST-REGEX40-TRAILING-LOOKAHEAD)
        (heddle:*trailing-lookahead-enabled* nil))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (simple (string) (coerce string '(simple-array character (*))))
             (spans (pattern text &rest flags)
               ;; each match as (start end group…), a group as its text or NIL
               (mapcar (lambda (m)
                         (list* (heddle:match-result-start m) (heddle:match-result-end m)
                                (map 'list (lambda (g) (and g (subseq text (car g) (cdr g))))
                                     (subseq (heddle:match-result-groups m) 1))))
                       (heddle:xpath-regex-scan-all (apply #'compiled pattern flags) text)))
             (first-span (pattern text)
               (let ((m (heddle:xpath-regex-scan (compiled pattern) text)))
                 (and m (list (heddle:match-result-start m) (heddle:match-result-end m)))))
             (refused (pattern &rest flags)
               (handler-case (progn (apply #'compiled pattern flags) nil) (error () t))))
      ;; 1. lookahead
      (check "lookaround: the draft's example, a*(?=x) on aaax, has a match at 1 and an empty one at 4"
             '((0 3) (3 3)) (spans "a*(?=x)" "aaax"))
      (check "lookaround: the QT4 cases booked on it, each a trailing lookahead that captures"
             '(((0 1 "b") (1 2 "c"))
               ((0 8 "Chapter" "12") (11 20 "Appendix" "7"))
               ((0 8 "Chapter" "12" "b"))
               ((0 8 "Chapter" "12" ""))
               ((0 1 "b")))
             (list (spans ".(?=(.))" "abc")
                   (spans "(Chapter|Appendix)\\s+(?=(\\d+))" "Chapter 12 Appendix 7 Index x")
                   (spans "(Chapter|Appendix)\\s+(?=(\\d+)([a-z])?)" "Chapter 12b")
                   (spans "(Chapter|Appendix)\\s+(?=(\\d+)([a-z]?))" "Chapter 12")
                   (spans "a(?=(.))" "ab a")))
      (check "lookaround: a lookahead consumes nothing, wherever it stands; a negative one holds where its body does not match"
             '(((1 1)) ((0 4)) nil ((0 3) (4 6)) ((1 2)) ((0 2 nil "a")))
             (list (spans "(?=a)" "ba") (spans "^(?=.*\\d)\\w+$" "abc1") (spans "^(?=.*\\d)\\w+$" "abcd")
                   (spans "\\w+(?!\\d)" "ab1 cd") (spans "(*positive_lookahead:b)." "ab")
                   ;; its group is numbered and captures nothing
                   (spans "q(?!(u))(.)" "qa qu")))
      (check "lookaround: a lookahead is asked once: what follows does not backtrack into it (perlre's (?=(a+))a*b\\1)"
             '((3 6 "a")) (spans "(?=(a+))a*b\\1" "baaabac"))
      (check "lookaround: what a lookahead captured is given back where what follows it fails"
             '((0 2 nil "a")) (spans "(?=(a))ab|(a)c" "ac"))
      (check "lookaround: and what a negative lookahead's body captured, where the body matched and so the assertion failed"
             '((0 2 nil "b")) (spans "a(?!(b))c|a(b)" "ab"))
      (check "lookaround: the flags reach inside: i, s and m"
             '(((0 1)) ((0 1)) ((2 3)))
             (list (spans "a(?=B)" "ab" :case-insensitive t)
                   (spans "a(?=.b)" (format nil "a~%b") :single-line t)
                   (spans "(?=^b)." (format nil "a~%b") :multiline t)))
      (check "lookaround: an assertion after a lookahead is at the lookahead's place, not after its body"
             '(nil ((0 1))) (list (spans "x(?=y)$" "xy") (spans "x(?=y)" "xy")))
      ;; 2. lookbehind
      (check "lookaround: a lookbehind holds where one of its alternatives ends, each its own length; a negative one where none does"
             '(((1 2)) ((4 5)) ((2 3) (5 6)) ((2 3)) ((3 4) (4 5)) ((0 1)))
             (list (spans "(?<=a)b" "ab cb") (spans "(?<!a)b" "ab cb")
                   (spans "(?<=ab|c)d" "abd cd bd") (spans "(?<=[a-c]\\d)x" "a1x d1x")
                   (spans "(*negative_lookbehind:a)b" "ab bb")
                   ;; an empty alternative ends everywhere
                   (spans "(?<=)a" "a")))
      (check "lookaround: a lookbehind reads before where the search began, and not before the string"
             '(((1 2)) nil ((3 4)))
             (list (spans "(?<=a)b" "ab") (spans "(?<=a)b" "b")
                   (let ((m (heddle:xpath-regex-scan (compiled "(?<=ab)c") "zabc" :start 3)))
                     (and m (list (list (heddle:match-result-start m) (heddle:match-result-end m)))))))
      ;; 3. against patterns that must agree
      (let ((asked 0) (wrong nil))
        (dotimes (round 250)
          (let* ((a (pick '("a" "[ab]+" "\\w+" "x*" "(a|ab)" "a?b" ".")))
                 (b (pick '("b" "\\d" "[a-c]" "c+" "(b|bc)" "\\s")))
                 (c (pick '("a" "b" "[ab]" "\\d" "."))))
            (dotimes (q 6)
              (let ((text (simple (with-output-to-string (o)
                                    (dotimes (piece (random 12 rs))
                                      (write-string (pick '("a" "b" "ab" "c" "1" " " "x" "abc" "b1" "ca")) o))))))
                (incf asked)
                (unless wrong
                  ;; A(?=B): where A(B) first matches, ending where its group begins
                  (let ((m (heddle:xpath-regex-scan (compiled (format nil "(?:~a)(~a)" a b)) text))
                        (got (first-span (format nil "(?:~a)(?=~a)" a b) text)))
                    (unless (equal got (and m (list (heddle:match-result-start m)
                                                    (car (svref (heddle:match-result-groups m)
                                                                (1- (length (heddle:match-result-groups m))))))))
                      (setf wrong (list :ahead a b text got))))
                  ;; (?<=C)A: where CA first matches, a character on
                  (let ((want (first-span (format nil "~a(?:~a)" c a) text))
                        (got (first-span (format nil "(?<=~a)(?:~a)" c a) text)))
                    (unless (equal got (and want (list (1+ (first want)) (second want))))
                      (setf wrong (list :behind c a text got want))))
                  ;; a negative assertion of one character is the class of the rest, or the end
                  ;; (what a dot does not match is a newline or a return)
                  (let ((rest (if (string= c ".")
                                  "[\\n\\r]"
                                  (format nil "[^~a]" (string-trim "[]" c)))))
                    (unless (and (eq (and (first-span (format nil "(?:~a)(?!~a)" a c) text) t)
                                     (and (first-span (format nil "(?:~a)(?:~a|$)" a rest) text) t))
                                 (eq (and (first-span (format nil "(?<!~a)(?:~a)" c a) text) t)
                                     (and (first-span (format nil "(?:~a|^)(?:~a)" rest a) text) t)))
                      (setf wrong (list :negative a c text)))))))))
        (check (format nil "lookaround: each assertion = the pattern without it that must agree, over ~d texts" asked)
               nil wrong))
      ;; 4. groups in a lookahead are numbered, named and nested as anywhere
      (check "lookaround: a group in a lookahead has its number, its name and its parent"
             '(#(0 0 1 0) #(nil "x" "y") ((0 1 "a" "b")))
             (list (heddle:regex-group-parents "(a(?=(b)))(?!(c))")
                   (heddle:regex-group-names "(?<x>a(?=(?<y>b)))")
                   (spans "(?<x>a(?=(?<y>b)))" "ab")))
      (check "lookaround: which groups lie inside a lookahead, positive or negative, at any depth; none in a pattern with none"
             '(#(nil nil t t nil t) #(nil t t) #(nil nil nil) #(nil nil))
             (list (heddle:regex-lookahead-groups "(a)(?=(b(c)))(d)(?!(e))")
                   (heddle:regex-lookahead-groups "(?=(?<x>a(?=(b))))")
                   (heddle:regex-lookahead-groups "(a)(?<=b)(c)")
                   (heddle:regex-lookahead-groups "#(?=(#(a)(?=b)" :comments t)))
      (check "lookaround: and the same whether or not the lookahead ends the pattern and is the automaton's"
             '(#(nil nil t) #(nil nil t))
             (list (let ((heddle:*trailing-lookahead-enabled* t)) (heddle:regex-lookahead-groups "(a)(?=(b))"))
                   (heddle:regex-lookahead-groups "(a)(?=(b))")))
      ;; 5. routing
      (check "lookaround: a pattern with one is :native's by :auto, with a back-reference too, and :thompson refuses it by name"
             '((:native :lookaround) (:native :lookaround) (:native :lookaround) t)
             (list (multiple-value-list (heddle:regex-routing-info "a(?=b)"))
                   (multiple-value-list (heddle:regex-routing-info "(a)(?<!b)\\1"))
                   (multiple-value-list (heddle:regex-routing-info "a(?=b)" :captures nil))
                   (refused "a(?=b)" :backend :thompson)))
      (check "lookaround: replace and split read its matches, the empty ones too"
             '("a-b-c" ("a" ",b" ",c"))
             (list (heddle:xpath-regex-replace-all (compiled "(?<=[a-z])(?=[a-z])") "abc" "-")
                   (heddle:xpath-regex-split (compiled "(?=,)") "a,b,c")))
      ;; 6. what is refused
      (check "lookaround: a lookbehind takes single characters only: no group, quantifier, anchor or back-reference"
             '(t t t t t t t nil nil)
             (list (refused "(?<=(a))b") (refused "(?<=(?:a))b") (refused "(?<=a+)b") (refused "(?<=a?)b")
                   (refused "(?<=^|,)\\w") (refused "(a)(?<=\\1)b") (refused "(?<=a\\b)b")
                   (refused "(?<=a|bc|[d-f].\\d)x") (refused "(?<!\\p{Lu}\\s)x")))
      (check "lookaround: no quantifier after one, though a group that holds one may have it; and an unclosed one is refused"
             '(t t t t nil t t)
             (list (refused "(?=a)*") (refused "(?!a)?b") (refused "(?<=a){2}") (refused "(*positive_lookahead:a)+")
                   (refused "(?:(?=a))?a") (refused "a(?=b") (refused "(*positive_lookahead a)")))
      (check "lookaround: under 3.0 each is refused, as it was"
             '(t t t t t)
             (let ((heddle:*regex-dialect* :xpath-3.0))
               (list (refused "a(?=b)") (refused "a(?!b)") (refused "(?<=a)b") (refused "(?<!a)b")
                     (refused "(*positive_lookahead:b)a")))))))

(defun test-regex40-trailing-lookahead ()
  "A positive lookahead that ends a pattern, on the automaton routes
   (thompson-xpath.lisp: %TRAILING-LOOKAHEAD-REWRITE, COMPILED-TRAILING-REGEX):
   X(?=Y) compiled as X(Y), the match's end read off a hidden group. Which
   patterns are taken so and which are left to the backtracker; the QT4
   cases; and every answer the backtracker gives, over random patterns and
   texts: scans with their groups, tests, replacements and splits, as
   strings and as octets."
  (let ((rs (host:seed-random-state 20261021))
        (heddle:*trailing-lookahead-enabled* t))
    (labels ((pick (seq) (elt seq (random (length seq) rs)))
             (simple (string) (coerce string '(simple-array character (*))))
             (route (pattern &rest keys)
               (multiple-value-list (apply #'heddle:regex-routing-info pattern keys)))
             (answers (pattern text &rest flags)
               ;; everything a caller can ask of PATTERN over TEXT, an error as :ERROR
               (let ((cr (apply #'compiled pattern flags)) (o (%octets text)))
                 (flet ((try (thunk) (handler-case (funcall thunk) (error () :error))))
                   (list (try (lambda ()
                                (mapcar (lambda (m)
                                          (list (heddle:match-result-start m) (heddle:match-result-end m)
                                                (coerce (heddle:match-result-groups m) 'list)))
                                        (heddle:xpath-regex-scan-all cr text))))
                         (try (lambda () (and (heddle:xpath-regex-match-p cr text) t)))
                         (try (lambda () (and (heddle:xpath-regex-match-range-p cr o 0 (length o)) t)))
                         (try (lambda ()
                                (let ((m (heddle:xpath-regex-scan cr text :start (min 2 (length text)))))
                                  (and m (list (heddle:match-result-start m) (heddle:match-result-end m))))))
                         (try (lambda () (heddle:xpath-regex-replace-all cr text "[$0|$1]")))
                         (try (lambda () (heddle:xpath-regex-split cr text)))
                         (try (lambda () (multiple-value-list
                                          (heddle:xpath-regex-scan-range cr o 0 (length o)))))))))
             (both (pattern text &rest flags)
               ;; the automaton's answers, or both where the backtracker's differ
               (let ((mine (apply #'answers pattern text flags))
                     (want (let ((heddle:*trailing-lookahead-enabled* nil))
                             (apply #'answers pattern text flags))))
                 (if (equal mine want) mine (list :differ mine want)))))
      ;; 1. which patterns
      (check "trailing lookahead: a positive lookahead that ends the pattern, or an alternative of it, is :thompson's"
             '((:thompson :trailing-lookahead) (:thompson :trailing-lookahead) (:thompson :trailing-lookahead)
               (:thompson :trailing-lookahead) (:thompson :trailing-lookahead))
             (list (route "a(?=b)") (route "(?=a)") (route "a(?=b)|c(?=d)|e") (route "(a|b)+\\s*(?=(\\d+)([a-z])?)")
                   (route "a(*positive_lookahead:b)")))
      (check "trailing lookahead: any other look-around is the backtracker's: followed by anything, negative, behind, in a group or a repeat, two of them, or with a back-reference"
             '((:native :lookaround) (:native :lookaround) (:native :lookaround) (:native :lookaround)
               (:native :lookaround) (:native :lookaround) (:native :lookaround) (:native :lookaround)
               (:native :lookaround) (:native :lookaround))
             (list (route "x(?=y)$") (route "a(?=b)c") (route "a(?!b)") (route "(?<=a)b") (route "(a(?=b))")
                   (route "(?:a(?=b))+") (route "(?=a)b(?=c)") (route "a(?=b(?=c))") (route "(a)(?=\\1)")
                   (route "(a)\\1(?=b)")))
      (check "trailing lookahead: nor a lookbehind that ends the pattern, which looks the other way"
             '((:native :lookaround) ((1 2)))
             (list (route "\\w(?<=b)")
                   (mapcar (lambda (m) (list (heddle:match-result-start m) (heddle:match-result-end m)))
                           (heddle:xpath-regex-scan-all (compiled "\\w(?<=b)") "abc"))))
      (check "trailing lookahead: not where a capture is implementation-dependent and is read; with the flag off; and :thompson by name takes the one and refuses the rest"
             '((:native :lookaround) (:thompson :trailing-lookahead) (:native :lookaround) nil t)
             (list (route "(a*)+(?=b)") (route "(a*)+(?=b)" :captures nil)
                   (let ((heddle:*trailing-lookahead-enabled* nil)) (route "a(?=b)"))
                   (handler-case (progn (compiled "a(?=b)" :backend :thompson) nil) (error () t))
                   (handler-case (progn (compiled "a(?=b)c" :backend :thompson) nil) (error () t))))
      ;; 2. the answers
      (flet ((spans (pattern text)
               (mapcar (lambda (m)
                         (list* (heddle:match-result-start m) (heddle:match-result-end m)
                                (map 'list (lambda (g) (and g (subseq text (car g) (cdr g))))
                                     (subseq (heddle:match-result-groups m) 1))))
                       (heddle:xpath-regex-scan-all (compiled pattern) text))))
        (check "trailing lookahead: the draft's example and the QT4 cases, by the automaton"
               '(((0 3) (3 3))
                 ((0 1 "b") (1 2 "c"))
                 ((0 8 "Chapter" "12") (11 20 "Appendix" "7"))
                 ((0 8 "Chapter" "12" "b"))
                 ((0 8 "Chapter" "12" ""))
                 ((0 1 "b")))
               (list (spans "a*(?=x)" "aaax") (spans ".(?=(.))" "abc")
                     (spans "(Chapter|Appendix)\\s+(?=(\\d+))" "Chapter 12 Appendix 7 Index x")
                     (spans "(Chapter|Appendix)\\s+(?=(\\d+)([a-z])?)" "Chapter 12b")
                     (spans "(Chapter|Appendix)\\s+(?=(\\d+)([a-z]?))" "Chapter 12")
                     (spans "a(?=(.))" "ab a")))
        (check "trailing lookahead: the text a lookahead read is there for the next match; an alternative without one ends where it ends"
               '(((0 2) (2 2)) ((0 1) (3 4) (6 7)) ((0 1) (1 2) (2 3)))
               (list (spans "a*(?=a)" "aaa") (spans "a(?=b)|c(?=d)|e" "ab cd e cx") (spans "\\d(?=\\d)|\\d$" "123")))
        (check "trailing lookahead: replace and split read the pattern's own groups and ends"
               '("1,234,567" ("a" " b,c" " d") "<a|b>b")
               (list (heddle:xpath-regex-replace-all (compiled "\\d(?=(\\d{3})+$)") "1234567" "$0,")
                     (heddle:xpath-regex-split (compiled ",(?= )") "a, b,c, d")
                     ;; $1 is the lookahead's group, $2 names no group of the pattern's
                     (heddle:xpath-regex-replace-all (compiled "a(?=(b))") "ab" "<$0|$1$2>"))))
      ;; a test for a match is asked of the pattern with the lookahead's body
      ;; spliced in, whose pieces stand at the top level: there its x is a
      ;; literal a test may start from, which the hidden group hides
      (let* ((heddle:*dfa-warm-work* 0) (heddle:*reverse-inner-enabled* t)
             (cr (compiled "[a-z]+ \\d+(?=x)" :captures nil))
             (bare (heddle::compiled-trailing-regex-bare cr))
             (inner (heddle::compiled-trailing-regex-inner cr)))
        (check "trailing lookahead: a test is asked of the pattern with the body spliced in, not of the one with the hidden group"
               '("x" nil nil t nil)
               (list (let ((ri (heddle::compiled-thompson-regex-reverse-other bare)))
                       (and ri (heddle::ri-literal ri)))
                     (heddle::compiled-thompson-regex-reverse-other inner)
                     (and (heddle:xpath-regex-match-p cr "the quick brown fox 12 jumps") t)
                     (and (heddle::compiled-thompson-regex-warm bare) t)
                     (and (heddle::compiled-thompson-regex-warm inner) t))))
      ;; 3. against the backtracker
      (let ((asked 0) (wrong nil) (taken 0))
        (dotimes (round 300)
          (let* ((x (pick '("a" "[ab]+" "\\w+" "x*" "(a|ab)" "(a)?b" "." "(\\w+)\\s" "" "(a|b)(c)?" "^a" "\\d+")))
                 (y (pick '("b" "\\d" "[a-c]" "c+" "(b|bc)" "\\s" "(.)" "(\\d+)([a-z])?" "$" "" "b|(c)" "\\w*x")))
                 (p (case (random 6 rs)
                      (0 (format nil "~a(?=~a)|~a" x y (pick '("c" "(x)" "\\d"))))
                      (1 (format nil "~a|~a(?=~a)" (pick '("c" "(x)" "\\d")) x y))
                      (t (format nil "~a(?=~a)" x y))))
                 (flags (case (random 5 rs) (0 '(:case-insensitive t)) (1 '(:multiline t)) (t '()))))
            (when (equal (apply #'route p flags) '(:thompson :trailing-lookahead)) (incf taken))
            (dotimes (q 5)
              (let ((text (simple (with-output-to-string (o)
                                    (dotimes (piece (random 12 rs))
                                      (write-string (pick (list "a" "b" "ab" "c" "1" " " "x" "abc" "b1" "ca" "A"
                                                                (string #\Newline) "é" "12a"))
                                                    o))))))
                (incf asked)
                (unless wrong
                  (let ((got (handler-case (apply #'both p text flags) (error (e) (list :differ :error e)))))
                    (when (eq (first got) :differ)
                      (setf wrong (list p flags text got)))))))))
        (check (format nil "trailing lookahead: the automaton = the backtracker in scans, groups, tests, replacements and splits, over ~d texts" asked)
               nil wrong)
        (check "trailing lookahead: and most of those patterns were the automaton's" t (> taken 200))))))

(defun test-literal-reading-budget ()
  "A search or test that starts from a literal or a class counts what it
   reads FORWARDS from each start it finds, not only backwards, and gives
   the literal up past the input's length (search-dfa.lisp:
   %REVERSE-INNER-SPAN and its octets, %REVERSE-OTHER-MATCH-P and its
   octets). The text that showed it: short lines with an occurrence each,
   far apart, which keep the literal on, then one long line of occurrences
   whose run forward reads to the line's end, with what the pattern wants on
   the line after. Counted, every route makes a handful of runs forward,
   not one for each occurrence, and answers as the plain search does."
  (let ((heddle:*regex-backend* :thompson) (heddle:*dfa-warm-work* 0)
        (heddle:*search-dfa-enabled* t) (heddle:*reverse-inner-enabled* t)
        (heddle:*reverse-class-enabled* t) (heddle:*alphabet-compression* t)
        (heddle:*octet-match-enabled* t)
        (runs 0))
    (flet ((text (unit n)
             (coerce (concatenate 'string
                                  (with-output-to-string (o)
                                    (dotimes (k 400) (format o "~90,,,'.@a ~a~%" "" unit)))
                                  (with-output-to-string (o) (dotimes (k n) (write-string unit o)))
                                  (string #\Newline) "z")
                     '(simple-array character (*))))
           (count-run (f &rest args) (incf runs) (apply f args)))
      (dolist (name '(heddle::%search-forward heddle::%search-forward-octets heddle::%search-forward-octets-span))
        (host:encapsulate name 'count-calls #'count-run))
      (unwind-protect
           (flet ((asked (pattern unit how)
                    ;; (answer, whether the runs forward are as many for a long
                    ;; line of 8,000 as for one of 2,000): the short lines' runs,
                    ;; which pay, and a handful on the long line, not its length
                    (flet ((once (n)
                             (let* ((cr (compiled pattern :backend :thompson :captures nil))
                                    (s (text unit n)) (o (%octets s)))
                               ;; warm, on a text the literal pays on
                               (heddle:xpath-regex-match-p cr (text unit 3))
                               (setf runs 0)
                               (let ((answer (ecase how
                                               (:match (and (heddle:xpath-regex-match-p cr s) t))
                                               (:octets (and (heddle:xpath-regex-match-range-p cr o 0 (length o)) t))
                                               (:scan (length (heddle:xpath-regex-scan-all cr s)))
                                               (:range (multiple-value-list
                                                        (heddle:xpath-regex-scan-range cr o 0 (length o)))))))
                                 (values answer runs)))))
                      (multiple-value-bind (answer short) (once 2000)
                        (multiple-value-bind (again long) (once 8000)
                          (list (and (equal answer again) answer) (< (- long short) 50)))))))
             (check "literal budget: from a first literal its prefix cannot hold, a search and a test give it up, over strings and octets"
                    '((nil t) (nil t) (0 t) ((nil) t))
                    (mapcar (lambda (how) (asked "[a-z]+ x.*z" "ab x " how)) '(:match :octets :scan :range)))
             (check "literal budget: from a later literal or a class, a test gives it up, over strings and octets"
                    '((nil t) (nil t) (nil t) (nil t))
                    (list (asked "[a-z]+ \\d+x.*z" "ab 1x " :match) (asked "[a-z]+ \\d+x.*z" "ab 1x " :octets)
                          (asked "\\d+ [A-Z].*z" "1 X " :match) (asked "\\d+ [A-Z].*z" "1 X " :octets)))
             ;; and what it gives up to answers as the plain search does
             (let* ((s (text "ab x " 300)) (o (%octets s)))
               (flet ((spans (cr) (mapcar (lambda (m) (list (heddle:match-result-start m) (heddle:match-result-end m)))
                                          (heddle:xpath-regex-scan-all cr s))))
                 (check "literal budget: given up, the search goes on from where it stopped and finds what the plain one finds"
                        t
                        (let ((on (let ((cr (compiled "[a-z]+ x[^z]*$|z" :backend :thompson)))
                                    (heddle:xpath-regex-match-p cr (text "ab x " 3))
                                    (list (spans cr) (multiple-value-list (heddle:xpath-regex-scan-range cr o 0 (length o))))))
                              (off (let ((heddle:*reverse-inner-enabled* nil)
                                         (cr (compiled "[a-z]+ x[^z]*$|z" :backend :thompson)))
                                     (list (spans cr) (multiple-value-list (heddle:xpath-regex-scan-range cr o 0 (length o)))))))
                          (equal on off))))))
        (dolist (name '(heddle::%search-forward heddle::%search-forward-octets heddle::%search-forward-octets-span))
          (host:unencapsulate name 'count-calls))))))

;;; counted repeats that count, and a backtracker and a program build that do
;;; not recurse per state (plan-0233)

(defun count-nfa-states (start)
  "States reachable from START, walked without recursion."
  (let ((seen (make-hash-table :test 'eq)) (todo (list start)))
    (loop while todo
          do (let ((s (pop todo)))
               (when (and s (not (gethash s seen)))
                 (setf (gethash s seen) t)
                 (push (heddle::nfa-state-next1 s) todo)
                 (push (heddle::nfa-state-next2 s) todo))))
    (hash-table-count seen)))

(defun preorder-mismatch (program)
  "NIL when PROGRAM's state ids are the preorder of a recursive walk from its
   start, next1 before next2 — the numbering NFA->THOMPSON-PROGRAM gave
   before its walk became a loop; else the first (id position) that is not."
  (let ((seen (make-hash-table)) (k 0) (bad nil))
    (labels ((visit (i)
               (when (and (>= i 0) (not (gethash i seen)))
                 (setf (gethash i seen) t)
                 (unless (or bad (= i k)) (setf bad (list i k)))
                 (incf k)
                 (visit (aref (heddle::tp-next1 program) i))
                 (visit (aref (heddle::tp-next2 program) i)))))
      (visit (heddle::tp-start program))
      bad)))

(defun test-counted-repeats ()
  (labels ((as (n) (make-string n :initial-element #\a))
           (corpus-input (n)
             ;; N + 2 characters joined by %%%, as unicode-90's fn-matches24 builds
             (with-output-to-string (o)
               (dotimes (i (+ n 2))
                 (when (plusp i) (write-string "%%%" o))
                 (write-char #\A o))))
           (bb-as (n) (concatenate 'string "bb" (as n)))
           (ask (backend pattern input &optional (captures t))
             (handler-case (let ((heddle:*regex-backend* backend))
                             (heddle:clear-regex-cache)
                             (if (heddle:xpath-regex-match-p
                                  (heddle:compile-xpath-regex pattern :captures captures) input)
                                 :true :false))
               (storage-condition () :stack)
               (error (e) (if (search "unrolls to more than" (princ-to-string e)) :refused :error)))))
    ;; THE CELLS: bounds x shapes, each on its matching input and one copy
    ;; short, on every door a caller reaches. At the base 3796 and 6899
    ;; exhausted the stack on :auto (NFA->THOMPSON-PROGRAM), the corpus shape
    ;; was refused from 5,882, the delegate door exhausted from 2,386, and
    ;; :auto's group at 100000 exhausted cl-ppcre's stack.
    (dolist (n '(1 100 3796 6899 100000))
      (dolist (shape (list (list "class" (format nil "^\\p{Ll}{~d}$" n) #'as)
                           (list "literal" (format nil "^a{~d}$" n) #'as)
                           (list "group" (format nil "^(a){~d}$" n) #'as)
                           (list "corpus" (format nil "^\\P{Ll}(%%%)(:?\\P{Ll}\\1){~d}\\P{Ll}$" n) #'corpus-input)
                           (list "delegate" (format nil "^(b)\\1a{~d}$" n) #'bb-as)))
        (destructuring-bind (name pattern input) shape
          (dolist (door '((:auto t) (:auto nil) (:native t)))
            (destructuring-bind (backend captures) door
              (check (format nil "counted ~a {~d} on ~(~a~)~:[, captures unread~;~]" name n backend captures)
                     '(:true :false)
                     (list (ask backend pattern (funcall input n) captures)
                           (ask backend pattern (funcall input (1- n)) captures))))))))
    ;; :thompson still unrolls: it answers below the state limit, the stack
    ;; no longer the bound, and refuses past it by name
    (dolist (n '(3796 6899))
      (check (format nil "counted: :thompson unrolls \\p{Ll}{~d} and answers" n) '(:true :false)
             (list (ask :thompson (format nil "^\\p{Ll}{~d}$" n) (as n))
                   (ask :thompson (format nil "^\\p{Ll}{~d}$" n) (as (1- n))))))
    (check "counted: :thompson refuses a{100000} by name" :refused (ask :thompson "^a{100000}$" "a"))
    ;; QT3 cbcl-matches-038, matches('aaa', 'a{2147483647}'): false — and no
    ;; two-billion-character literal prefix on the way (+PREFILTER-MAX-PREFIX+)
    (check "counted: {2147483647} answers false on 'aaa'" '(:false :false :false :false)
           (list (ask :auto "a{2147483647}" "aaa" nil)
                 (ask :native "a{2147483647}" "aaa")
                 (ask :native "(a){2147483647}" "aaa")
                 (ask :native "\\p{Ll}{2147483647}" "aaa")))
    ;; THE SHAPE: counted, not unrolled; small repeats still unrolled
    (check "counted: (a){100000} on :native is built once" t
           (< (count-nfa-states (heddle::compiled-nfa-regex-start-state
                                 (compiled "^(a){100000}$" :backend :native)))
              20))
    (check "counted: (a){100} on :native is unrolled as before" t
           (> (count-nfa-states (heddle::compiled-nfa-regex-start-state
                                 (compiled "^(a){100}$" :backend :native)))
              400))
    ;; THE DEPTH: a capture at the end of 100,000 copies, read back
    (check "counted: (a){100000} captures its last copy" '(99999 . 100000)
           (svref (heddle:match-result-groups
                   (heddle:xpath-regex-scan (compiled "^(a){100000}$" :backend :native) (as 100000)))
                  1))
    (check "counted: a{2,100000}? stops at two, a{2,100000} takes all" '((0 2) (0 5000))
           (list (let ((m (heddle:xpath-regex-scan (compiled "a{2,100000}?" :backend :native) (as 5000))))
                   (list (heddle:match-result-start m) (heddle:match-result-end m)))
                 (let ((m (heddle:xpath-regex-scan (compiled "a{2,100000}" :backend :native) (as 5000))))
                   (list (heddle:match-result-start m) (heddle:match-result-end m)))))
    ;; THE STEP: one backtrack a copy (the :? finding no colon), so 100,000
    ;; copies fit 200,000 steps; counted per state they took about a million
    (check "counted: a step is a backtrack — 100,000 copies within 200,000 steps" :true
           (let ((heddle:*backtrack-step-limit* 200000))
             (ask :native "^\\P{Ll}(%%%)(:?\\P{Ll}\\1){100000}\\P{Ll}$" (corpus-input 100000))))
    ;; THE NUMBERING: the program build's loop numbers as its recursion did
    (check "counted: :thompson programs numbered in recursive preorder" nil
           (loop for p in '("^(a|b)*c$" "x(?:y|z){2,4}w" "(a(b)?)+" "[a-c]+d?e*" "(?:ab|cd|ef)+g" "a{3}(b|c){0,2}")
                 for bad = (preorder-mismatch (heddle::compiled-thompson-regex-program
                                               (compiled p :backend :thompson)))
                 when bad return (list p bad)))
    ;; THE DIFFERENTIAL: every countable repeat counted against every one
    ;; unrolled, on :native, answers and groups — lazy repeats, bodies that
    ;; can match empty, repeats of repeats, back-references
    (let ((rs (host:seed-random-state 233)) (checks 0) (first-diff nil))
      (labels ((pick (seq) (elt seq (random (length seq) rs)))
               (body () (pick '("a" "b" "[ab]" "(a)" "(a|b)" "(a?)" "(a|)" "(ab|a)" "(?:a|bc)" "(b*)" "(a{1,2})" "." "((a){2})")))
               (counted ()
                 (let ((lo (random 3 rs)))
                   (format nil "~a{~d,~a}~a" (body) lo
                           (pick (list (+ lo (random 4 rs)) (+ lo (random 4 rs)) ""))
                           (pick '("" "" "?")))))
               (pattern ()
                 (format nil "~a~{~a~}~a" (pick '("" "^"))
                         (loop repeat (1+ (random 3 rs)) collect (pick (list (counted) (counted) "b" "(c)" "a*")))
                         (pick '("" "" "$" "c" "\\1")))))
        (dotimes (k 600)
          (let* ((p (pattern))
                 (counted (let ((heddle::*count-repeats-above* 0))
                            (ignore-errors (compiled p :backend :native))))
                 (unrolled (let ((heddle::*count-repeats-above* nil))
                             (ignore-errors (compiled p :backend :native)))))
            (when (and counted unrolled)
              (dotimes (q 6)
                (let ((s (coerce (loop repeat (random 10 rs) collect (pick "aabbc")) 'string)))
                  (incf checks)
                  (unless (or first-diff (equalp (answer counted s) (answer unrolled s)))
                    (setf first-diff (list p s (answer counted s) (answer unrolled s)))))))))
        (check (format nil "counted = unrolled over ~d comparisons" checks) nil first-diff)
        (check "counted: the differential compared enough" t (> checks 1500))))))

(defun test-extra-radix ()
  ;; a DFA state keyed by character caches its transitions past ASCII in a
  ;; radix by code point (%EXTRA-REF, %EXTRA-SET), not a property list read
  ;; by GETF: a lexer's string-literal state met every distinct character of
  ;; every text it read, and walked them all at each one (plan-0386 R3). A
  ;; cold lexer reads a literal of 20,000 distinct characters and the radix's
  ;; level boundaries; each state's cache is a vector, and the token the same
  (let* ((heddle::*dfa-enabled* t)
         (m (heddle:compile-tagged-alternation '((:str . "'[^']*'") (:name . "[a-z]+"))))
         (body (concatenate 'string
                            (map 'string #'code-char '(128 255 256 #x3F7F #x3F80 #x3FFF #x4000 #xFFFD #x10000 #x10FFFF))
                            (let ((s (make-string 20000)))
                              (dotimes (i 20000 s) (setf (char s i) (code-char (+ #x4E00 i)))))))
         (text (concatenate 'string "'" body "'x")))
    (check "extra radix: a cold lexer takes the literal of 20,010 characters past ASCII"
           (list :str (1+ (1+ (length body))))
           (multiple-value-bind (tag end) (heddle:lex-token m text :captures nil) (list tag end)))
    (check "extra radix: …and again, from the cache"
           (list :str (1+ (1+ (length body))))
           (multiple-value-bind (tag end) (heddle:lex-token m text :captures nil) (list tag end)))
    (check "extra radix: the text cut inside the literal is no token" nil
           (heddle:lex-token m text :end 5000 :captures nil))
    (let ((extras '()))
      (maphash (lambda (k state) (declare (ignore k)) (push (heddle::dfas-extra state) extras))
               (heddle::compiled-thompson-regex-dfa-states m))
      (check "extra radix: every state's cache past ASCII is a vector by code point, none a list"
             '(t nil)
             (list (and (some #'simple-vector-p extras) t)
                   (and (some #'consp extras) t))))))

;;; the i flag's fold from the caller (*CASE-FOLD-PROVIDER*, charset.lisp)

(defun warm-match (pattern input &rest flags)
  "PATTERN compiled afresh with FLAGS, run thirty times over 4,000 dots and
   INPUT, so a DFA builds its charsets: whether it matches then."
  (let ((cr (apply #'compiled pattern flags))
        (long (concatenate 'string (make-string 4000 :initial-element #\.) input)))
    (dotimes (i 30) (heddle:xpath-regex-match-p cr long))
    (and (heddle:xpath-regex-match-p cr long) t)))

(defun test-fold-provider ()
  ;; table A folds Q to x and nothing else; table B folds nothing. The i
  ;; flag reads whichever the provider answers, first use and warm, and a
  ;; table's preimages are its own: after a turn to B, a warm `x' no longer
  ;; takes Q, and a warm `Q' still matches itself
  (let* ((a (make-hash-table)) (b (make-hash-table)) (current a)
         (heddle:*case-fold-provider* (lambda () current)))
    (setf (gethash (char-code #\Q) a) (char-code #\x))
    (dolist (engine '(:auto :native :thompson))
      (setf current a)
      (check (format nil "provider ~(~a~): Q matches `x' under i by the caller's table" engine) t
             (matches "x" "Q" :case-insensitive t :backend engine))
      (check (format nil "provider ~(~a~): A does not match `a' where the table folds nothing" engine) nil
             (matches "a" "A" :case-insensitive t :backend engine))
      (loop for table in (list a b a b)
            for expected in '(t nil t nil)
            for turn from 1
            do (setf current table)
               (check (format nil "provider ~(~a~) turn ~d, warm: Q against `x'" engine turn) expected
                      (warm-match "x" "Q" :case-insensitive t :backend engine))
               (check (format nil "provider ~(~a~) turn ~d, warm: Q against itself" engine turn) t
                      (warm-match "Q" "Q" :case-insensitive t :backend engine))))
    (setf current a)
    (check "provider: the folded literal's charset is the table's" '(81 81 120 120)
           (coerce (heddle::literal-charset #\x #'heddle::case-fold-char) 'list)))
  (check "provider: none set, heddle's own fold (the Kelvin sign is k)" t
         (matches "k" (string (code-char #x212A)) :case-insensitive t)))

(defun test-range-case-variants ()
  ;; F&O 4.0 §6.2 Flags: under i a range is its characters and their
  ;; case-variants, not every character whose fold lies between its bounds'
  ;; folds (QT4 caselessmatch16, `_' against [@-Z]). heddle's own fold;
  ;; each engine, first use and warm
  (dolist (engine '(:auto :native :thompson))
    (loop for (pattern subject expected) in
          `(("[@-Z]" "_" nil) ("[@-Z]" "[" nil) ("[@-Z]" "`" nil) ("[@-Z]" "a" t) ("[@-Z]" "@" t)
            ("[A-Z]" ,(string (code-char #x212A)) t)
            ("[Z-a]" "Z" t) ("[Z-a]" "_" t) ("[Z-a]" "z" t) ("[Z-a]" "A" t) ("[Z-a]" "Y" nil)
            ("[À-Þ]" ,(string (code-char #xD7)) t) ("[À-Þ]" ,(string (code-char #xF7)) nil)
            ("[À-Þ]" "à" t))
          do (check (format nil "range under i, ~(~a~): ~a against ~a" engine subject pattern) expected
                    (matches pattern subject :case-insensitive t :backend engine))
             (check (format nil "range under i, ~(~a~), warm: ~a against ~a" engine subject pattern) expected
                    (warm-match pattern subject :case-insensitive t :backend engine)))))

(defun test-surrogates ()
  "A code point with no character: CCL's CODE-CHAR answers NIL for U+D800 to
   U+DFFF, SBCL's a character. Each place heddle makes a character of a code
   it did not read as one answers on both (plan-1009): a UTF-8 decode of an
   encoded surrogate reads one character, U+FFFD on every implementation
   (decision 2375); a
   search state's key holds NFA ids past #xD7FF; and a state's octet skip
   asks an alphabet interval that begins at U+D800 (\\p{Cs}, \\p{C})."
  ;; 1. the decoders: the octets ED A0 80 (U+D800) between a and b
  (let ((octets (coerce '(97 #xED #xA0 #x80 98) '(simple-array (unsigned-byte 8) (*)))))
    (flet ((ask (cr buffer)
             (handler-case (and (heddle:xpath-regex-match-range-p cr buffer 0 (length buffer)) t)
               (error (e) (princ-to-string e)))))
      (let ((cr (compiled "^a...b$" :backend :thompson)))
        (check "surrogates: an encoded surrogate decodes to three characters, one a maximal subpart, cold, generic, warm, and by the range matcher"
               '(t t t t)
               (list (ask cr octets)
                     (ask cr (make-array 5 :element-type '(unsigned-byte 8) :adjustable t
                                           :initial-contents octets))
                     (progn (heddle:xpath-regex-match-p cr (make-string 2000 :initial-element #\a))
                            (ask cr octets))
                     (handler-case (and (funcall (heddle:xpath-regex-range-matcher cr) octets 0 5) t)
                       (error (e) (princ-to-string e))))))))
  ;; 1b. what it decodes to: U+FFFD on every implementation, as a strict
  ;; UTF-8 decoder reads it, one for each maximal subpart (decision 2375;
  ;; TEST-ILL-FORMED-UTF8 counts them) -- never \p{Cs}, on SBCL either;
  ;; and a 4-octet code past U+10FFFF the same. Anchored and searched, cold
  ;; and warm, by the entry and by the range matcher.
  (dolist (seq '((97 #xED #xA0 #x80 98) (97 #xED #xBF #xBF 98) (97 #xF4 #x90 #x80 #x80 98)))
    (let ((octets (coerce seq '(simple-array (unsigned-byte 8) (*))))
          (fffd (string (code-char #xFFFD))))
      (check (format nil "surrogates: ~{~2,'0x~^ ~} reads U+FFFD, not \\p{Cs}: cold, warm, range matcher" (subseq seq 1 (1- (length seq))))
             '((nil t nil t) (nil t nil t) (nil t nil t))
             (flet ((asks (warm)
                      (loop for pattern in (list "^a\\p{Cs}b$" (format nil "^a~a+b$" fffd) "\\p{Cs}" fffd)
                            collect (handler-case
                                        (let ((cr (compiled pattern :backend :thompson :captures nil)))
                                          (when warm
                                            (heddle:xpath-regex-match-p cr (make-string 2000 :initial-element #\a)))
                                          (and (heddle:xpath-regex-match-range-p cr octets 0 (length octets)) t))
                                      (error (e) (princ-to-string e))))))
               (list (asks nil) (asks t)
                     (loop for pattern in (list "^a\\p{Cs}b$" (format nil "^a~a+b$" fffd) "\\p{Cs}" fffd)
                           collect (handler-case
                                       (let ((cr (compiled pattern :backend :thompson :captures nil)))
                                         (and (funcall (heddle:xpath-regex-range-matcher cr) octets 0 (length octets)) t))
                                     (error (e) (princ-to-string e)))))))))
  ;; 2. a search state's key: one character an NFA id, none of them a surrogate's
  (let ((keys (mapcar (lambda (id) (heddle::%sd-key (vector id) nil :start))
                      '(#xD7FF #xD800 #xDBFF #xDC00 #xDFFF #xE000 #xE7FF #xE800))))
    (check "surrogates: search-state keys for NFA ids about U+D800 are strings, all different"
           '(t 8)
           (list (every #'stringp keys) (length (remove-duplicates keys :test #'string=)))))
  ;; 3. a state's octet skip over an alphabet with a class beginning at U+D800
  (dolist (pattern '("a\\p{Cs}" "a\\p{C}" "[^\\p{Cs}]x"))
    (let ((cr (compiled pattern :backend :thompson :captures nil))
          (text (concatenate 'string (make-string 300 :initial-element #\b) "é中" (make-string 300 :initial-element #\b))))
      (check (format nil "surrogates: ~a's idle state has an octet skip; searched over text past ASCII, as a string and as octets" pattern)
             '(t nil nil)
             (handler-case
                 (progn
                   (heddle:xpath-regex-match-p cr (make-string 2000 :initial-element #\b))
                   (list (let* ((sd (heddle::%search-dfas cr))
                                (state (heddle::%sd-step sd (heddle::%sd-initial sd :start) #\b)))
                           ;; asks each alphabet interval past ASCII, one at U+D800
                           (heddle::octet-skip-p (heddle::%octet-skip-for sd state)))
                         (and (heddle:xpath-regex-match-p cr text) t)
                         (let ((o (%octets text)))
                           (and (heddle:xpath-regex-match-range-p cr o 0 (length o)) t))))
               (error (e) (princ-to-string e)))))))

(defparameter *ill-formed-utf8*
  ;; (octets . what the decoder reads) -- each read as (code width): one
  ;; U+FFFD for each maximal subpart of an ill-formed sequence, the Unicode
  ;; Standard's practice and the WHATWG decoder's (decisions 2375, 2377).
  ;; plan-1010's nine probes first, then the maximal-subpart cases, then
  ;; well-formed sequences at the edges of the table, which read as before.
  '(((#xED #xA0 #x80) (#xFFFD 1) (#xFFFD 1) (#xFFFD 1))   ; surrogate U+D800
    ((#xED #xBF #xBF) (#xFFFD 1) (#xFFFD 1) (#xFFFD 1))   ; surrogate U+DFFF
    ((#xF4 #x90 #x80 #x80) (#xFFFD 1) (#xFFFD 1) (#xFFFD 1) (#xFFFD 1)) ; past U+10FFFF
    ((#xF7 #xBF #xBF #xBF) (#xFFFD 1) (#xFFFD 1) (#xFFFD 1) (#xFFFD 1))
    ((#xC0 #x80) (#xFFFD 1) (#xFFFD 1))                   ; overlong
    ((#xE0 #x80 #x80) (#xFFFD 1) (#xFFFD 1) (#xFFFD 1))   ; overlong
    ((#x80) (#xFFFD 1))                                   ; lone continuation
    ((#xE4 #xB8) (#xFFFD 2))                              ; truncated
    ((#xFF) (#xFFFD 1))
    ((#xE2 #x82 #x41) (#xFFFD 2) (#x41 1))                ; truncated, then A
    ((#xF8 #x88 #x80 #x80 #x80) (#xFFFD 1) (#xFFFD 1) (#xFFFD 1) (#xFFFD 1) (#xFFFD 1))
    ((#xC1 #xBF) (#xFFFD 1) (#xFFFD 1))
    ((#xC2) (#xFFFD 1))
    ((#xE1 #x80 #xC2 #xA9) (#xFFFD 2) (#xA9 2))
    ((#xF1 #x80 #x80 #xE1 #x80 #x80) (#xFFFD 3) (#x1000 3))
    ((#xF0 #x9F #x98) (#xFFFD 3))
    ((#xBF #xBF #xE4 #xB8 #xAD) (#xFFFD 1) (#xFFFD 1) (#x4E2D 3))
    ((#xEF #xBF #xBD) (#xFFFD 3))                         ; U+FFFD itself
    ((#xED #x9F #xBF) (#xD7FF 3))
    ((#xEE #x80 #x80) (#xE000 3))
    ((#xF4 #x8F #xBF #xBF) (#x10FFFF 4))
    ((#xC3 #xA9 #xE4 #xB8 #xAD #xF0 #x9F #x98 #x80) (#xE9 2) (#x4E2D 3) (#x1F600 4))))

(defun test-ill-formed-utf8 ()
  "Ill-formed UTF-8 reads as a strict decoder reads it, one U+FFFD for each
   maximal subpart, on every implementation and by every backend (decisions
   2375, 2377): the same characters at the same octets whether the octets
   are read where they lie or decoded first, cold or warm, from a simple
   octet vector or any other, by the range entry, the scan, the map and the
   range matcher. Each sequence of *ILL-FORMED-UTF8* stands between a and
   b, and again at the range's end, cut off by it."
  (let ((backends (append '(:thompson :native :auto)
                          ;; the :ppcre backend where it is loaded (the fuzz suite)
                          (and (handler-case (progn (compiled "a" :backend :ppcre) t)
                                 (error () nil))
                               '(:ppcre))))
        (fffd (string (code-char #xFFFD))))
    (dolist (entry *ill-formed-utf8*)
      (dolist (tail '((98) ()))
        (let* ((seq (append '(97) (first entry) tail))
               (reads (append '((97 1)) (rest entry) (and tail '((98 1)))))
               (simple (coerce seq '(simple-array (unsigned-byte 8) (*))))
               (other (make-array (length seq) :element-type '(unsigned-byte 8)
                                                :adjustable t :initial-contents seq))
               (len (length seq))
               (text (map 'string (lambda (r) (code-char (first r))) reads))
               (spans (let ((at 0))
                        (loop for (code width) in reads
                              collect (cons at (incf at width)))))
               (fffd-spans (loop for (code) in reads for span in spans
                                 when (= code #xFFFD) collect span))
               (wrong '()))
          (flet ((map-spans (cr buffer)
                   (let ((got '()))
                     (heddle:xpath-regex-map-range (lambda (s e) (push (cons s e) got)) cr buffer 0 len)
                     (nreverse got)))
                 (scan-spans (cr buffer)
                   (let ((from 0) (got '()))
                     (loop (multiple-value-bind (s e) (heddle:xpath-regex-scan-range cr buffer 0 len :from from)
                             (unless s (return (nreverse got)))
                             (push (cons s e) got)
                             (setf from (if (/= s e) e (1+ e)))
                             (when (> from len) (return (nreverse got))))))))
            (unless (string= text (heddle::%utf8-string simple 0 len))
              (push (list :decoder (heddle::%utf8-string simple 0 len)) wrong))
            (dolist (backend backends)
              (dolist (octets '(t nil))
                (let ((heddle:*octet-match-enabled* octets))
                  (let ((dot (compiled "." :backend backend :captures nil))
                        (lit (compiled fffd :backend backend :captures nil))
                        (whole (compiled (concatenate 'string "^" text "$") :backend backend :captures nil)))
                    (dolist (warm '(nil t))
                      (when warm
                        (dolist (cr (list dot lit whole))
                          (heddle:xpath-regex-match-p cr (make-string 2000 :initial-element #\a))))
                      (dolist (buffer (list simple other))
                        (flet ((expect (what want got)
                                 (unless (equalp want got)
                                   (push (list backend octets warm (if (eq buffer simple) :simple :other)
                                               what got)
                                         wrong))))
                          (expect :dot-map spans (map-spans dot buffer))
                          (expect :dot-scan spans (scan-spans dot buffer))
                          (expect :fffd-map fffd-spans (map-spans lit buffer))
                          (expect :whole t (and (heddle:xpath-regex-match-range-p whole buffer 0 len) t))
                          (expect :matcher t (and (funcall (heddle:xpath-regex-range-matcher whole)
                                                           buffer 0 len)
                                                  t))))))))))
          (check (format nil "ill-formed UTF-8: a ~{~2,'0x~^ ~}~:[ (at the end)~; b~] reads ~d character~:p, on every backend (~{~(~a~)~^ ~})"
                         (first entry) tail (length reads) backends)
                 '()
                 (reverse wrong)))))))

(defun test-dfa-state-key ()
  "The DFA intern key (plan-1010): the same set, in any order and with any
   repeats, is the same key; each set its own; and EQUAL tables hash the keys
   in full on every implementation, which a bit-vector key was not on CCL."
  (let ((key #'heddle::%dfa-state-key))
    (check "dfa key: one set, any order, any repeats, one key" t
           (and (equal (funcall key '(3 1 2 1)) (funcall key '(1 2 3)))
                (equal (funcall key '(2 3 1)) (funcall key '(1 2 3)))))
    (check "dfa key: different sets, different keys; ids about U+D800 too" 10
           (length (remove-duplicates
                    (mapcar key '((1) (1 2) (2) () (#xD7FF) (#xD800) (#xDFFF) (#xE000) (#xE800) (#xD800 #xE000)))
                    :test #'equal)))
    (check "dfa key: 4000 one-id keys over 7600 ids hash to (almost) 4000 values" t
           (> (length (remove-duplicates
                       (loop for id from 0 by 2 below 8000 collect (sxhash (funcall key (list id))))))
              3900))))

(defun test-ascii-digits ()
  "The grammar's digits are 0 to 9 (decision 2434): a replacement's `$N'
   (F&O 3.1 §5.6.4: `$' followed by anything but [0-9] is FORX0004), a
   back-reference's `\\N' (`\\' [1-9][0-9]*) and a quantifier's counts
   (XSD Part 2's [0-9]+). Until plan-1052 each read its digits with
   DIGIT-CHAR-P, which takes every Unicode decimal digit: `$٣' was group 3,
   `(a)\\١' was `\\1' and `a{٣}' was three a's. The digits below are
   Arabic-Indic (U+0660 to U+0669), written by code point."
  (flet ((ar (n) (string (code-char (+ #x660 n)))))
    (let ((backends (append '(:native :thompson :auto)
                            ;; the :ppcre backend where it is loaded (the fuzz suite)
                            (and (handler-case (progn (compiled "a" :backend :ppcre) t)
                                   (error () nil))
                                 '(:ppcre))))
          (thirteen "^(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)(k)(l)(m)"))
      (dolist (backend backends)
        (flet ((refused (p) (handler-case (progn (compiled p :backend backend) nil)
                              (error () t))))
          ;; a quantifier's counts, min and max
          (dolist (p (list (concatenate 'string "a{" (ar 3) "}")
                           (concatenate 'string "a{" (ar 3) ",}")
                           (concatenate 'string "a{1," (ar 3) "}")
                           (concatenate 'string "a{1" (ar 3) "}")))
            (check (format nil "ascii digits, ~(~a~): ~a is refused" backend p) t (refused p)))
          ;; the ASCII counts are as they were
          (check (format nil "ascii digits, ~(~a~): a{3}, a{1,3} unchanged" backend)
                 '(t t nil)
                 (handler-case
                     (list (and (heddle:xpath-regex-match-p (compiled "^a{3}$" :backend backend) "aaa") t)
                           (and (heddle:xpath-regex-match-p (compiled "^a{1,3}$" :backend backend) "aa") t)
                           (and (heddle:xpath-regex-match-p (compiled "^a{1,3}$" :backend backend) "aaaa") t))
                   (error (e) (list :refused (princ-to-string e)))))
          ;; a back-reference, where the backend takes one (:thompson
          ;; refuses every back-reference, so a refusal there says nothing)
          (unless (eq backend :thompson)
            ;; `\١' is no escape XPath regex has
            (check (format nil "ascii digits, ~(~a~): (a)\\١ is refused" backend) t
                   (refused (concatenate 'string "(a)\\" (ar 1))))
            ;; a non-ASCII digit never joins `\1': `\1٣' after thirteen
            ;; closed groups is `\1' and then the character ٣
            (check (format nil "ascii digits, ~(~a~): \\1٣ is \\1 then ٣" backend) '(t nil)
                   (handler-case
                       (let ((c (compiled (concatenate 'string thirteen "\\1" (ar 3) "$")
                                          :backend backend)))
                         (list (and (heddle:xpath-regex-match-p
                                     c (concatenate 'string "abcdefghijklma" (ar 3)))
                                    t)
                               (and (heddle:xpath-regex-match-p c "abcdefghijklmm") t)))
                     (error (e) (list :refused (princ-to-string e)))))
            (check (format nil "ascii digits, ~(~a~): (a)\\1 unchanged" backend) t
                   (matches-or-refusal "^(a)\\1$" "aa" :backend backend)))
          ;; a replacement's `$٣' is FORX0004, on the backend's own replace
          (check (format nil "ascii digits, ~(~a~): replacement $٣ is FORX0004" backend) :forx0004
                 (handler-case
                     (heddle:xpath-regex-replace-all (compiled "(b)" :backend backend) "abc"
                                                     (concatenate 'string "$" (ar 3)))
                   (error (e) (if (search "FORX0004" (princ-to-string e)) :forx0004
                                  (list :other (princ-to-string e))))))))
      ;; PARSE-REPLACEMENT-PARTS, which the engine's fn:replace calls itself
      (flet ((parts (r n) (handler-case (heddle:parse-replacement-parts r n)
                            (error (e) (if (search "FORX0004" (princ-to-string e)) :forx0004
                                           (list :other (princ-to-string e)))))))
        (check "ascii digits: parts of $٣" :forx0004 (parts (concatenate 'string "$" (ar 3)) 3))
        (check "ascii digits: parts of $1٣ with 13 groups" (list 1 (ar 3))
               (parts (concatenate 'string "$1" (ar 3)) 13))
        (check "ascii digits: parts of $13 with 13 groups, unchanged" '(13) (parts "$13" 13))
        (check "ascii digits: parts of $13 with 1 group, unchanged" '(1 "3") (parts "$13" 1))))))

;;; :SLOTS-OF names a class whose slot names must be the pattern's group
;;; names: a structure (one with an :include, as the engine's xs:date is),
;;; a standard class, and one of each whose slots are not the names.

(defstruct slots-of-base year)

(defstruct (slots-of-date (:include slots-of-base)) month day)

(defstruct slots-of-short year month)

(defclass slots-of-standard () ((year) (month) (day)))

(defclass slots-of-standard-short () ((year) (month)))

(defun test-slots-of ()
  "WITH-RANGE-CAPTURES :SLOTS-OF reads a class's slot names through the MOP
   when it expands (docs/regex-engine-scope.md N10). A structure class is
   finalized when it is defined, and Clozure CL has no FINALIZE-INHERITANCE
   method for one: until plan-1069 the check called it on every class, so
   on CCL a structure (the engine's xs:date) could not be named at all. A
   standard class is finalized by the check where it is not yet (SBCL
   finalizes one at its first instance; this one has none)."
  (let ((pattern '(:sequence :modeless-start-anchor
                   (:named-register year (:greedy-repetition 4 4 :digit-class)) #\-
                   (:named-register month (:greedy-repetition 2 2 :digit-class)) #\-
                   (:named-register day (:greedy-repetition 2 2 :digit-class))
                   :modeless-end-anchor-no-newline)))
    (flet ((form (class)
             `(heddle:with-range-captures ((year :required) (month :required) (day :required))
                  (',pattern octets 0 (length octets) :slots-of ,class)
                (list year month day)))
           (outcome (thunk)
             (handler-case (funcall thunk)
               (heddle:capture-binding-error () :binding-error)
               (error (e) (list (type-of e) (princ-to-string e))))))
      (dolist (class '(slots-of-date slots-of-standard))
        (check (format nil "slots-of ~(~a~): expands" class) :expanded
               (outcome (lambda () (macroexpand-1 (form class)) :expanded)))
        (check (format nil "slots-of ~(~a~): byte extents" class) '((0 . 4) (5 . 7) (8 . 10))
               (outcome (lambda ()
                          (funcall (compile nil `(lambda (octets) ,(form class)))
                                   (%octets "2026-12-12"))))))
      (dolist (class '(slots-of-short slots-of-standard-short slots-of-no-such-class))
        (check (format nil "slots-of ~(~a~): refused" class) :binding-error
               (outcome (lambda () (macroexpand-1 (form class)) :expanded)))))))

;;; A key-weak table made on Clozure CL turns its ephemeral collector off
;;; (src/host/ccl.lisp %EPHEMERAL-GC-OFF): CCL 1.14 x86-64 corrupts such a
;;; table when another thread's allocation runs that collector while it is
;;; written. On SBCL HOST:MAKE-HASH-TABLE* is MAKE-HASH-TABLE, unchanged.

(defun test-weak-key-table-collector ()
  "The first key-weak table made on CCL turns the ephemeral collector off,
   unless the running kernel carries master's fix (host::%KERNEL-WEAK-FIX-P);
   no other table does. On SBCL the macro expands to MAKE-HASH-TABLE as
   written. Decision 2476."
  (check "weak-key table: the table is key-weak" :key
         (let ((table (host:make-hash-table* :test 'eq :weakness :key :synchronized t)))
           #+ccl (ccl:hash-table-weak-p table)
           #-ccl (sb-ext:hash-table-weakness table)))
  #+ccl
  (let ((was (ccl:egc-enabled-p)))
    (unwind-protect
         (progn
           (check "weak-key table: off once heddle has loaded, unless the kernel has the fix"
                  (host::%kernel-weak-fix-p) was)
           (ccl:egc t)
           (host:make-hash-table* :test 'equal :synchronized t)
           (host:make-hash-table* :test 'eq :weakness :value)
           (check "weak-key table: a strong or value-weak table leaves the collector on" t
                  (ccl:egc-enabled-p))
           (host:make-hash-table* :test 'eq :weakness :key)
           (check "weak-key table: a key-weak table turns the collector off, unless the kernel has the fix"
                  (host::%kernel-weak-fix-p) (ccl:egc-enabled-p))
           (check "weak-key table: *kernel-weak-fix* NIL turns it off, T leaves it on"
                  '(nil t)
                  (list (progn (ccl:egc t)
                               (let ((host::*kernel-weak-fix* nil))
                                 (host:make-hash-table* :test 'eq :weakness :key))
                               (ccl:egc-enabled-p))
                        (progn (ccl:egc t)
                               (let ((host::*kernel-weak-fix* t))
                                 (host:make-hash-table* :test 'eq :weakness :key))
                               (ccl:egc-enabled-p)))))
      (ccl:egc was)))
  #-ccl
  (check "weak-key table: SBCL's expansion is MAKE-HASH-TABLE as written"
         '(make-hash-table :test 'eq :weakness :key :synchronized t)
         (macroexpand-1 '(host:make-hash-table* :test 'eq :weakness :key :synchronized t))))

(defun run ()
  (let ((*pass* 0) (*fail* 0))
    (test-core)
    (test-dialect)
    (test-property-names)
    (test-regex40-syntax)
    (test-regex40-word-boundary)
    (test-regex40-lookaround)
    (test-regex40-trailing-lookahead)
    (test-routing)
    (test-delegation)
    (test-engines-agree)
    (test-tagged-wide)
    (test-literal-trie)
    (test-literal-prefilter)
    (test-onepass)
    (test-nested-repeats)
    (test-search-dfa)
    (test-bounded)
    (test-class-tests)
    (test-step-limit)
    (test-anchored-precondition)
    (test-distinct-branches)
    (test-backref-unset)
    (test-backref-iteration)
    (test-alphabet)
    (test-warm-up)
    (test-zero-allocation)
    (test-context-dfa)
    (test-allocation-guards)
    (test-range-entry)
    (test-fold-provider)
    (test-range-case-variants)
    (test-onepass-context)
    (test-line-start-run)
    (test-idle-skip)
    (test-class-table)
    (test-generalized-flags)
    (test-class-run)
    (test-tableless-names)
    (test-onepass-in-place)
    (test-pf-probe)
    (test-reverse-inner)
    (test-literal-groups)
    (test-brief-printers)
    (test-find-char)
    (test-class-ranges)
    (test-replace-in-place)
    (test-dfa-vec)
    (test-onepass-vec)
    (test-onepass-context-walk)
    (test-newline-only)
    (test-literal-set)
    (test-alphabet-low)
    (test-octet-match)
    (test-octet-set)
    (test-neon-load)
    (test-x86-load)
    (test-reads-octets-p)
    (test-range-matcher)
    (test-octet-skip)
    (test-prefilter-scan)
    (test-string-skip)
    (test-skip-page)
    (test-tracked)
    (test-tracked-search)
    (test-reverse-other)
    (test-reverse-class)
    (test-literal-reading-budget)
    (test-scan-range)
    (test-counted-repeats)
    (test-extra-radix)
    (test-surrogates)
    (test-ill-formed-utf8)
    (test-dfa-state-key)
    (test-ascii-digits)
    (test-slots-of)
    (test-weak-key-table-collector)
    (format t "~&heddle: ~d passed, ~d failed~%" *pass* *fail*)
    (zerop *fail*)))

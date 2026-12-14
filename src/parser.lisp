;;;; parser.lisp — Recursive descent parser for XPath regex patterns.
;;;;
;;;; Produces an AST from a regex pattern string. Single pass, no backtracking.
;;;; Handles XPath-specific features: \i \c \p{IsBlock} char class subtraction.

(in-package #:heddle)

;;; ===================================================================
;;; Parser state
;;; ===================================================================

;;; ===================================================================
;;; Dialect tiers
;;; ===================================================================
;;;
;;; XPath's regex grammar GREW. The suite states where, by shipping the
;;; same 979 patterns twice — once for XSLT 2.0, once for 3.0 — and
;;; disagreeing about exactly 38 of them. Measured, not assumed:
;;;
;;;   patterns in both twins        979
;;;   validity disagreements         38    all of them `(?:…)`
;;;
;;; So the tier is real but its content is ONE feature today. Declared
;;; as a table anyway, because the alternative is a version test buried
;;; at the seam that enforces it, where nothing can enumerate it.
;;;
;;; THE DEFAULT IS THE MAXIMUM. A restricted tier exists to be asked
;;; for — by a conformance harness reading a test-set's declared spec,
;;; or by a processor deliberately configured down. It is never
;;; inferred from a stylesheet's @version: XSLT 3.0 puts only version
;;; 1.0 into backwards-compatible mode, so a 3.0 processor running a
;;; version="2.0" stylesheet still has 3.0 syntax available.

(defparameter +regex-dialect-features+
  '((:non-capturing-groups :since :xpath-3.0 :syntax "(?:…)")
    ;; F&O 4.0 §6.1 (editor's draft of 2026-09-15). Each is FORX0002 in
    ;; 3.1, and QT3 and the XSLT 2.0 / 3.0 twin sets pin that; QT4 has 214
    ;; cases that use them and xslt40-test 52 (counted 2026-10-12).
    (:named-groups :since :xpath-4.0 :syntax "(?<name>…)")
    (:named-backreferences :since :xpath-4.0 :syntax "\\k<name>")
    (:hash-escape :since :xpath-4.0 :syntax "\\#")
    (:comments :since :xpath-4.0 :syntax "#…# under the c flag")
    (:word-boundaries :since :xpath-4.0 :syntax "\\b \\B")
    (:lookaround :since :xpath-4.0 :syntax "(?=…) (?!…) (?<=…) (?<!…)"))
  "Regex constructs that do not exist at every spec level.

   Each row is (FEATURE :since VERSION :syntax TEXT). A tier admits a
   feature when the tier is at or above its :since. Add a row only with
   a measurement showing the spec levels disagree — the first row is
   backed by 38 test-cases, the 4.0 rows by the counts beside them.

   4.0 also TAKES SOMETHING AWAY, which no row here can say: an assertion
   may no longer be followed by a quantifier (`alp^?ha`, `alpha$+`). That
   is asked by DIALECT-AT-LEAST-P where a piece is parsed.")

(defparameter +regex-dialect-order+ '(:xpath-2.0 :xpath-3.0 :xpath-4.0 :maximal)
  "Tiers, lowest first. :maximal admits everything implemented, and is
   :xpath-4.0 wherever 4.0 refuses what 3.1 took.")

(defvar *regex-dialect* :maximal
  "Which tier to parse under. THE DEFAULT IS THE MAXIMUM — restricting
   is opt-in, so nothing loses a feature by accident.")

(defun dialect-allows-p (feature)
  "Does *REGEX-DIALECT* admit FEATURE? :maximal, the default, admits all,
   and is asked first: the parser asks at every parenthesis and escape, and
   the table's rows are for a dialect that was asked for."
  (or (eq *regex-dialect* :maximal)
      (let* ((row (assoc feature +regex-dialect-features+))
             (since (getf (cdr row) :since)))
        (or (null row)
            (>= (or (position *regex-dialect* +regex-dialect-order+) 0)
                (or (position since +regex-dialect-order+) 0))))))

(defun dialect-at-least-p (tier)
  "Is *REGEX-DIALECT* at or above TIER? For what a later spec level
   refuses that an earlier one took, which DIALECT-ALLOWS-P's table of
   additions cannot say. :maximal is above every tier."
  (>= (or (position *regex-dialect* +regex-dialect-order+) 0)
      (or (position tier +regex-dialect-order+) 0)))

(defstruct parse-state
  "Parser state: string, position, group counter."
  (string "" :type string)
  (pos 0 :type fixnum)
  (len 0 :type fixnum)
  (group-count 0 :type fixnum)
  ;; Indices of groups whose closing paren has been consumed. A
  ;; backreference is only legal to a group that is already CLOSED —
  ;; forward references (`\1(abc)`) and self-references (`(a\1?)`) are
  ;; both FORX0002. Tracking the count alone cannot express this.
  (closed-groups '() :type list)
  ;; (name . index) of each named group opened so far (F&O 4.0 §6.1.5):
  ;; a name may be used once, and `\k<name>` is the back-reference to its
  ;; number.
  (group-names '() :type list)
  ;; Whether the atom PARSE-ATOM last read is an assertion, which 4.0 lets
  ;; no quantifier follow; and whether a lookbehind's body is being read,
  ;; which may hold no parenthesis.
  (assertion-p nil)
  (in-lookbehind nil)
  ;; Whether the pattern has a look-around anywhere: PARSE-REGEX hands it
  ;; back, so that the routing need not walk the tree to find out (two
  ;; walks a compile were 0.3 us of a date pattern's 4.8, 2026-10-13).
  (lookaround-p nil)
  (case-insensitive nil :type boolean))

(defun ps-error (ps format &rest args)
  "Signal a pattern error. FN:COMPILE-PATTERN turns any plain error out
   of here into err:FORX0002 — the one place that owns that code — so
   these messages stay diagnostic and carry no spec code themselves."
  (error "XPath regex at position ~D: ~?" (parse-state-pos ps) format args))

(defun ps-peek (ps)
  "Peek at current character, or NIL at end."
  (when (< (parse-state-pos ps) (parse-state-len ps))
    (char (parse-state-string ps) (parse-state-pos ps))))

(defun ps-advance (ps)
  "Consume and return current character."
  (let ((ch (ps-peek ps)))
    (when ch (incf (parse-state-pos ps)))
    ch))

(defun ps-expect (ps char)
  "Consume expected character or signal error."
  (let ((ch (ps-advance ps)))
    (unless (and ch (char= ch char))
      (error "XPath regex: expected '~C' at position ~D" char (parse-state-pos ps)))))

(defun ps-at-end (ps)
  (>= (parse-state-pos ps) (parse-state-len ps)))

;;; ===================================================================
;;; Pre-processing: x-flag whitespace/comment stripping
;;; ===================================================================

(defun strip-extended-whitespace (pattern)
  "Strip unescaped whitespace for the x (extended) flag — outside a
   character class only, and NOTHING ELSE: F&O 3.1 §5.6.2 removes
   \"whitespace characters (#x9, #xA, #xD and #x20) … with one exception:
   whitespace characters within character class expressions\". There are
   no `#' comments in XPath's x mode; this stripped `#…' to the end of the
   line until 2026-09-24, so matches('ab', 'a#b', 'x') was true on the
   native and thompson backends (SaxonJ-HE 13.0: false). PCRE2's
   translator, which has no comments, hid it wherever PCRE2 answered."
  (with-output-to-string (out)
    (let ((i 0) (len (length pattern)) (in-class nil))
      (loop while (< i len)
            for ch = (char pattern i)
            do (cond
                 ;; Escaped char — keep the pair, EXCEPT when the
                 ;; escaped character is whitespace. In x mode
                 ;; whitespace is removed before the pattern is parsed
                 ;; (F&O §5.6.1), and XPath has no `\ ` escape for it
                 ;; to have been, so `hello\ sworld` is `hello\sworld`
                 ;; — backslash binding to the `s` across the removed
                 ;; space. Keeping the pair made it a literal space and
                 ;; the match silently failed.
                 ((and (char= ch #\\) (< (1+ i) len)
                       (not (member (char pattern (1+ i))
                                    '(#\Space #\Tab #\Newline #\Return))))
                  (write-char ch out)
                  (write-char (char pattern (1+ i)) out)
                  (incf i 2))
                 ((and (char= ch #\\) (< (1+ i) len) (not in-class))
                  (write-char ch out)
                  (incf i 2))   ; keep the backslash, drop the space
                 ;; Character class — don't strip inside
                 ((and (char= ch #\[) (not in-class))
                  (setf in-class t) (write-char ch out) (incf i))
                 ((and (char= ch #\]) in-class)
                  (setf in-class nil) (write-char ch out) (incf i))
                 ;; Whitespace outside class — skip
                 ((and (not in-class) (member ch '(#\Space #\Tab #\Newline #\Return)))
                  (incf i))
                 (t (write-char ch out) (incf i)))))))

(defun strip-regex-comments (pattern)
  "PATTERN with its comments removed, for the c flag (F&O 4.0 §6.1.1): \"A
   comment starts with a # character that is not escaped with an
   immediately preceding backslash, and that is not contained in a
   CharClassExpr … It ends with the following # character, or with the end
   of the string\". Both # go with it.

   An escape is read as a pair, so the # of `\\\\#` begins a comment (its
   backslash is the second of an escaped backslash) and the # of `\\#`
   does not. A class is followed through its subtraction, `[a-z-[#]]`: its
   # are members. Refused below 4.0, where there is no such flag."
  (unless (dialect-allows-p :comments)
    (error "XPath regex: the c flag requires XPath 4.0; dialect is ~S" *regex-dialect*))
  (with-output-to-string (out)
    (let ((i 0) (len (length pattern)) (depth 0))
      (declare (type fixnum i len depth))
      (loop while (< i len)
            for ch = (char pattern i)
            do (cond
                 ((and (char= ch #\\) (< (1+ i) len))
                  (write-char ch out)
                  (write-char (char pattern (1+ i)) out)
                  (incf i 2))
                 ((char= ch #\[)
                  (incf depth) (write-char ch out) (incf i))
                 ((and (char= ch #\]) (plusp depth))
                  (decf depth) (write-char ch out) (incf i))
                 ((and (char= ch #\#) (zerop depth))
                  (let ((close (position #\# pattern :start (1+ i))))
                    (setf i (if close (1+ close) len))))
                 (t (write-char ch out) (incf i)))))))

;;; ===================================================================
;;; Main parser entry
;;; ===================================================================

(defun parse-regex (pattern &key case-insensitive single-line extended quote comments)
  "Parse an XPath regex pattern string into an AST.
   Returns (values ast group-count group-names lookaround-p): GROUP-NAMES
   an alist of (name . group-number) for the pattern's named groups, 4.0's,
   and LOOKAROUND-P whether it has a look-around anywhere.

   The grammar applies \"after removal of whitespace and comments if
   enabled by the x and c flags respectively\" (F&O 4.0 §6.1.3): comments
   first, since a comment may hold white space and a # is no white space."
  ;; q flag: entire pattern is literal, and c \"has no effect\" with it
  (when quote
    (return-from parse-regex
      (values (make-rx-sequence
                :children (map 'list (lambda (c) (make-rx-literal :char c)) pattern))
              0
              '())))
  ;; c flag: strip comments
  (when comments
    (setf pattern (strip-regex-comments pattern)))
  ;; x flag: strip whitespace
  (when extended
    (setf pattern (strip-extended-whitespace pattern)))
  (let ((ps (make-parse-state
              :string pattern
              :pos 0
              :len (length pattern)
              :case-insensitive case-insensitive)))
    (let ((ast (parse-alternation ps)))
      (unless (ps-at-end ps)
        (error "XPath regex: unexpected '~C' at position ~D"
               (ps-peek ps) (parse-state-pos ps)))
      (values ast (parse-state-group-count ps)
              (reverse (parse-state-group-names ps))
              (parse-state-lookaround-p ps)))))

;;; ===================================================================
;;; Grammar rules
;;; ===================================================================

(defun parse-alternation (ps)
  "Parse: branch ('|' branch)*"
  (let ((first (parse-branch ps))
        (branches nil))
    (loop while (and (not (ps-at-end ps)) (char= (ps-peek ps) #\|))
          do (ps-advance ps)  ; skip |
             (push (parse-branch ps) branches))
    (if branches
        (make-rx-alternation :branches (cons first (nreverse branches)))
        first)))

(defun parse-branch (ps)
  "Parse: piece*"
  (let ((pieces nil))
    (loop while (and (not (ps-at-end ps))
                     (not (char= (ps-peek ps) #\|))
                     (not (char= (ps-peek ps) #\))))
          do (push (parse-piece ps) pieces))
    (cond ((null pieces) (make-rx-empty))
          ((null (cdr pieces)) (car pieces))
          (t (make-rx-sequence :children (nreverse pieces))))))

(defun parse-piece (ps)
  "Parse: atom quantifier?

   In 4.0 a piece is `(atom quantifier?) | assertion`, and \"an assertion
   must not be followed by a quantifier\" (F&O 4.0 §6.1.8): `alp^?ha`,
   `^{2}alpha` and `alpha$+`, which 3.1 took, are refused from 4.0 up, as
   are `\\b?` and `(?=a)*`."
  (let ((atom (parse-atom ps)))
    (if (and (not (ps-at-end ps))
             (member (ps-peek ps) '(#\* #\+ #\? #\{) :test #'char=))
        (progn
          (when (and (parse-state-assertion-p ps) (dialect-at-least-p :xpath-4.0))
            (ps-error ps "an assertion cannot be followed by a quantifier in XPath 4.0"))
          (parse-quantifier ps atom))
        atom)))

(defun parse-group-name (ps)
  "Parse `name>` after `(?<` or `\\k<`, and return the name, a string:
   groupName ::= [A-Za-z][A-Za-z0-9]* (F&O 4.0 §6.1.3). \"A regular
   expression that uses a name that does not conform to the groupName
   production … is invalid\": `(?<first_name>…)`, with its underscore, is."
  (let ((name (with-output-to-string (s)
                (loop for c = (ps-peek ps)
                      until (or (null c) (char= c #\>))
                      do (write-char (ps-advance ps) s)))))
    (ps-expect ps #\>)
    (unless (and (plusp (length name))
                 (let ((c (char name 0))) (or (char<= #\a c #\z) (char<= #\A c #\Z)))
                 (every (lambda (c) (or (char<= #\a c #\z) (char<= #\A c #\Z) (char<= #\0 c #\9)))
                        name))
      (ps-error ps "~s is not a group name: a letter, then letters and digits" name))
    name))

(defparameter +lookaround-openings+
  '(("?=" nil nil) ("?!" nil t) ("?<=" t nil) ("?<!" t t)
    ("*positive_lookahead:" nil nil) ("*negative_lookahead:" nil t)
    ("*positive_lookbehind:" t nil) ("*negative_lookbehind:" t t))
  "What may follow a `(` to open a look-around, with whether it looks
   BEHIND and whether it is NEGATED (F&O 4.0 §6.1.3: positiveLookahead ::=
   '(?=' regExp ')' | '(*positive_lookahead:' regExp ')', and likewise the
   other three).")

(defun %lookaround-opening (ps &optional consume)
  "Whether a look-around opens at PS, just past a `(`: true, or with CONSUME
   (values behind-p negated-p) and the opening read. Every group's
   parenthesis asks, so what most are answers first: no `?` or `*` next."
  (let ((string (parse-state-string ps)) (pos (parse-state-pos ps)))
    (when (and (< pos (parse-state-len ps))
               (member (char string pos) '(#\? #\*)))
      (loop for (text behind negated) in +lookaround-openings+
            for end = (+ pos (length text))
            do (when (and (<= end (parse-state-len ps))
                          (string= text string :start2 pos :end2 end))
                 (when consume (setf (parse-state-pos ps) end))
                 (return (if consume (values behind negated) t)))))))

(defun parse-lookaround (ps behind negated)
  "Parse a look-around's body and its `)`, the opening read.

   A lookahead takes any regExp, groups among them, numbered as anywhere.
   A lookbehind takes simpleRegExp ::= simplePiece ('|' simplePiece)*,
   simplePiece ::= (NormalChar | charClass)*: \"each alternative must be
   fixed-length, consisting only of … constructs, each of which matches a
   single character\" (F&O 4.0 §6.1.8.5). So no quantifier, anchor,
   back-reference or parenthesis in one; the last is refused where the
   parenthesis is read (%PARSE-ATOM), the rest here."
  (let ((body (let ((outer (parse-state-in-lookbehind ps)))
                (setf (parse-state-in-lookbehind ps) (or outer behind))
                (prog1 (parse-alternation ps)
                  (setf (parse-state-in-lookbehind ps) outer)))))
    (ps-expect ps #\))
    (setf (parse-state-lookaround-p ps) t)
    (when behind
      (labels ((single-p (node)
                 (typep node '(or rx-literal rx-dot rx-char-class rx-property
                               rx-xml-class rx-shorthand)))
               (simple-p (branch)
                 (typecase branch
                   (rx-empty t)
                   (rx-sequence (every #'single-p (rx-sequence-children branch)))
                   (t (single-p branch)))))
        (unless (every #'simple-p (if (rx-alternation-p body)
                                      (rx-alternation-branches body)
                                      (list body)))
          (ps-error ps "a lookbehind holds only single characters and classes, in alternatives"))))
    (make-rx-lookaround :body body :behind-p behind :negated-p negated)))

(defun %parse-atom (ps)
  "Parse: char | '.' | '^' | '$' | escape | char-class | '(' regex ')'
   (PARSE-ATOM, which also notes whether what it read is an assertion)."
  (let ((ch (ps-peek ps)))
    (cond
      ((null ch) (error "XPath regex: unexpected end of pattern"))
      ((char= ch #\.)
       (ps-advance ps)
       (make-rx-dot :single-line-p nil))  ; caller sets single-line from flags
      ((char= ch #\^)
       (ps-advance ps)
       (make-rx-anchor :kind :start))
      ((char= ch #\$)
       (ps-advance ps)
       (make-rx-anchor :kind :end))
      ((char= ch #\\)
       (parse-escape ps))
      ((char= ch #\[)
       (parse-char-class ps))
      ((char= ch #\()
       (ps-advance ps)  ; skip (
       ;; "Parenthesized expressions cannot appear within lookbehind
       ;; assertions" (F&O 4.0 §6.1.8.5), capturing or not
       (when (parse-state-in-lookbehind ps)
         (ps-error ps "a lookbehind cannot hold a parenthesized expression"))
       (cond
         ;; The four look-arounds, 4.0's (F&O 4.0 §6.1.8.3 to 6), in their
         ;; short spelling and their long: `(?=`, `(?!`, `(?<=`, `(?<!`,
         ;; and `(*positive_lookahead:` and its three fellows.
         ((and (dialect-allows-p :lookaround) (%lookaround-opening ps))
          (multiple-value-bind (behind negated) (%lookaround-opening ps t)
            (parse-lookaround ps behind negated)))
         ;; `(?:` — non-capturing group, the ONLY (?…) form XPath has
         ;; (F&O §5.6.1). Perl's (?i:…) (?=…) (?#…) and friends are
         ;; all FORX0002 here: `(?r:foo)`, `(?c:foo)`, `(?+i:foo)`.
         ;; Structurally a non-capturing group IS its body — the AST is
         ;; already a tree, so grouping needs no node, and rx-group's
         ;; index is an NFA capture marker that must stay a fixnum.
         ;; `(?<name>` — a named capturing group, 4.0's (F&O 4.0 §6.1.5):
         ;; "a capturing subexpression, … numbered in the same way as any
         ;; other". `(?<=` and `(?<!` are not names: they fall through.
         ((and (eql (ps-peek ps) #\?)
               (< (+ 2 (parse-state-pos ps)) (parse-state-len ps))
               (char= (char (parse-state-string ps) (1+ (parse-state-pos ps))) #\<)
               (not (member (char (parse-state-string ps) (+ 2 (parse-state-pos ps)))
                            '(#\= #\!)))
               (dialect-allows-p :named-groups))
          (ps-advance ps) (ps-advance ps)   ; skip ?<
          (let ((name (parse-group-name ps)))
            (when (assoc name (parse-state-group-names ps) :test #'string=)
              (ps-error ps "the name ~a is used for more than one group" name))
            (incf (parse-state-group-count ps))
            (let ((idx (parse-state-group-count ps)))
              (push (cons name idx) (parse-state-group-names ps))
              (let ((body (parse-alternation ps)))
                (ps-expect ps #\))
                (push idx (parse-state-closed-groups ps))
                (make-rx-group :index idx :body body :name name)))))
         ((eql (ps-peek ps) #\?)
          (ps-advance ps)
          (unless (eql (ps-peek ps) #\:)
            (ps-error ps "'(?~@[~C~]' is not a valid group; XPath has only (?:"
                      (ps-peek ps)))
          (unless (dialect-allows-p :non-capturing-groups)
            (ps-error ps "(?:…) requires XPath 3.0; dialect is ~S" *regex-dialect*))
          (ps-advance ps)
          (let ((body (parse-alternation ps)))
            (ps-expect ps #\))
            body))
         (t
          (incf (parse-state-group-count ps))
          (let* ((idx (parse-state-group-count ps))
                 (body (parse-alternation ps)))
            (ps-expect ps #\))
            (push idx (parse-state-closed-groups ps))
            (make-rx-group :index idx :body body)))))
      ;; Metacharacters that shouldn't appear as atoms
      ((member ch '(#\) #\| #\{ #\} #\] #\* #\+ #\?) :test #'char=)
       (ps-error ps "unexpected '~C'" ch))
      (t
       (ps-advance ps)
       (make-rx-literal :char ch)))))

(defun parse-atom (ps)
  "Parse an atom or an assertion (%PARSE-ATOM), and note in PS which it
   was: 4.0's piece is `(atom quantifier?) | assertion`, and PARSE-PIECE
   must know. An assertion is an anchor, a `\\b` or `\\B`, or a look-around,
   read as itself: `(?:^)` is an atom, though the node it leaves is the
   bare anchor (a non-capturing group being its body)."
  (let* ((start (parse-state-pos ps))
         (node (%parse-atom ps)))
    (setf (parse-state-assertion-p ps)
          (and (or (rx-anchor-p node) (rx-lookaround-p node))
               (not (let ((end (+ start 3)))
                      (and (<= end (parse-state-len ps))
                           (string= "(?:" (parse-state-string ps) :start2 start :end2 end))))))
    node))

;;; ===================================================================
;;; Escape sequences
;;; ===================================================================

(defparameter +single-char-escapes+
  '(#\n #\r #\t #\\ #\| #\. #\? #\* #\+ #\( #\) #\{ #\} #\- #\[ #\] #\^ #\$)
  "The COMPLETE set of \\c escapes XPath regex has: XSD Part 2 Appendix
   F SingleCharEsc, plus \\$ because $ is a metacharacter here (F&O
   §5.6.1).

   A whitelist, not a blacklist, and that is the whole point. The old
   parser's fallback treated ANY unrecognised \\c as the literal c, so
   `\\u0041` silently became a literal `u` followed by `0041` and
   matched something. Perl escapes XPath does not have — \\u \\x \\o,
   the anchors \\A \\Z \\z, the word boundaries \\b \\B — all have to be
   refused, and a whitelist refuses the ones nobody thought of too.")

(defun single-char-escape-p (ch)
  "Is `\\CH` a single-character escape under *REGEX-DIALECT*? The 3.1
   whitelist, and from 4.0 the #: \"Whether or not the c flag is present,
   the production for SingleCharEsc allows the # character to be escaped\"
   (F&O 4.0 §6.1.1)."
  (or (member ch +single-char-escapes+ :test #'char=)
      (and (char= ch #\#) (dialect-allows-p :hash-escape))))

(defun validate-property-name (ps name)
  "NAME must be a Unicode category or block that actually exists.

   Validated by BUILDING THE MATCHER'S OWN PREDICATE and running it,
   not by consulting a list kept alongside it. That makes acceptance
   and execution the same decision by construction: anything this
   admits, CHAR-PROPERTY-TEST can evaluate, and anything it cannot
   evaluate is refused here.

   The first draft called cl-unicode directly and rejected 183 valid
   patterns, because `\\p{IsBasicLatin}` is not a cl-unicode property
   name — CHAR-IN-BLOCK-P strips the `Is` prefix first. A validator
   written beside the matcher instead of through it disagreed with it
   immediately.

   So `\\p{Is}` (nothing left after the prefix), `\\p{IsaA0-a9}` and
   `\\p{klsak}` are refused because Unicode has no such property."
  (handler-case (funcall (char-property-test name nil) #\a)
    (error () (ps-error ps "no such Unicode property ~s" name)))
  name)

(defun parse-property-escape (ps negated)
  "Parse `{NAME}' after \\p or \\P — inside a class or out, one reader.

   NAME is IsCategory or IsBlock ('Is' [a-zA-Z0-9#x2D]+, XSD 1.1 Part
   2's block escapes), so nothing outside ASCII letters, digits and
   hyphens: no white space. Both readers stripped spaces until 2026-10-09, so
   `\\p{ IsBasicLatin}' was `\\p{IsBasicLatin}' (QT3 K2-MatchesFunc-7:
   FORX0002). Under the x flag the space outside a class is already gone
   before this runs; inside a class it is kept, and refused here."
  (ps-expect ps #\{)
  (let ((name (with-output-to-string (s)
                (loop for c = (ps-peek ps)
                      until (or (null c) (char= c #\}))
                      do (write-char (ps-advance ps) s)))))
    (ps-expect ps #\})
    (unless (every (lambda (c)
                     (or (char<= #\a c #\z) (char<= #\A c #\Z)
                         (char<= #\0 c #\9) (char= c #\-)))
                   name)
      (ps-error ps "~s is not a category or block name" name))
    (validate-property-name ps name)
    (make-rx-property :name name :negated-p negated)))

(defun ascii-digit-value (ch)
  "CH's value when it is one of the digits 0 to 9, else NIL — never a digit
   of another script. The grammar's digits are [0-9]: a back-reference's
   `\\' [1-9][0-9]* (F&O 3.1 §5.6.1), a quantifier's counts (XSD Part 2's
   [0-9]+), and a replacement's `$N' (F&O 3.1 §5.6.4: `$' followed by
   anything else is FORX0004). DIGIT-CHAR-P takes every Unicode decimal
   digit, so until plan-1052 `(a)\\١' was `\\1', `a{٣}' was three a's and
   `$٣' named group 3 (decision 2434)."
  (and ch (char<= #\0 ch #\9) (- (char-code ch) (char-code #\0))))

(defun parse-escape (ps)
  "Parse \\ followed by escape sequence."
  (ps-advance ps)  ; skip backslash
  (let ((ch (ps-advance ps)))
    (unless ch (ps-error ps "pattern ends with a backslash"))
    (case ch
      ;; Character escapes
      (#\n (make-rx-literal :char #\Newline))
      (#\r (make-rx-literal :char #\Return))
      (#\t (make-rx-literal :char #\Tab))
      ;; Shorthand classes
      ((#\d #\D) (make-rx-shorthand :kind :d :negated-p (char= ch #\D)))
      ((#\s #\S) (make-rx-shorthand :kind :s :negated-p (char= ch #\S)))
      ((#\w #\W) (make-rx-shorthand :kind :w :negated-p (char= ch #\W)))
      ;; XML character classes
      ((#\i #\I) (make-rx-xml-class :kind :i :negated-p (char= ch #\I)))
      ((#\c #\C) (make-rx-xml-class :kind :c :negated-p (char= ch #\C)))
      ;; Unicode properties
      ((#\p #\P) (parse-property-escape ps (char= ch #\P)))
      ;; Backreference (digit)
      (t
       (cond
         ((ascii-digit-value ch)
          ;; Two questions, asked in this order (F&O 3.1 §5.6.1.4):
          ;;
          ;; 1. HOW MANY DIGITS. Further digits join the reference "if
          ;;    and only if … the back-reference is preceded by the
          ;;    opening parenthesis of the NNth capturing left
          ;;    parenthesis" — group NN has OPENED, closed or not. `\176`
          ;;    with two groups is backreference 1 then the literals
          ;;    "76", because no group 17 has opened.
          ;;
          ;; 2. IS IT VALID. It is invalid if it "refers to a capturing
          ;;    sub-expression that does not exist or whose closing right
          ;;    parenthesis occurs after the back-reference" — group NN
          ;;    must be CLOSED. That one check refuses forward references
          ;;    (`\1(abc)`), self-references (`(a\1?)`), and every octal
          ;;    escape (XPath regex has no `\077`; it is "no group 7").
          ;;
          ;; Until 2026-10-09 the digit run asked question 2 instead of
          ;; question 1, so `(a)…(j)(k\11)` stopped at the closed group 1
          ;; and read `\1` then "1" — valid — where the spec reads `\11`
          ;; and refuses it (QT3 fn-matches-37/38, fn-matchesErr-5).
          ;; Its digits are 0 to 9 (ASCII-DIGIT-VALUE): `\١' is no escape,
          ;; and `\1٣' is `\1' then "٣".
          (let ((idx (ascii-digit-value ch)))
            (loop while (and (not (ps-at-end ps)) (ascii-digit-value (ps-peek ps)))
                  for wider = (+ (* 10 idx) (ascii-digit-value (ps-peek ps)))
                  while (<= wider (parse-state-group-count ps))
                  do (setf idx wider) (ps-advance ps))
            (unless (member idx (parse-state-closed-groups ps))
              (ps-error ps "\\~D does not refer to a completed group" idx))
            ;; XPath's rule for a group that captured nothing: RX-BACKREF
            (make-rx-backref :index idx :unset-empty t)))
         ;; `\k<name>`, 4.0's: "a back-reference to the named capturing
         ;; group with the given name, equivalent to a back-reference with
         ;; the number of that group. The regular expression is invalid if
         ;; no such group exists" (F&O 4.0 §6.1.6) — and, being that
         ;; back-reference, if the group has not closed.
         ((and (char= ch #\k) (dialect-allows-p :named-backreferences))
          (ps-expect ps #\<)
          (let* ((name (parse-group-name ps))
                 (idx (cdr (assoc name (parse-state-group-names ps) :test #'string=))))
            (unless idx
              (ps-error ps "\\k<~a> names no group" name))
            (unless (member idx (parse-state-closed-groups ps))
              (ps-error ps "\\k<~a> does not refer to a completed group" name))
            (make-rx-backref :index idx :unset-empty t)))
         ;; `\b` and `\B`, 4.0's assertions (F&O 4.0 §6.1.8.2), by XPath's
         ;; own \w: CHECK-ASSERT has the text
         ((and (member ch '(#\b #\B)) (dialect-allows-p :word-boundaries))
          (make-rx-anchor :kind (if (char= ch #\b) :xpath-word-boundary :xpath-non-word-boundary)))
         ((single-char-escape-p ch)
          (make-rx-literal :char ch))
         (t
          (ps-error ps "'\\~C' is not an escape XPath regex has" ch)))))))

;;; ===================================================================
;;; Character classes
;;; ===================================================================

(defun parse-char-class (ps)
  "Parse character class [...]  with optional subtraction [a-z-[aeiou]]."
  (ps-advance ps)  ; skip [
  (let ((negated (when (and (not (ps-at-end ps)) (char= (ps-peek ps) #\^))
                   (ps-advance ps)
                   t))
        (members nil))
    ;; NO `]`-as-first-char special case. That is Perl; XSD Part 2
    ;; Appendix F requires `\]`, so `a[]]b` and `a[^]b]c` are FORX0002.
    ;; The old special case made them parse, and made an unterminated
    ;; class look like a valid one.
    ;; Parse members
    (loop while (and (not (ps-at-end ps))
                     (not (char= (ps-peek ps) #\]))
                     ;; Check for subtraction: -[ at current position
                     (not (and (char= (ps-peek ps) #\-)
                               (< (1+ (parse-state-pos ps)) (parse-state-len ps))
                               (char= (char (parse-state-string ps) (1+ (parse-state-pos ps))) #\[))))
          do (let ((ch (ps-peek ps)))
               ;; An unescaped `[` inside a class is not a member. It is
               ;; how `[a[:xyz:]`, `([[.]+)` and `([[=]+)` — POSIX
               ;; bracket syntax XPath does not have — sneak past.
               (when (char= ch #\[)
                 (ps-error ps "unescaped '[' inside a character class"))
               ;; NOTE: a `-` after a range — `[^a-d-b-c]`, `[0-9-.]`,
               ;; `[a-c-1-4x-z-7-9]` — is NOT rejected. XSD 1.0
               ;; forbade it and XSD 1.1 permits it, and F&O 3.1 §5.6.1
               ;; takes its regex syntax from XML Schema 1.1, so a 3.1
               ;; engine follows 1.1 here.
               ;;
               ;; The corpus states the split rather than hiding it:
               ;; regex-syntax pairs a satisfied="false" case expecting
               ;; FORX0002 with a satisfied="true" twin expecting a
               ;; match, and QT3's K2-MatchesFunc-16 carries
               ;; xsd-version="1.1". A first pass here implemented 1.0
               ;; on the strength of the one pair it had read, which
               ;; put the engine at odds with the other two sources.
               ;; Reversed ranges (`[a--b]`, where the range would run
               ;; from `a` to `-`) are still refused by the range rule.
               (push (parse-class-member ps) members)))
    ;; Check for subtraction
    (let ((subtracted nil))
      (when (and (not (ps-at-end ps))
                 (char= (ps-peek ps) #\-)
                 (< (1+ (parse-state-pos ps)) (parse-state-len ps))
                 (char= (char (parse-state-string ps) (1+ (parse-state-pos ps))) #\[))
        ;; charClassSub ::= '[' posCharGroup '-' charClassExpr ']' —
        ;; the group being subtracted FROM may not be empty, so
        ;; `[^-[bc]]` is refused.
        (unless members
          (ps-error ps "nothing to subtract from"))
        (ps-advance ps)  ; skip -
        (setf subtracted (parse-char-class ps)))
      ;; posCharGroup ::= ( charRange | charClassEsc )+ — at least one.
      ;; `a[]b` is not an empty class, it is FORX0002, and the same rule
      ;; catches an empty class on the right of a subtraction,
      ;; `[a-f-[]]`.
      (unless members
        (ps-error ps "empty character class"))
      (ps-expect ps #\])
      (make-rx-char-class :members (nreverse members)
                          :negated-p negated
                          :subtracted subtracted))))

(defun parse-class-member (ps)
  "Parse one member of a character class: char, range, or escape."
  (let ((first (parse-class-atom ps)))
    ;; Check for range: a-z
    (if (and (characterp first)
             (not (ps-at-end ps))
             (char= (ps-peek ps) #\-)
             ;; Don't consume - if followed by [ (subtraction), and not
             ;; if followed by ] — a trailing hyphen is a literal, so
             ;; `[a-]` is a two-member class. The old code consumed the
             ;; `-` and then ATE THE CLOSING BRACKET as the range end,
             ;; which is why `[a-]*` was rejected.
             (< (1+ (parse-state-pos ps)) (parse-state-len ps))
             (not (member (char (parse-state-string ps) (1+ (parse-state-pos ps)))
                          '(#\[ #\]) :test #'char=)))
        (progn
          (ps-advance ps)  ; skip -
          (let ((last (parse-class-atom ps)))
            (cond
              ;; A multi-character escape cannot be a range endpoint:
              ;; `[a-\d]`, `[f-\p{Lu}]`, `[5-\D]` are all FORX0002.
              ((not (characterp last))
               (ps-error ps "a multi-character escape cannot end a range"))
              ;; XSD F.1: the range's end must not precede its start.
              ;; `[>-=]`, `[a-;]`, `[a-\\]`, `[a-\[]` and `a[b-a]` are
              ;; all this one rule — several of them look like typos
              ;; precisely because the engine never complained.
              ((char< last first)
               (ps-error ps "range ~C-~C runs backwards" first last))
              (t (cons first last)))))
        first)))

(defun parse-class-atom (ps)
  "Parse a single atom inside a character class."
  (let ((ch (ps-peek ps)))
    (cond
      ((char= ch #\\)
       (ps-advance ps)  ; skip backslash
       (let ((esc (ps-advance ps)))
         (unless esc (error "XPath regex: class ends with backslash"))
         (case esc
           (#\n #\Newline)
           (#\r #\Return)
           (#\t #\Tab)
           ((#\d #\D) (make-rx-shorthand :kind :d :negated-p (char= esc #\D)))
           ((#\s #\S) (make-rx-shorthand :kind :s :negated-p (char= esc #\S)))
           ((#\w #\W) (make-rx-shorthand :kind :w :negated-p (char= esc #\W)))
           ((#\i #\I) (make-rx-xml-class :kind :i :negated-p (char= esc #\I)))
           ((#\c #\C) (make-rx-xml-class :kind :c :negated-p (char= esc #\C)))
           ((#\p #\P) (parse-property-escape ps (char= esc #\P)))
           ;; Same whitelist as outside a class — `[Ք-՗]`,
           ;; `[\x41]` and `[\o]` are refused here too. The old `(t esc)`
           ;; fallback is what let them through as literal u/x/o.
           (t (if (single-char-escape-p esc)
                  esc
                  (ps-error ps "'\\~C' is not an escape XPath regex has" esc))))))
      (t (ps-advance ps)))))  ; plain literal char

;;; ===================================================================
;;; Quantifiers
;;; ===================================================================

(defun parse-quantifier (ps body)
  "Parse quantifier after atom: * + ? {n,m} with optional ? for lazy."
  (let ((ch (ps-advance ps))
        (min 0) (max nil))
    (case ch
      (#\* (setf min 0 max nil))
      (#\+ (setf min 1 max nil))
      (#\? (setf min 0 max 1))
      (#\{
       (setf min (parse-integer-from ps))
       (cond
         ((and (not (ps-at-end ps)) (char= (ps-peek ps) #\}))
          (ps-advance ps)
          (setf max min))  ; {n} = exactly n
         ((and (not (ps-at-end ps)) (char= (ps-peek ps) #\,))
          (ps-advance ps)  ; skip comma
          (if (and (not (ps-at-end ps)) (ascii-digit-value (ps-peek ps)))
              (progn (setf max (parse-integer-from ps))
                     (ps-expect ps #\}))
              (progn (setf max nil)  ; {n,} = n or more
                     (ps-expect ps #\}))))
         (t (ps-expect ps #\})))))
    ;; {n,m} with m < n is FORX0002 — `a{2,1}`, `a{1,0}`, `a{37,17}`,
    ;; `(ab){2,0}`. An unbounded max (NIL) is `{n,}` and always fine.
    (when (and max (< max min))
      (ps-error ps "quantifier {~D,~D} has its bounds reversed" min max))
    ;; Check for lazy ?
    (let ((lazy (and (not (ps-at-end ps)) (char= (ps-peek ps) #\?)
                     (progn (ps-advance ps) t))))
      (make-rx-quantifier :body body :min min :max max :lazy-p lazy))))

(defun parse-integer-from (ps)
  "Parse a non-negative integer from the current position: a quantifier's
   count, XSD Part 2's [0-9]+ — digits 0 to 9 only (ASCII-DIGIT-VALUE), so
   `a{٣}' and `a{1٣}' are refused, not read as {3} and {13}."
  (let ((n nil))
    (loop for d = (and (not (ps-at-end ps)) (ascii-digit-value (ps-peek ps)))
          while d
          do (ps-advance ps) (setf n (+ (* 10 (or n 0)) d)))
    (unless n (error "XPath regex: expected integer at position ~D" (parse-state-pos ps)))
    n))

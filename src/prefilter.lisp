;;;; prefilter.lisp — skipping to where a match can begin.
;;;;
;;;; WHY. An unanchored search tries every position. The backtracker runs
;;;; a full attempt at each one, and the state-set simulation seeds a thread
;;;; and closes over it at each one, even when nothing alive could match
;;;; there. Most real patterns say more about where a match starts than
;;;; that: `foo\d+` can only start where the input has "foo", and
;;;; `cat|dog` can only start at a `c` or a `d`. A scan for those
;;;; characters is a tight loop over the string, with no closure, no
;;;; thread list and no attempt. RE2, Rust's regex crate and Hyperscan all
;;;; lead with one. Swift's Regex and ICU do not.
;;;;
;;;; WHAT. From the AST at compile time, LITERAL-PREFILTER takes one of:
;;;;   - a PREFIX of two or more characters that every match begins with;
;;;;   - otherwise, a SET of at most +PREFILTER-MAX-CHARS+ characters, one
;;;;     of which every match begins with.
;;;; PREFILTER-NEXT answers the first candidate start at or after a
;;;; position, or NIL when none is left, which ends the search.
;;;;
;;;; SOUNDNESS. A prefilter may only skip positions where no match can
;;;; start; a candidate is still checked by the engine. So extraction is
;;;; conservative, as AST-START-ANCHORED-P is: anything it cannot see
;;;; through ends the prefix, and makes the set "any character". A
;;;; nullable pattern has no prefilter: it can match at every position.
;;;; Zero-width anchors are transparent. A match beginning at P that
;;;; must pass `\b` and then read "foo" still reads "foo" at P.
;;;;
;;;; NOT UNDER CASE-INSENSITIVITY. The XPath fold (CASE-FOLD-CHAR) is
;;;; not CHAR-EQUAL; the Kelvin sign folds to `k`, for one. Rather than
;;;; enumerate a fold's orbit here, a case-insensitive compile gets no
;;;; prefilter. The s-expression front end's case-folded literals are
;;;; RX-CHAR-PREDICATEs, which this cannot see through anyway.

(in-package #:heddle)

(defvar *literal-prefilter-enabled* t
  "When true, an unanchored pattern whose matches must begin with known
   characters is compiled with a prefilter, and its searches skip
   positions where no match can start. Read at COMPILE time. NIL compiles
   without one; the answers must be the same, and the differential tests
   compare them.")

(defvar *inner-literal-prefilter-enabled* t
  "When true, a prefilter also carries a literal from INSIDE the pattern
   (%INNER-LITERAL), which rejects an input without it and lets the search
   skip ahead. NIL leaves the prefix or first-character prefilter alone.
   Read at COMPILE time.")

(defconstant +prefilter-max-chars+ 16
  "A first-character set larger than this is no prefilter. Testing a
   character against the set gets slower as the set grows, and it skips
   less.")

(defconstant +prefilter-max-class-range+ 16
  "A class range wider than this makes the class's first-character set
   \"any character\", rather than expanding it.")

(defconstant +prefilter-max-prefix+ 1024
  "The longest literal prefix %AST-PREFIX writes out for a counted
   repetition; past it the prefix is cut there and called incomplete. A
   prefix of a prefix is still one every match begins with. `a{2147483647}'
   asked for two billion characters and exhausted a 3 GB heap once :native
   took such patterns (QT3 cbcl-matches-038, plan-0233); :thompson never
   saw them, its state limit refusing first.")

(defstruct (literal-prefilter (:conc-name pf-))
  "Where a match can begin: PREFIX, two or more characters, or CHARS, the
   set of first characters as a string — at most one of the two — and
   INNER, a literal every match contains after INNER-MIN to INNER-MAX
   characters (NIL: no bound) of its own. At least one is non-NIL."
  (prefix nil :type (or null simple-string))
  (chars nil :type (or null simple-string))
  ;; CHARS again, when there are two or more, as %FIND-FIRST-CHAR looks for
  ;; them: BITS, a bit per ASCII code; and RANGES, their runs for
  ;; %FIND-IN-RANGES (simd-class.lisp), when they are all ASCII, four runs
  ;; at most, and NEON is here
  (bits nil :type (or null (simple-bit-vector 128)))
  (ranges nil :type (or null (simple-array (unsigned-byte 32) (*))))
  (inner nil :type (or null simple-string))
  (inner-min 0 :type fixnum)
  (inner-max nil :type (or null fixnum)))

(defun %ast-prefix (node)
  "(values prefix complete-p): the literal string every match of NODE
   begins with, and whether every match of NODE is exactly that string, so
   that what follows NODE in a sequence extends the prefix."
  (typecase node
    (rx-literal (values (string (rx-literal-char node)) t))
    ((or rx-empty rx-anchor) (values "" t))
    (rx-group (%ast-prefix (rx-group-body node)))
    (rx-sequence
     (let ((out (make-string-output-stream)))
       (dolist (child (rx-sequence-children node) (values (get-output-stream-string out) t))
         (multiple-value-bind (p complete) (%ast-prefix child)
           (write-string p out)
           (unless complete
             (return (values (get-output-stream-string out) nil)))))))
    (rx-alternation
     (let ((branches (rx-alternation-branches node)))
       (if (null branches)
           (values "" nil)
           (let ((prefixes '()) (all-complete t))
             (dolist (b branches)
               (multiple-value-bind (p complete) (%ast-prefix b)
                 (push p prefixes)
                 (unless complete (setf all-complete nil))))
             (let* ((first (first prefixes))
                    (common (reduce (lambda (n p) (min n (or (mismatch first p) (length first))))
                                    prefixes :initial-value (length first))))
               (values (subseq first 0 common)
                       (and all-complete (every (lambda (p) (string= p first)) prefixes))))))))
    (rx-quantifier
     (let ((min (rx-quantifier-min node)) (max (rx-quantifier-max node)))
       (if (zerop min)
           (values "" nil)
           (multiple-value-bind (p complete) (%ast-prefix (rx-quantifier-body node))
             (cond ((and complete (eql min max)
                         (<= (* min (length p)) +prefilter-max-prefix+))
                    (values (with-output-to-string (out) (dotimes (i min) (write-string p out))) t))
                   ;; a long count: cut at +PREFILTER-MAX-PREFIX+, incomplete
                   ((and complete (eql min max))
                    (values (with-output-to-string (out)
                              (loop repeat (min min (ceiling +prefilter-max-prefix+ (max 1 (length p))))
                                    do (write-string p out)))
                            nil))
                   (t (values p nil)))))))
    (t (values "" nil))))

(defun %class-first-chars (node)
  "The characters NODE, a class, can match, or :ANY when that is not a
   small explicit list."
  (if (or (rx-char-class-negated-p node) (rx-char-class-subtracted node))
      :any
      (let ((chars '()))
        (dolist (m (rx-char-class-members node) chars)
          (cond ((characterp m) (push m chars))
                ((and (consp m) (characterp (car m)) (characterp (cdr m))
                      (<= 0 (- (char-code (cdr m)) (char-code (car m))) +prefilter-max-class-range+))
                 ;; a code with no character (a surrogate, on CCL) cannot
                 ;; begin a match: none is pushed
                 (loop for code from (char-code (car m)) to (char-code (cdr m))
                       for char = (code-char code)
                       when char do (push char chars)))
                (t (return :any)))))))

(defun %ast-first-chars (node)
  "A list of the characters a non-empty match of NODE can begin with, or
   :ANY. A caller must check NODE's nullability itself: an empty match
   begins with nothing."
  (flet ((union* (a b) (if (or (eq a :any) (eq b :any)) :any (union a b))))
    (typecase node
      (rx-literal (list (rx-literal-char node)))
      ;; consume nothing, so begin with nothing; they are nullable, so a
      ;; sequence goes on to what follows them
      ((or rx-empty rx-anchor) '())
      (rx-char-class (%class-first-chars node))
      (rx-group (%ast-first-chars (rx-group-body node)))
      (rx-quantifier (%ast-first-chars (rx-quantifier-body node)))
      (rx-alternation
       (let ((set '()))
         (dolist (b (rx-alternation-branches node) set)
           (setf set (union* set (%ast-first-chars b)))
           (when (eq set :any) (return :any)))))
      (rx-sequence
       ;; The first child that consumes decides; a nullable one before it
       ;; adds what follows it, so its own set is unioned with the rest.
       (let ((set '()))
         (dolist (child (rx-sequence-children node) set)
           (setf set (union* set (%ast-first-chars child)))
           (when (or (eq set :any) (not (ast-nullable-p child)))
             (return set)))))
      (t :any))))

;;; -------------------------------------------------------------------
;;; Inner literals
;;; -------------------------------------------------------------------
;;;
;;; A pattern A·L·B, where L is a literal at the top level, has L in every
;;; match, after between min(A) and max(A) characters of its own. So:
;;;
;;;   - no occurrence of L at or after POS + min(A) means no match at or
;;;     after POS. That is a REJECTION, sound whatever A is, and the point
;;;     for `\w+@example\.com` over text that has no "@example.com".
;;;   - with max(A) finite, a match starting at S has its L at most
;;;     max(A) after S. So no match starts before the next L minus max(A),
;;;     and the search can SKIP there. With A unbounded there is no such
;;;     bound. Rust's reverse-inner search finds one with a reverse DFA,
;;;     but matches that use a later L can start earlier, and that needs a
;;;     proof this does not attempt.

(defun %ast-length-range (node)
  "(values min max): the fewest and most characters a match of NODE
   consumes; MAX is NIL when unbounded. A back-reference is 0 to NIL."
  (typecase node
    ((or rx-literal rx-dot rx-char-class rx-property rx-xml-class rx-shorthand rx-char-predicate)
     (values 1 1))
    ((or rx-empty rx-anchor) (values 0 0))
    (rx-group (%ast-length-range (rx-group-body node)))
    (rx-sequence
     (let ((lo 0) (hi 0))
       (dolist (c (rx-sequence-children node) (values lo hi))
         (multiple-value-bind (a b) (%ast-length-range c)
           (incf lo a)
           (setf hi (and hi b (+ hi b)))))))
    (rx-alternation
     (let ((lo nil) (hi 0))
       (dolist (b (rx-alternation-branches node) (values (or lo 0) hi))
         (multiple-value-bind (a c) (%ast-length-range b)
           (setf lo (if lo (min lo a) a)
                 hi (and hi c (max hi c)))))))
    (rx-quantifier
     (multiple-value-bind (a b) (%ast-length-range (rx-quantifier-body node))
       (let ((min (rx-quantifier-min node)) (max (rx-quantifier-max node)))
         (values (* a min) (cond ((eql b 0) 0) ((and b max) (* b max)) (t nil))))))
    (t (values 0 nil))))

(defun %inner-literal (ast)
  "(values literal min max) for the longest literal at AST's top level that
   does not begin it — every match contains it after MIN to MAX characters
   (MAX NIL: unbounded) — or NIL."
  (let* ((top (loop with n = ast while (rx-group-p n) do (setf n (rx-group-body n)) finally (return n)))
         (children (and (rx-sequence-p top) (rx-sequence-children top)))
         (best nil) (best-min 0) (best-max nil)
         (lo 0) (hi 0)
         ;; the children the prefix already covers: a literal among them
         ;; adds nothing the prefix does not
         (leading (or (position-if-not (lambda (c) (nth-value 1 (%ast-prefix c))) children)
                      (length children))))
    ;; each child's prefix ONCE: a run starting at child K is the whole
    ;; literal children from K, then the prefix of the first that is not one
    (let* ((prefixes (mapcar (lambda (c) (multiple-value-list (%ast-prefix c))) children))
           (best-k nil) (best-length 0))
      (loop for rest on prefixes
            for child in children
            for k from 0
            do (let ((length (loop for (p complete) in rest
                                   sum (length p)
                                   while complete)))
                 (when (and (plusp k) (>= k leading) (> length best-length))
                   (setf best-k k best-length length best-min lo best-max hi)))
               (multiple-value-bind (a b) (%ast-length-range child)
                 (incf lo a)
                 (setf hi (and hi b (+ hi b)))))
      (when best-k
        (setf best (with-output-to-string (out)
                     (loop for (p complete) in (nthcdr best-k prefixes)
                           do (write-string p out)
                           while complete)))))
    (and best (values best best-min best-max))))

(defun %first-char-bits (chars)
  "CHARS' ASCII members as a bit per code."
  (declare (type simple-string chars))
  (let ((bits (make-array 128 :element-type 'bit :initial-element 0)))
    (loop for c across chars
          when (< (char-code c) 128)
            do (setf (sbit bits (char-code c)) 1))
    bits))

(defun literal-prefilter (ast case-insensitive)
  "A LITERAL-PREFILTER for AST, or NIL when it has none worth using. Call
   it after TRANSFORM-ANCHORS-MULTILINE, as for AST-START-ANCHORED-P."
  (when (and *literal-prefilter-enabled*
             (not case-insensitive)
             ;; an anchored pattern is tried at one position anyway
             (not (ast-start-anchored-p ast))
             (not (ast-nullable-p ast)))
    (let* ((prefix (%ast-prefix ast))
           (chars (and (< (length prefix) 2) (%ast-first-chars ast)))
           (chars (and (listp chars) chars (<= (length chars) +prefilter-max-chars+)
                       (coerce (sort (copy-list chars) #'char<) 'simple-string))))
      (multiple-value-bind (inner inner-min inner-max)
          (and *inner-literal-prefilter-enabled* (%inner-literal ast))
        (when (or (>= (length prefix) 2) chars inner)
          (make-literal-prefilter
           :prefix (and (>= (length prefix) 2) (coerce prefix 'simple-string))
           :chars chars
           :bits (and chars (> (length chars) 1) (%first-char-bits chars))
           :ranges (and chars (> (length chars) 1)
                        (every (lambda (c) (< (char-code c) 128)) chars)
                        (%class-ranges (%first-char-bits chars)
                                       (make-array 0 :element-type 'fixnum)))
           :inner (and inner (coerce inner 'simple-string))
           :inner-min (or inner-min 0)
           :inner-max inner-max))))))

(defun anchored-literal-precondition (ast case-insensitive)
  "For a START-ANCHORED pattern, which LITERAL-PREFILTER leaves alone (it is
   tried at one position anyway): a LITERAL-PREFILTER holding only INNER,
   the literal every match contains (%INNER-LITERAL), or NIL. :native asks
   it at that one position (NFA-SCAN) and refuses an input without the
   literal before a single backtrack. `^(a|a)*\\1b' on forty `a's stopped at
   the step limit after 416 ms, for an answer the missing `b' decides
   (cl-xml-vocabularies plan-0410, plan-0421; Saxon's and regexml's
   required-literal precondition). Same conditions as the prefilter: none
   under case-insensitivity, none when either switch is off."
  (when (and *literal-prefilter-enabled*
             *inner-literal-prefilter-enabled*
             (not case-insensitive)
             (ast-start-anchored-p ast))
    (multiple-value-bind (inner inner-min inner-max) (%inner-literal ast)
      (when inner
        (make-literal-prefilter :inner (coerce inner 'simple-string)
                                :inner-min (or inner-min 0)
                                :inner-max inner-max)))))

(declaim (inline %find-literal))

(defun %char-rarity (char)
  "How seldom CHAR is met in text, as a guess to rank a literal's
   characters by: 0 for a space, rising through the letters in the order
   English uses them, digits, capitals and punctuation, to anything past
   ASCII. Only the order matters, and only for speed: a literal is found
   the same whichever of its characters is sought first."
  (let ((code (char-code char))
        (letter (position (char-downcase char) "etaoinshrdlucmfwypvbgkjxqz")))
    (cond ((char= char #\Space) 0)
          ((char= char #\Newline) 4)
          ((and letter (lower-case-p char)) (+ 8 letter))
          ((find char ".,-_:/='\"") 40)
          ((digit-char-p char) 44)
          (letter (+ 48 letter))
          ((< code 128) 80)
          (t 96))))

(defun %literal-anchor (literal)
  "The offset in LITERAL of its rarest character (%CHAR-RARITY), the first
   of them where several are as rare: the one %FIND-LITERAL should seek."
  (declare (type simple-string literal))
  (let ((best 0))
    (loop for k from 1 below (length literal)
          do (when (> (%char-rarity (schar literal k)) (%char-rarity (schar literal best)))
               (setf best k)))
    best))

(defun %find-literal (literal input from end &optional (anchor 0))
  "The first index >= FROM at which LITERAL occurs whole in INPUT[.., END).
   ANCHOR is the offset in LITERAL of the character sought by %FIND-CHAR
   (simd.lisp), the rest being checked where one is found: the literal's
   first by default, or its rarest (%LITERAL-ANCHOR). \" at hostz\" sought by
   its space stopped at every word of a log, 134 KB in 149 us; by its z it
   is one pass with no stop (2026-10-10)."
  (declare (type simple-string literal input) (type fixnum from end anchor) (optimize speed))
  (let* ((len (length literal))
         (c (char-code (schar literal anchor)))
         ;; the anchor character of a start that fits is in [AT, STOP)
         (at (+ from anchor))
         (stop (- end (- len anchor 1))))
    (declare (type fixnum len at stop))
    (loop
      (let ((i (and (< at stop) (%find-char c input at stop))))
        (when (null i) (return nil))
        (let ((start (- (the fixnum i) anchor)))
          (declare (type fixnum start))
          (when (loop for k of-type fixnum from 0 below len
                      always (char= (schar input (+ start k)) (schar literal k)))
            (return start)))
        (setf at (1+ (the fixnum i)))))))

(defun %find-first-char (pf input pos end)
  "The first index in [POS, END) of INPUT holding one of PF's first
   characters, two or more of them, or NIL.

   The next +CLASS-RANGES-NEAR+ characters are asked one at a time: an
   ASCII one by its bit, one past ASCII by FIND in the set. A candidate is
   often that near, and a call to search further does not pay for it. Past
   them, where the set is runs of ASCII codes that %FIND-IN-RANGES can
   test (PF-RANGES) and INPUT is a character string, sixteen characters a
   step; elsewhere one at a time to END.

   Until 2026-10-10 every character was asked by FIND, 1.9 ns each where
   the search's own step is 1.1: (ERROR|WARN) \\d missing over a 134 KB log
   took 271 us with its prefilter and 147 compiled without one. It takes
   11.5 (Rust's regex 10.7)."
  (declare (type literal-prefilter pf) (type simple-string input) (type fixnum pos end)
           (optimize speed))
  (let ((chars (pf-chars pf))
        (bits (pf-bits pf))
        (ranges (pf-ranges pf))
        (i pos))
    (declare (type simple-string chars) (type (simple-bit-vector 128) bits) (type fixnum i))
    (flet ((first-char-at-p (i)
             (let ((ch (schar input i)))
               (if (< (char-code ch) 128)
                   (= 1 (sbit bits (char-code ch)))
                   (find ch chars)))))
      (declare (inline first-char-at-p))
      (let ((near (min end (+ pos +class-ranges-near+))))
        (declare (type fixnum near))
        (loop while (< i near)
              do (when (first-char-at-p i) (return-from %find-first-char i))
                 (incf i)))
      (if (and ranges (typep input '(simple-array character (*))))
          ;; RANGES are the set exactly: all of it is ASCII
          (%find-in-ranges ranges input i end)
          (loop while (< i end)
                do (when (first-char-at-p i) (return-from %find-first-char i))
                   (incf i))))))

(declaim (inline prefilter-idle-p))

(defun prefilter-idle-p (pf pos hint)
  "True when calling PREFILTER-NEXT at POS would only return POS: PF only
   REJECTS (an inner literal with no bound on what precedes it, and no
   prefix or first characters), and HINT already holds an occurrence it
   accepts. The callers ask this first, at every idle position, so a
   literal found once is not asked about again until the search passes it."
  (declare (type literal-prefilter pf) (type fixnum pos))
  (and (null (pf-prefix pf)) (null (pf-chars pf)) (null (pf-inner-max pf))
       hint (car hint)
       (< (the fixnum (car hint)) most-positive-fixnum)
       (>= (the fixnum (car hint)) (+ pos (pf-inner-min pf)))))

(defun prefilter-next (pf input pos end &optional hint)
  "The first position in [POS, END) at which a match could begin, or NIL.
   HINT, a cons a search makes once and passes to every call, remembers
   where the inner literal was last found. Without it, an unbounded prefix
   would rescan for the literal at every position."
  (declare (type literal-prefilter pf) (type simple-string input) (type fixnum pos end)
           (optimize speed))
  (let ((inner (pf-inner pf)))
    (when inner
      (let* ((from (+ pos (pf-inner-min pf)))
             (cached (and hint (car hint)))
             (i (if (and cached (>= (the fixnum cached) from))
                    cached
                    (let ((found (or (%find-literal inner input from end) most-positive-fixnum)))
                      (when hint (setf (car hint) found))
                      found))))
        (declare (type fixnum from i))
        (when (= i most-positive-fixnum) (return-from prefilter-next nil))
        (let ((max (pf-inner-max pf)))
          (when max (setf pos (max pos (- i (the fixnum max)))))))))
  (let ((prefix (pf-prefix pf)) (chars (pf-chars pf)))
    (cond
      ((and (null prefix) (null chars)) (and (< pos end) pos))
      (prefix (%find-literal prefix input pos end))
      (t
       (let ((chars chars))
          (declare (type simple-string chars))
          (if (= (length chars) 1)
              (%find-char (char-code (schar chars 0)) input pos end)
              (%find-first-char pf input pos end)))))))

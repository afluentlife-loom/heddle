;;;; charset.lisp — character tests as code-point ranges, and the alphabet a
;;;; program's ranges divide the code points into.
;;;;
;;;; WHY. A character test is a closure, and nothing can be asked of a
;;;; closure but "this character?". So the DFAs cached a transition per
;;;; CHARACTER: a 128-slot array for ASCII, and a list for everything else
;;;; that grew one entry per distinct non-ASCII character seen in that state,
;;;; scanned linearly. Text in Greek, Cyrillic or CJK walked those lists at
;;;; every step. And every state carried 128 slots, whatever the pattern.
;;;;
;;;; WHAT. Each test now also gets its CHARSET: the exact set of code points
;;;; it accepts, as sorted, disjoint, inclusive ranges. With every test's
;;;; charset known, a program's code points fall into ALPHABET CLASSES:
;;;; maximal sets that every test treats alike, as RE2's and Rust's byte
;;;; classes do for bytes. A DFA keys its transitions by class. That is one
;;;; slot per class, usually a handful, for every character, ASCII or not.
;;;; A character finds its class from a 128-entry table, or by binary search
;;;; of the class boundaries.
;;;;
;;;; THE TESTS STAY. Every engine still calls the closures. A charset only
;;;; decides which characters SHARE a cached transition, and the transition
;;;; is computed by calling the tests on one of them. A charset that
;;;; disagreed with its test would make two characters share a transition
;;;; that should differ. The tests compare each charset with its test over
;;;; every code point.
;;;;
;;;; WHERE A CHARSET COMES FROM. Literals, dot, ranges and classes are built
;;;; here, by set algebra that follows MAKE-CLASS-TEST's logic step for
;;;; step. A case-insensitive literal or range takes the fold's preimages
;;;; from a table built once by scanning every code point with the fold
;;;; itself — or, for the XPath fold while a caller provides its fold table
;;;; (*CASE-FOLD-PROVIDER*), from that table's rows, kept per table. A dialect's nodes (\p{…}, \w, \i …) get theirs from the
;;;; dialect, through CHAR-NODE-CHARSET. A front end's CHAR-PREDICATE has
;;;; none. A program with any test lacking a charset gets no alphabet, and
;;;; its DFAs key by character as before.

(in-package #:heddle)

(defvar *alphabet-compression* t
  "When true, a program whose every character test has a charset gets an
   alphabet, and its DFAs key transitions by alphabet class. NIL keys them
   by character, as before. Read when the program is built.")

(defconstant +code-point-limit+ char-code-limit)

;;; A code point with no character. The standard lets CODE-CHAR answer NIL
;;; for a code below CHAR-CODE-LIMIT: CCL 1.14 does for U+D800 to U+DFFF,
;;; SBCL never does. Where heddle makes a character of a code it did not
;;; read as one, it asks one of these, in standard code (plan-1009; the
;;; census is in docs/host-layer.md).

(declaim (inline %decoded-char))

(defun %decoded-char (code)
  "The character a strict UTF-8 decoder reads for CODE, decoded from 3 or 4
   octets: its own, or U+FFFD, the replacement character, where CODE is no
   scalar value — a surrogate (U+D800 to U+DFFF) or past U+10FFFF — or has
   no character. The same on every implementation: SBCL has a character for
   a surrogate, CCL none, and an encoded surrogate read as itself on SBCL
   matched \\p{Cs} there and nowhere else (decision 2375)."
  (or (and (or (< code #xD800) (< #xDFFF code #x110000))
           (code-char code))
      (code-char #xFFFD)))

;;; THE UTF-8 DECODER, heddle's own, and the only one: every place heddle
;;; reads UTF-8 octets as characters, or steps over a character's octets,
;;; asks it (decisions 2375, 2377). It is strict: an ill-formed sequence is
;;; never read as a character. It reads one U+FFFD for each MAXIMAL SUBPART
;;; of one, the Unicode Standard's recommended practice (ch. 3, "U+FFFD
;;; Substitution of Maximal Subparts"), which the WHATWG Encoding Standard's
;;; decoder requires: the longest run that begins a well-formed sequence
;;; (Unicode's table 3-7) and cannot be completed, or else one octet. So
;;; ED A0 80 (an encoded surrogate) reads as three U+FFFD, C0 80 (overlong)
;;; as two, E2 82 then "A" as one and then "A", F8 to FF and a lone
;;; continuation octet as one each. It never signals and never reads at or
;;; past END. Every implementation reads the same: the host's decoder is
;;; not asked (SBCL's signals, CCL's substitutes by another rule).
;;;
;;; A well-formed sequence is never part of an ill-formed one's subpart (its
;;; first octet is no continuation octet), so the octets of a character are
;;; where they would be in well-formed text, wherever ill-formed octets
;;; stand around them: a search for a literal's octets finds it where the
;;; decoder reads it, unless the literal holds U+FFFD (%OCTET-SAFE-LITERAL-P).

(defmacro %utf8-decode (octet i end)
  "(values character width): the character the octets from I read as, and
   how many they are, never reading at or past END (I below END). OCTET names
   an operator of one argument, an index, giving the octet there: a
   MACROLET of the caller's, so one body serves every kind of buffer."
  (let ((iv (gensym "I")) (ev (gensym "END")) (b (gensym "B"))
        (b1 (gensym "B1")) (b2 (gensym "B2")) (b3 (gensym "B3")))
    `(let* ((,iv ,i) (,ev ,end) (,b (,octet ,iv)))
       (declare (type fixnum ,iv ,ev) (type (unsigned-byte 8) ,b))
       (flet ((next (k lo hi)
                ;; the octet K after I when it is below END and in [LO, HI]
                (declare (type fixnum k lo hi))
                (and (< (+ ,iv k) ,ev)
                     (let ((o (,octet (+ ,iv k))))
                       (declare (type (unsigned-byte 8) o))
                       (and (<= lo o hi) o)))))
         (declare (inline next))
         (cond ((< ,b #x80) (values (code-char ,b) 1))
               ;; a continuation octet, or C0 and C1, which only overlong
               ;; forms begin with
               ((< ,b #xC2) (values (code-char #xFFFD) 1))
               ((< ,b #xE0)
                (let ((,b1 (next 1 #x80 #xBF)))
                  (if ,b1
                      (values (code-char (logior (ash (logand ,b #x1F) 6) (logand ,b1 #x3F))) 2)
                      (values (code-char #xFFFD) 1))))
               ((< ,b #xF0)
                ;; E0 past overlong forms, ED short of the surrogates
                (let ((,b1 (next 1 (if (= ,b #xE0) #xA0 #x80) (if (= ,b #xED) #x9F #xBF))))
                  (if (null ,b1)
                      (values (code-char #xFFFD) 1)
                      (let ((,b2 (next 2 #x80 #xBF)))
                        (if (null ,b2)
                            (values (code-char #xFFFD) 2)
                            (values (%decoded-char (logior (ash (logand ,b #x0F) 12)
                                                           (ash (logand ,b1 #x3F) 6)
                                                           (logand ,b2 #x3F)))
                                    3))))))
               ((< ,b #xF5)
                ;; F0 past overlong forms, F4 short of U+110000
                (let ((,b1 (next 1 (if (= ,b #xF0) #x90 #x80) (if (= ,b #xF4) #x8F #xBF))))
                  (if (null ,b1)
                      (values (code-char #xFFFD) 1)
                      (let ((,b2 (next 2 #x80 #xBF)))
                        (if (null ,b2)
                            (values (code-char #xFFFD) 2)
                            (let ((,b3 (next 3 #x80 #xBF)))
                              (if (null ,b3)
                                  (values (code-char #xFFFD) 3)
                                  (values (%decoded-char (logior (ash (logand ,b #x07) 18)
                                                                 (ash (logand ,b1 #x3F) 12)
                                                                 (ash (logand ,b2 #x3F) 6)
                                                                 (logand ,b3 #x3F)))
                                          4))))))))
               ;; F5 to FF begin nothing
               (t (values (code-char #xFFFD) 1)))))))

(declaim (inline %utf8-char-at))

(defun %utf8-char-at (buffer i end)
  "(values character width): the character the UTF-8 decoder reads at
   BUFFER[I], a simple octet vector, and how many octets it takes, reading
   nothing at or past END (%UTF8-DECODE). I is below END."
  (declare (type (simple-array (unsigned-byte 8) (*)) buffer) (type fixnum i end))
  (macrolet ((octet (k) `(aref buffer ,k)))
    (%utf8-decode octet i end)))

(defun %utf8-char-at* (buffer i end)
  "%UTF8-CHAR-AT for any vector of octets."
  (declare (type vector buffer) (type fixnum i end))
  (if (typep buffer '(simple-array (unsigned-byte 8) (*)))
      (%utf8-char-at buffer i end)
      (macrolet ((octet (k) `(the (unsigned-byte 8) (aref buffer ,k))))
        (%utf8-decode octet i end))))

(defun %utf8-octet-after (buffer start end chars)
  "The index into BUFFER past the first CHARS characters the decoder reads
   from START (not past END): a character count turned back into octets."
  (declare (type vector buffer) (type fixnum start end chars))
  (let ((i start))
    (declare (type fixnum i))
    (dotimes (k chars i)
      (when (>= i end) (return i))
      (incf i (the fixnum (nth-value 1 (%utf8-char-at* buffer i end)))))))

(defun %utf8-char-count (buffer start from end)
  "How many characters the decoder reads from START that begin before FROM,
   the octets read up to END: FROM's place as a character index."
  (declare (type vector buffer) (type fixnum start from end))
  (let ((i start) (n 0))
    (declare (type fixnum i n))
    (loop while (and (< i from) (< i end))
          do (incf i (the fixnum (nth-value 1 (%utf8-char-at* buffer i end))))
             (incf n))
    n))

(defun %utf8-string (buffer start end)
  "A fresh string of the characters the decoder reads in BUFFER[START, END),
   any vector of octets: heddle's OCTETS-TO-STRING, the same on every
   implementation and for every backend. Two passes, the first counting,
   so the string is made once at its length; a simple octet vector is read
   with its type known and the decoder inline."
  (declare (type vector buffer) (type fixnum start end))
  (macrolet ((decode (char-at)
               `(let ((n 0) (i start))
                  (declare (type fixnum n i))
                  (loop while (< i end)
                        do (if (< (aref buffer i) #x80)
                               (incf i)
                               (incf i (the fixnum (nth-value 1 (,char-at buffer i end)))))
                           (incf n))
                  (let ((string (make-string n)))
                    (setf i start)
                    (dotimes (k n string)
                      (let ((b (aref buffer i)))
                        (if (< b #x80)
                            (progn (setf (schar string k) (code-char b)) (incf i))
                            (multiple-value-bind (char width) (,char-at buffer i end)
                              (setf (schar string k) char)
                              (incf i (the fixnum width))))))))))
    (if (typep buffer '(simple-array (unsigned-byte 8) (*)))
        (let ((buffer buffer))
          (declare (type (simple-array (unsigned-byte 8) (*)) buffer) (optimize speed))
          (decode %utf8-char-at))
        (decode %utf8-char-at*))))

(defun %octet-safe-literal-p (literal)
  "Whether a search for LITERAL's UTF-8 octets finds it wherever the decoder
   reads it: unless it holds U+FFFD, which ill-formed octets read as too."
  (not (find (code-char #xFFFD) literal)))

(defun %first-char-from (code)
  "The character of the first code point at or after CODE that has one, or
   NIL past the last: CODE's own on SBCL; on CCL, from a surrogate, U+E000."
  (loop for c from code below +code-point-limit+
        thereis (code-char c)))

;;; -------------------------------------------------------------------
;;; Charsets: (simple-array fixnum (*)) of lo0 hi0 lo1 hi1 …, inclusive,
;;; sorted and disjoint (and not adjacent: [a,b] [b+1,c] is one range).
;;; -------------------------------------------------------------------

(deftype charset () '(simple-array fixnum (*)))

(defun charset-from-pairs (pairs)
  "A charset from a list of (lo . hi) code-point pairs in any order,
   overlapping or not."
  (let ((sorted (sort (copy-list (remove-if (lambda (p) (> (car p) (cdr p))) pairs)) #'< :key #'car))
        (out '()))
    (dolist (p sorted)
      (if (and out (<= (car p) (1+ (cdar out))))
          (setf (cdar out) (max (cdar out) (cdr p)))
          (push (cons (car p) (cdr p)) out)))
    (let ((v (make-array (* 2 (length out)) :element-type 'fixnum)))
      (loop for (lo . hi) in (nreverse out) for i from 0 by 2
            do (setf (aref v i) lo (aref v (1+ i)) hi))
      v)))

(defun charset-pairs (cs)
  (loop for i from 0 below (length cs) by 2 collect (cons (aref cs i) (aref cs (1+ i)))))

(defun charset-of-codes (codes)
  (charset-from-pairs (mapcar (lambda (c) (cons c c)) codes)))

(defparameter +empty-charset+ (make-array 0 :element-type 'fixnum))

(defun charset-union (&rest sets)
  (charset-from-pairs (loop for s in sets append (charset-pairs s))))

(defun charset-complement (cs)
  ;; never NIL, "no charset": its complement is not every code point
  (check-type cs charset)
  (let ((pairs '()) (next 0))
    (loop for i from 0 below (length cs) by 2
          do (when (< next (aref cs i)) (push (cons next (1- (aref cs i))) pairs))
             (setf next (1+ (aref cs (1+ i)))))
    (when (< next +code-point-limit+) (push (cons next (1- +code-point-limit+)) pairs))
    (charset-from-pairs pairs)))

(defun charset-difference (a b)
  (charset-complement (charset-union (charset-complement a) b)))

(defun charset-member-p (cs code)
  (declare (type charset cs) (type fixnum code))
  (let ((lo 0) (hi (1- (floor (length cs) 2))))
    (loop while (<= lo hi)
          do (let ((mid (floor (+ lo hi) 2)))
               (cond ((< code (aref cs (* 2 mid))) (setf hi (1- mid)))
                     ((> code (aref cs (1+ (* 2 mid)))) (setf lo (1+ mid)))
                     (t (return-from charset-member-p t)))))
    nil))

(defun charset-by-scan (predicate)
  "The charset of PREDICATE, by asking it about every code point: exact by
   construction, and about 10-40 ms. For a dialect's nodes, once per image."
  (let ((pairs '()) (start nil))
    (dotimes (code +code-point-limit+)
      ;; a code point with no character (a surrogate, on CCL) is in no set
      (let* ((char (code-char code))
             (in (and char (funcall predicate char))))
        (cond ((and in (null start)) (setf start code))
              ((and (not in) start) (push (cons start (1- code)) pairs) (setf start nil)))))
    (when start (push (cons start (1- +code-point-limit+)) pairs))
    (charset-from-pairs pairs)))

;;; -------------------------------------------------------------------
;;; A fold's preimages, for case-insensitive literals and ranges
;;; -------------------------------------------------------------------

(defvar *fold-tables* '()
  "Per fold function, (fold . table): TABLE maps a folded code point to the
   code points C with FOLD(C) = it and FOLD(C) /= C — the few hundred
   characters a fold moves. Built once per fold, by scanning every code point.")

(defvar *fold-tables-lock* (host:make-mutex :name "heddle fold tables"))

(defvar *case-fold-provider* nil
  "The XPath dialect's case fold, handed in by its caller. NIL: heddle's
   own (CASE-FOLD-CHAR, cl-unicode's lowercase mapping). Otherwise a
   function of no arguments answering the run's FOLD TABLE: a hash table
   from each code point the fold moves to the code point it folds to.
   CASE-FOLD-CHAR asks it at every call, and the preimages a
   case-insensitive literal or range takes (%FOLD-TABLE) are built from
   the rows of the table it answers, kept per table: a caller whose table
   follows something of its own — a Unicode version per run — is answered
   from the run's table, first use and warm, with nothing of heddle's
   wrapped.")

(defvar *provided-fold-tables* (host:make-hash-table* :test 'eq :weakness :key :synchronized t)
  "A provider's fold table -> its preimages (as *FOLD-TABLES* holds them),
   built from the table's rows, no scan of the code space.")

(defun %fold-table (fold)
  "FOLD's preimages: folded code point -> the code points C with FOLD(C) =
   it and FOLD(C) /= C. For the XPath fold while a provider is set, the
   provided table's, kept per table; otherwise built once per fold by a
   scan of every code point."
  (let ((provider *case-fold-provider*))
    (if (and provider (fboundp 'case-fold-char) (eq fold (fdefinition 'case-fold-char)))
        (let ((rows (funcall (the function provider))))
          (or (gethash rows *provided-fold-tables*)
              (setf (gethash rows *provided-fold-tables*)
                    (let ((table (make-hash-table)))
                      (maphash (lambda (code folded)
                                 (unless (= code folded) (push code (gethash folded table))))
                               rows)
                      table))))
        (or (cdr (assoc fold *fold-tables*))
            (host:with-mutex (*fold-tables-lock*)
              (or (cdr (assoc fold *fold-tables*))
                  (let ((table (make-hash-table)))
                    (dotimes (code +code-point-limit+)
                      ;; a code point with no character (a surrogate, on
                      ;; CCL) folds to itself
                      (let* ((char (code-char code))
                             (f (if char (char-code (funcall fold char)) code)))
                        (unless (= f code) (push code (gethash f table)))))
                    (push (cons fold table) *fold-tables*)
                    table)))))))

(defun %fold-preimage-charset (fold lo hi)
  "{C : FOLD(C) in [LO, HI]} for code points LO, HI: the identity-folded
   code points of the range, plus every code point the fold moves into it."
  (let ((table (%fold-table fold))
        (moved '()) (into '()))
    ;; code points in [LO, HI] the fold moves OUT (fold(c) /= c)
    (maphash (lambda (f codes)
               (dolist (c codes)
                 (when (<= lo c hi) (push c moved)))
               (when (<= lo f hi) (setf into (append codes into))))
             table)
    (charset-union (charset-difference (charset-from-pairs (list (cons lo hi)))
                                       (charset-of-codes moved))
                   (charset-of-codes into))))

(defun %fold-range-variants (fold lo hi)
  "The code points outside [LO, HI] that fold as a code point inside it
   does: what a range adds under the i flag, its characters' case-variants
   (F&O 4.0 §6.2 Flags: a range is the characters it matches without the
   flag together with their case-variants). Read from FOLD's preimages, so
   only the classes a fold makes are looked at: a class is a folded code
   point's preimages, with the folded code point when it folds to itself."
  (let ((out '()))
    (maphash (lambda (f codes)
               (let ((class (if (= (char-code (funcall fold (code-char f))) f) (cons f codes) codes)))
                 (when (some (lambda (c) (<= lo c hi)) class)
                   (dolist (c class)
                     (unless (<= lo c hi) (push c out))))))
             (%fold-table fold))
    out))

;;; -------------------------------------------------------------------
;;; Charsets of the core's nodes, mirroring MAKE-*-TEST
;;; -------------------------------------------------------------------

(defgeneric char-node-charset (node case-insensitive)
  (:documentation
   "The charset of a dialect's character NODE — exactly the code points
    CHAR-NODE-TEST's test accepts — or NIL when the dialect cannot say.")
  (:method (node case-insensitive)
    (declare (ignore node case-insensitive))
    nil))

(defun literal-charset (char case-insensitive)
  "MAKE-LITERAL-TEST's set: CHAR, or {C : FOLD(C) = FOLD(CHAR)}."
  (if case-insensitive
      (let ((f (char-code (funcall (%fold-function case-insensitive) char))))
        (%fold-preimage-charset (%fold-function case-insensitive) f f))
      (charset-of-codes (list (char-code char)))))

(defun dot-charset (single-line-p)
  (if single-line-p
      (charset-from-pairs (list (cons 0 (1- +code-point-limit+))))
      (charset-complement (charset-of-codes (list (char-code #\Newline) (char-code #\Return))))))

(defun member-charset (member case-insensitive)
  "MAKE-MEMBER-TEST's set, or NIL."
  (cond ((characterp member) (literal-charset member case-insensitive))
        ((and (consp member) (characterp (car member)) (characterp (cdr member)))
         (let* ((lo (char-code (car member))) (hi (char-code (cdr member)))
                (range (charset-from-pairs (list (cons lo hi)))))
           (if case-insensitive
               ;; the test: C in [LO, HI], or one of the range's case-variants
               (charset-union range (charset-of-codes
                                     (%fold-range-variants (%fold-function case-insensitive) lo hi)))
               range)))
        (t (char-node-charset member case-insensitive))))

(defun class-charset (char-class case-insensitive)
  "MAKE-CLASS-TEST's set — (the members' union, complemented when negated)
   minus the subtracted class — or NIL when any part has none."
  (let ((members (mapcar (lambda (m) (member-charset m case-insensitive))
                         (rx-char-class-members char-class)))
        (subtracted (and (rx-char-class-subtracted char-class)
                         (class-charset (rx-char-class-subtracted char-class) case-insensitive))))
    (when (and (notany #'null members)
               (or subtracted (null (rx-char-class-subtracted char-class))))
      (let* ((union (apply #'charset-union +empty-charset+ members))
             (base (if (rx-char-class-negated-p char-class) (charset-complement union) union)))
        (if subtracted (charset-difference base subtracted) base)))))

;;; -------------------------------------------------------------------
;;; Charset SOURCES — what the compiler records
;;; -------------------------------------------------------------------
;;;
;;; The compiler does not build charsets: it records, on each consuming
;;; state, where its charset would come from, which costs a short list. A
;;; charset is built only when a program's alphabet is, and an alphabet only
;;; when a regex has done enough work to repay it (thompson.lisp, %WARM-P).
;;; Building them at every compile cost the cold QT3 regex sets ~3 MB.

(defun resolve-charset (source)
  "The charset a compiler SOURCE names, or NIL when it has none."
  (when source
    (destructuring-bind (kind &rest args) source
      (ecase kind
        (:literal (literal-charset (first args) (second args)))
        (:dot (dot-charset (first args)))
        (:class (class-charset (first args) (second args)))
        (:node (char-node-charset (first args) (second args)))))))

;;; -------------------------------------------------------------------
;;; The alphabet
;;; -------------------------------------------------------------------

(defvar *context-charsets* nil)

(defun context-charsets ()
  "The charsets a context assert's character kinds divide the code points
   by: newline, carriage return, cl-ppcre's word characters (alphanumeric
   or `_`), and XPath's (%XPATH-WORD-CHAR-P, executor.lisp: outside the
   groups P, Z and C). Built once per image, and again when the dialect
   that defines the last is loaded (unicode.lisp sets the variable back)."
  (or *context-charsets*
      (setf *context-charsets*
            (list (charset-of-codes (list (char-code #\Newline)))
                  (charset-of-codes (list (char-code #\Return)))
                  (charset-by-scan (lambda (c) (or (alphanumericp c) (char= c #\_))))
                  (charset-by-scan #'%xpath-word-char-p)))))

(defstruct (alphabet (:conc-name alpha-))
  ;; the start of every interval, ascending from 0, and its class
  (starts #() :type (simple-array fixnum (*)))
  (classes #() :type (simple-array fixnum (*)))
  (ascii #() :type (simple-array fixnum (*)))
  (count 0 :type fixnum)
  ;; past ASCII, one entry per 256 code points (%ALPHABET-BLOCK-CLASS):
  ;; NIL until that block is first asked about, then its class when the
  ;; whole block is one, else an octet per code point. The vector itself
  ;; is made on the first non-ASCII question, so a pattern only ever asked
  ;; about ASCII never pays for it.
  (blocks nil :type (or null simple-vector))
  ;; below +ALPHABET-LOW-LIMIT+ (Latin to Arabic), an octet per code point,
  ;; built on the first question there (%ALPHABET-BLOCK-CLASS) when the
  ;; classes fit an octet: one load a character where the blocks took four
  (low nil :type (or null (simple-array (unsigned-byte 8) (*)))))

(defun build-alphabet (charsets)
  "The alphabet CHARSETS divide the code points into: intervals between
   every range boundary, merged into one class where every charset agrees."
  (let* ((cuts (sort (remove-duplicates
                      (cons 0 (loop for cs in charsets
                                    append (loop for i from 0 below (length cs) by 2
                                                 collect (aref cs i)
                                                 when (< (1+ (aref cs (1+ i))) +code-point-limit+)
                                                   collect (1+ (aref cs (1+ i)))))))
                     #'<))
         (starts (coerce cuts '(simple-array fixnum (*))))
         (classes (make-array (length starts) :element-type 'fixnum))
         (ids (make-hash-table :test 'equal)))
    (loop for i from 0 below (length starts)
          for code = (aref starts i)
          for signature = (map 'simple-bit-vector (lambda (cs) (if (charset-member-p cs code) 1 0)) charsets)
          do (setf (aref classes i)
                   (or (gethash signature ids)
                       (setf (gethash signature ids) (hash-table-count ids)))))
    (let ((alphabet (make-alphabet :starts starts :classes classes
                                   :ascii (make-array 128 :element-type 'fixnum)
                                   :count (hash-table-count ids))))
      (dotimes (code 128)
        (setf (aref (alpha-ascii alphabet) code) (%alphabet-search alphabet code)))
      alphabet)))

(defun %alphabet-index (alphabet code)
  "The index of the last interval of ALPHABET starting at or below CODE."
  (declare (type fixnum code))
  (let* ((starts (alpha-starts alphabet))
         (lo 0) (hi (1- (length starts))))
    (declare (type fixnum lo hi))
    (loop while (< lo hi)
          do (let ((mid (ceiling (+ lo hi) 2)))
               (if (<= (aref starts mid) code) (setf lo mid) (setf hi (1- mid)))))
    lo))

(defun %alphabet-search (alphabet code)
  "The class of CODE in ALPHABET, by binary search over its intervals."
  (declare (type fixnum code))
  (aref (alpha-classes alphabet) (%alphabet-index alphabet code)))

;;; Past ASCII a class was a binary search over the alphabet's intervals
;;; at every character: \p{L} divides the code points into 2 classes but
;;; over 1,245 intervals, ~11 steps and 8 ns a character, paid by the
;;; forward and again by the reverse search DFA — 16 of the 22 ns a
;;; character \p{L}+ cost over CJK, where ICU took 12 (2026-10-09). A
;;; block of 256 code points answers from its entry instead, filled on its
;;; first question: its class when the whole block is one (most of CJK, for
;;; \p{L}), else an octet per code point.

(defconstant +alphabet-low-limit+ 2048
  "The code points below which an alphabet keeps an octet per code point
   (ALPHA-LOW): the two-byte range of UTF-8, Latin through Greek, Cyrillic,
   Armenian, Hebrew and Arabic. Through the blocks, ^\\p{L}+$ on a Greek
   word took 0.55 ns a letter more than on ASCII (2026-10-10).")

(defun %alphabet-low (alphabet)
  "ALPHABET's octet per code point below +ALPHABET-LOW-LIMIT+, built by one
   walk of its intervals (a few microseconds, once) and published whole;
   NIL when its classes do not fit an octet. Two threads may both build
   it: the same octets, either kept."
  (or (alpha-low alphabet)
      (when (<= (alpha-count alphabet) 256)
        (let ((octets (make-array +alphabet-low-limit+ :element-type '(unsigned-byte 8)))
              (starts (alpha-starts alphabet))
              (classes (alpha-classes alphabet))
              (i 0))
          (declare (type fixnum i))
          (dotimes (code +alphabet-low-limit+)
            (loop while (and (< (1+ i) (length starts)) (<= (aref starts (1+ i)) code))
                  do (incf i))
            (setf (aref octets code) (aref classes i)))
          (host:barrier (:write))
          (setf (alpha-low alphabet) octets)))))

(defun %alphabet-block-class (alphabet code)
  "CODE's class, past ASCII: from its block's entry, which this fills
   first when it is missing. An alphabet of more than 256 classes keeps no
   octet blocks, only its uniform ones, and searches for the rest."
  (declare (type fixnum code))
  ;; below the low limit, from the octet per code point, built here first
  (let ((low (and (< code +alphabet-low-limit+) (%alphabet-low alphabet))))
    (when low (return-from %alphabet-block-class (aref low code))))
  (let* ((blocks (or (alpha-blocks alphabet)
                     (let ((fresh (make-array (ceiling +code-point-limit+ 256) :initial-element nil)))
                       ;; two threads may both make one: the first is kept
                       (host:compare-and-swap (alpha-blocks alphabet) nil fresh)
                       (alpha-blocks alphabet))))
         (block (ash code -8))
         (base (ash block 8))
         (starts (alpha-starts alphabet))
         (classes (alpha-classes alphabet))
         (i (%alphabet-index alphabet base))
         (uniform (or (= (1+ i) (length starts))
                      (> (aref starts (1+ i)) (+ base 255))))
         (entry (cond (uniform (aref classes i))
                      ((<= (alpha-count alphabet) 256)
                       (let ((octets (make-array 256 :element-type '(unsigned-byte 8))))
                         (dotimes (k 256 octets)
                           (let ((c (+ base k)))
                             (loop while (and (< (1+ i) (length starts)) (<= (aref starts (1+ i)) c))
                                   do (incf i))
                             (setf (aref octets k) (aref classes i))))))
                      (t nil))))
    (declare (type fixnum block base i))
    (cond ((null entry) (%alphabet-search alphabet code))
          (t
           ;; filled before it is seen: a reader that finds the octets
           ;; finds them whole
           (host:barrier (:write))
           (setf (svref blocks block) entry)
           (if (typep entry 'fixnum) entry (aref entry (logand code 255)))))))

(declaim (inline char-class-id))

(defun char-class-id (alphabet ch)
  "The alphabet class of character CH: ASCII from a table, the rest below
   +ALPHABET-LOW-LIMIT+ from the octet per code point, any other from its
   block's entry (%ALPHABET-BLOCK-CLASS fills a missing one, and builds
   the octets)."
  (let ((code (char-code ch)))
    (if (< code 128)
        (aref (alpha-ascii alphabet) code)
        (let ((low (and (< code +alphabet-low-limit+) (alpha-low alphabet))))
          (if low
              (aref low code)
              (let* ((blocks (alpha-blocks alphabet))
                     (entry (and blocks (svref blocks (ash code -8)))))
                (typecase entry
                  (fixnum entry)
                  ((simple-array (unsigned-byte 8) (256)) (aref entry (logand code 255)))
                  (t (%alphabet-block-class alphabet code)))))))))

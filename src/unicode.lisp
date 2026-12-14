;;;; unicode.lisp — Unicode property testing and case folding for XPath regex.
;;;;
;;;; Uses cl-unicode for character property lookups.

(in-package #:heddle)

;;; ===================================================================
;;; Character property testing
;;; ===================================================================

(defun char-in-category-p (char category-name)
  "Test if CHAR belongs to a Unicode general category.
   CATEGORY-NAME is e.g. \"Lu\", \"Ll\", \"L\", \"Nd\", \"N\"."
  (cl-unicode:has-property char category-name))

(defparameter +renamed-unicode-blocks+
  '(("CombiningMarksforSymbols" . "CombiningDiacriticalMarksforSymbols"))
  "Unicode blocks that have been RENAMED since XSD 1.0 was written.

   XSD Part 2 Appendix F lists block names normatively, and it lists
   them as of Unicode 3.1; cl-unicode knows a much later Unicode, where
   this block has a different name. Both names denote the same
   characters, so a pattern written to the schema spec must keep
   working.

   This is Unicode's own rename history, not a rule list of ours — it
   grows only when Unicode renames a block, and the XSLT30
   `regex-classes` set (120 block and category names) is what says
   whether it is complete. As of Unicode 15 it has one entry.")

(defparameter +unicode-block-ranges+
  '(
    ("BasicLatin" (#x0000 . #x007F))
    ("Latin1Supplement" (#x0080 . #x00FF))
    ("LatinExtendedA" (#x0100 . #x017F))
    ("LatinExtendedB" (#x0180 . #x024F))
    ("IPAExtensions" (#x0250 . #x02AF))
    ("SpacingModifierLetters" (#x02B0 . #x02FF))
    ("CombiningDiacriticalMarks" (#x0300 . #x036F))
    ("Greek" (#x0370 . #x03FF))
    ("GreekandCoptic" (#x0370 . #x03FF))
    ("Cyrillic" (#x0400 . #x04FF))
    ("CyrillicSupplement" (#x0500 . #x052F))
    ("Armenian" (#x0530 . #x058F))
    ("Hebrew" (#x0590 . #x05FF))
    ("Arabic" (#x0600 . #x06FF))
    ("Syriac" (#x0700 . #x074F))
    ("Thaana" (#x0780 . #x07BF))
    ("Devanagari" (#x0900 . #x097F))
    ("Bengali" (#x0980 . #x09FF))
    ("Gurmukhi" (#x0A00 . #x0A7F))
    ("Gujarati" (#x0A80 . #x0AFF))
    ("Oriya" (#x0B00 . #x0B7F))
    ("Tamil" (#x0B80 . #x0BFF))
    ("Telugu" (#x0C00 . #x0C7F))
    ("Kannada" (#x0C80 . #x0CFF))
    ("Malayalam" (#x0D00 . #x0D7F))
    ("Sinhala" (#x0D80 . #x0DFF))
    ("Thai" (#x0E00 . #x0E7F))
    ("Lao" (#x0E80 . #x0EFF))
    ("Tibetan" (#x0F00 . #x0FFF))
    ("Myanmar" (#x1000 . #x109F))
    ("Georgian" (#x10A0 . #x10FF))
    ("HangulJamo" (#x1100 . #x11FF))
    ("Ethiopic" (#x1200 . #x137F))
    ("Cherokee" (#x13A0 . #x13FF))
    ("UnifiedCanadianAboriginalSyllabics" (#x1400 . #x167F))
    ("Ogham" (#x1680 . #x169F))
    ("Runic" (#x16A0 . #x16FF))
    ("Khmer" (#x1780 . #x17FF))
    ("Mongolian" (#x1800 . #x18AF))
    ("LatinExtendedAdditional" (#x1E00 . #x1EFF))
    ("GreekExtended" (#x1F00 . #x1FFF))
    ("GeneralPunctuation" (#x2000 . #x206F))
    ("SuperscriptsandSubscripts" (#x2070 . #x209F))
    ("CurrencySymbols" (#x20A0 . #x20CF))
    ("CombiningMarksforSymbols" (#x20D0 . #x20FF))
    ("CombiningDiacriticalMarksforSymbols" (#x20D0 . #x20FF))
    ("LetterlikeSymbols" (#x2100 . #x214F))
    ("NumberForms" (#x2150 . #x218F))
    ("Arrows" (#x2190 . #x21FF))
    ("MathematicalOperators" (#x2200 . #x22FF))
    ("MiscellaneousTechnical" (#x2300 . #x23FF))
    ("ControlPictures" (#x2400 . #x243F))
    ("OpticalCharacterRecognition" (#x2440 . #x245F))
    ("EnclosedAlphanumerics" (#x2460 . #x24FF))
    ("BoxDrawing" (#x2500 . #x257F))
    ("BlockElements" (#x2580 . #x259F))
    ("GeometricShapes" (#x25A0 . #x25FF))
    ("MiscellaneousSymbols" (#x2600 . #x26FF))
    ("Dingbats" (#x2700 . #x27BF))
    ("BraillePatterns" (#x2800 . #x28FF))
    ("CJKRadicalsSupplement" (#x2E80 . #x2EFF))
    ("KangxiRadicals" (#x2F00 . #x2FDF))
    ("IdeographicDescriptionCharacters" (#x2FF0 . #x2FFF))
    ("CJKSymbolsandPunctuation" (#x3000 . #x303F))
    ("Hiragana" (#x3040 . #x309F))
    ("Katakana" (#x30A0 . #x30FF))
    ("Bopomofo" (#x3100 . #x312F))
    ("HangulCompatibilityJamo" (#x3130 . #x318F))
    ("Kanbun" (#x3190 . #x319F))
    ("BopomofoExtended" (#x31A0 . #x31BF))
    ("EnclosedCJKLettersandMonths" (#x3200 . #x32FF))
    ("CJKCompatibility" (#x3300 . #x33FF))
    ("CJKUnifiedIdeographsExtensionA" (#x3400 . #x4DB5))
    ("CJKUnifiedIdeographs" (#x4E00 . #x9FFF))
    ("YiSyllables" (#xA000 . #xA48F))
    ("YiRadicals" (#xA490 . #xA4CF))
    ("HangulSyllables" (#xAC00 . #xD7A3))
    ("PrivateUse" (#xE000 . #xF8FF) (#xF0000 . #xFFFFD) (#x100000 . #x10FFFD))
    ("PrivateUseArea" (#xE000 . #xF8FF))
    ("SupplementaryPrivateUseAreaA" (#xF0000 . #xFFFFD))
    ("SupplementaryPrivateUseAreaB" (#x100000 . #x10FFFD))
    ("CJKCompatibilityIdeographs" (#xF900 . #xFAFF))
    ("AlphabeticPresentationForms" (#xFB00 . #xFB4F))
    ("ArabicPresentationFormsA" (#xFB50 . #xFDFF))
    ("CombiningHalfMarks" (#xFE20 . #xFE2F))
    ("CJKCompatibilityForms" (#xFE30 . #xFE4F))
    ("SmallFormVariants" (#xFE50 . #xFE6F))
    ("ArabicPresentationFormsB" (#xFE70 . #xFEFE))
    ("HalfwidthandFullwidthForms" (#xFF00 . #xFFEF))
    ("Specials" (#xFFF0 . #xFFFD))
    ("OldItalic" (#x10300 . #x1032F))
    ("Gothic" (#x10330 . #x1034F))
    ("Deseret" (#x10400 . #x1044F))
    ("ByzantineMusicalSymbols" (#x1D000 . #x1D0FF))
    ("MusicalSymbols" (#x1D100 . #x1D1FF))
    ("MathematicalAlphanumericSymbols" (#x1D400 . #x1D7FF))
    ("CJKUnifiedIdeographsExtensionB" (#x20000 . #x2A6D6))
    ("CJKCompatibilityIdeographsSupplement" (#x2F800 . #x2FA1F))
    ("Tags" (#xE0000 . #xE007F)))
  "XSD/XPath \\p{IsXxx} BLOCK ranges, as DATA — the single definition
   shared by the native predicate below and the PCRE2 class strings in
   pcre2-ffi.lisp, on the same principle as +NAME-START-CHAR-RANGES+:
   a table written twice is two things to keep in step.

   A BLOCK IS A RANGE OF CODE POINTS, NOT A SET OF ASSIGNED
   CHARACTERS. CHAR-IN-BLOCK-P used to answer via
   CL-UNICODE:HAS-PROPERTY, which resolves the SCRIPT of a character —
   so U+0530, the first code point of the Armenian block and
   unassigned, has no script and was reported OUTSIDE IsArmenian.
   XSD Part 2 Appendix F defines the block escapes over the block
   ranges, unassigned code points included, so the range table is the
   correct authority and cl-unicode is not.

   Invisible until 2026-08-20 because :pcre2 was the default backend
   and carried these exact ranges already (it is why it answered
   correctly); only :native and :thompson consulted cl-unicode, and
   :auto routing is what first sent the gate's own block-boundary
   tests down that path.")

(defun %block-ranges (block-name)
  "(values ranges name): the code-point ranges BLOCK-NAME names, or NIL
   when the table does not know it, and the name with its `Is` prefix and
   spaces removed — the work CHAR-IN-BLOCK-P did per CHARACTER, done once
   per test by CHAR-PROPERTY-TEST."
  (let ((name (if (and (> (length block-name) 2)
                       (string= block-name "Is" :end1 2))
                  (subseq block-name 2)
                  block-name)))
    ;; Strip whitespace from name (XPath allows spaces inside)
    (setf name (remove #\Space name))
    ;; The TABLE KEY also drops `_` and `-`, compared case-insensitively —
    ;; PCRE2-BLOCK-RANGE's key over the table this one was derived from.
    ;; The XSD spelling `IsArabicPresentationForms-A` found nothing here and
    ;; fell through to cl-unicode, which knows no such property: XSLT 3.0
    ;; regex-syntax-0291/0295 in the no-PCRE2 image (C4, 2026-09-15), where
    ;; :pcre2 had answered it in every image with the library. Then any
    ;; pre-rename name maps onto the current one (keyed on the same form, so
    ;; `Is Combining Marks for Symbols` resolves too).
    (let* ((key (remove-if (lambda (c) (member c '(#\_ #\-))) name))
           (current (cdr (assoc key +renamed-unicode-blocks+ :test #'string-equal)))
           (ranges (cdr (assoc (or current key) +unicode-block-ranges+ :test #'string-equal))))
      (values ranges name))))

(defvar *cl-unicode-blocks* nil
  "Loose key (letters and digits, downcased) -> the name of that block in
   CL-UNICODE:CODE-BLOCKS, built on first use (%CL-UNICODE-BLOCK).")

(defun %cl-unicode-block (name)
  "The name of the block cl-unicode knows as NAME, compared by letters and
   digits only, ignoring case (`EmoticonS', `Latin_1-Supplement'), or NIL:
   for an `Is' name heddle's own table does not hold.

   A BLOCK, NOT ANY PROPERTY. This asked CL-UNICODE:HAS-PROPERTY until
   2026-10-16, which answers for scripts and binary properties as well, so
   `\\p{IsLatin}' (the script) and `\\p{IsAlphabetic}' were accepted. XSD
   Part 2 Appendix F's charProp is IsCategory or IsBlock, and nothing else;
   Saxon refuses them, as does swift-heddle."
  (flet ((key (s) (string-downcase (remove-if-not #'alphanumericp s))))
    (let ((table (or *cl-unicode-blocks*
                     (setf *cl-unicode-blocks*
                           (let ((h (make-hash-table :test 'equal)))
                             (dolist (b (cl-unicode:code-blocks) h)
                               (setf (gethash (key b) h) b)))))))
      (values (gethash (key name) table)))))

(defun char-in-block-p (char block-name)
  "Test if CHAR belongs to a Unicode block.
   BLOCK-NAME may have 'Is' prefix (stripped automatically)."
  (multiple-value-bind (ranges name) (%block-ranges block-name)
    (if ranges
        (let ((cp (char-code char)))
          (loop for (lo . hi) in ranges thereis (<= lo cp hi)))
        ;; Not in the table: a block cl-unicode knows, and only a block
        ;; (%CL-UNICODE-BLOCK)
        (let ((block (%cl-unicode-block name)))
          (and block (string= (cl-unicode:code-block char) block))))))

;;; ===================================================================
;;; Tests that cost nothing per character
;;; ===================================================================
;;;
;;; CL-UNICODE:HAS-PROPERTY parses its property NAME on every call: about
;;; 5 KB consed per character (2026-10-09). Every \p{…}, \w and \d test
;;; called it per character, so a grouped scan of `(\w|\w\w)=…` spent a
;;; third of its time allocating, the rest in the lookup. Each test now
;;; resolves its name ONCE, when it is built:
;;;
;;; - a general category reads CL-UNICODE:GENERAL-CATEGORY, which conses
;;;   nothing, and compares it to the name: the first letter for a major
;;;   class, all of it for a subclass. The comparison ignores case, because
;;;   the surrogates' category comes back "CS".
;;; - a block reads its ranges, found once.
;;; - and every test answers ASCII from a 128-bit table, filled at build
;;;   time BY THE ORIGINAL PREDICATE, so ASCII cannot disagree with it.
;;;
;;; The tests compare the new predicates with HAS-PROPERTY over every code
;;; point, for every category name.

(defparameter +general-categories+
  '("L" "Lu" "Ll" "Lt" "Lm" "Lo" "M" "Mn" "Mc" "Me" "N" "Nd" "Nl" "No"
    "P" "Pc" "Pd" "Ps" "Pe" "Pi" "Pf" "Po" "Z" "Zs" "Zl" "Zp"
    "S" "Sm" "Sc" "Sk" "So" "C" "Cc" "Cf" "Co" "Cn" "Cs")
  "The general category names whose test reads GENERAL-CATEGORY.")

;;; -------------------------------------------------------------------
;;; A category per code point, by table
;;; -------------------------------------------------------------------
;;;
;;; CL-UNICODE:GENERAL-CATEGORY conses nothing, but it is a tree lookup,
;;; about 80 ns, and outside ASCII every \p{…}, \w and \d test made it per
;;; character. Once the allocation was gone it was the larger half of a
;;; grouped scan's time over Greek or CJK text. So a category is a small ID
;;; here: one byte per code point, in a 64 KB table per Unicode PLANE, each
;;; built once per image (about 10 ms) from GENERAL-CATEGORY itself, the
;;; first time a character of that plane is tested. Text touches plane 0, and
;;; perhaps 1 or 2, so most planes are never built. A test is a mask of the
;;; IDs it accepts: an array read and a LOGBITP, about 4 ns.
;;;
;;; EXACT BY CONSTRUCTION, or not used. The IDs are the 30 categories
;;; cl-unicode answers with, compared ignoring case as the tests always did
;;; (the surrogates' "CS"). Should cl-unicode answer any other name in a
;;; plane, that plane is :UNAVAILABLE and its characters map to
;;; +UNKNOWN-CATEGORY+, which no mask accepts. That differs from the old
;;; string comparison only for a category name not in the list, and the
;;; tests check every code point for that.

(defparameter +category-names+
  #("Lu" "Ll" "Lt" "Lm" "Lo" "Mn" "Mc" "Me" "Nd" "Nl" "No" "Pc" "Pd" "Ps" "Pe" "Pi" "Pf" "Po"
    "Zs" "Zl" "Zp" "Sm" "Sc" "Sk" "So" "Cc" "Cf" "Cs" "Co" "Cn"))

(defconstant +unknown-category+ 31
  "The ID of a category name not in +CATEGORY-NAMES+; no mask has its bit.")

(defvar *category-planes* (make-array 17 :initial-element nil)
  "Per Unicode plane, a (SIMPLE-ARRAY (UNSIGNED-BYTE 8) (65536)) of category
   IDs once built, or :UNAVAILABLE.")

(defvar *category-planes-lock* (host:make-mutex :name "heddle category planes"))

(defun %category-plane (plane)
  "Plane PLANE's ID table, built on first use."
  (or (svref *category-planes* plane)
      (host:with-mutex (*category-planes-lock*)
        (or (svref *category-planes* plane)
            (let ((table (make-array #x10000 :element-type '(unsigned-byte 8)))
                  (base (* plane #x10000))
                  (last-name nil) (last-id 0))
              (dotimes (offset #x10000)
                ;; asked by code point: CCL has no character for a surrogate
                (let ((name (cl-unicode:general-category (+ base offset))))
                  ;; the same string object for a category each time: a run of
                  ;; one category costs one comparison
                  (unless (eq name last-name)
                    (setf last-name name
                          last-id (or (position name +category-names+ :test #'string-equal)
                                      (return-from %category-plane
                                        (setf (svref *category-planes* plane) :unavailable)))))
                  (setf (aref table offset) last-id)))
              (host:barrier (:write))
              (setf (svref *category-planes* plane) table))))))

(declaim (inline %category-id))

(defun %category-id (char)
  "CHAR's category ID, from its plane's table."
  (let* ((code (char-code char))
         (table (or (svref *category-planes* (ash code -16)) (%category-plane (ash code -16)))))
    (if (eq table :unavailable)
        +unknown-category+
        (aref (the (simple-array (unsigned-byte 8) (#x10000)) table) (logand code #xFFFF)))))

(defun %category-mask (name)
  "The IDs general category NAME accepts, as a bit mask: a subclass's one,
   or every subclass of a major class (its first letter, ignoring case)."
  (let ((mask 0))
    (dotimes (id (length +category-names+) mask)
      (let ((category (svref +category-names+ id)))
        (when (if (= (length name) 1)
                  (char-equal (char category 0) (char name 0))
                  (string-equal category name))
          (setf mask (logior mask (ash 1 id))))))))

(defun %category-test (name)
  "A test for general category NAME that conses nothing, or NIL when NAME
   is not one of +GENERAL-CATEGORIES+."
  (when (member name +general-categories+ :test #'string=)
    (let ((mask (%category-mask name)))
      (declare (type (unsigned-byte 32) mask))
      (lambda (c) (logbitp (%category-id c) mask)))))

(defun %ascii-accelerated (test)
  "TEST, answering ASCII from a table TEST itself fills, one character at a
   time as it is first asked: 0 not yet known, 1 no, 2 yes. Filled lazily,
   because filling all 128 up front cost every compile 128 calls of the
   slow predicate per test, and 128 HAS-PROPERTY calls (~5 KB each) for a
   name only cl-unicode knows: the QT3 fn/replace set in gate order rose
   from 4.4 to 5.6 MB (2026-10-09). A race fills an entry twice with the
   same answer."
  (let ((table (make-array 128 :element-type '(unsigned-byte 2) :initial-element 0)))
    (lambda (c)
      (let ((code (char-code c)))
        (if (< code 128)
            (let ((known (aref table code)))
              (if (zerop known)
                  (let ((answer (funcall (the function test) c)))
                    (setf (aref table code) (if answer 2 1))
                    answer)
                  (= known 2)))
            (funcall (the function test) c))))))

;;; Tests SHARED by name. A test is a pure function of its name, so the image
;;; builds one per name and every pattern, compile and validation shares it:
;;; per compile, a test cost a closure and a table, and the cold QT3 sets
;;; compile thousands of patterns.

(defvar *class-tests* (host:make-hash-table* :test 'equal :synchronized t)
  "(kind name negated) → the shared test.")

(defmacro %shared-test (key &body build)
  "The test KEY names, built by BUILD the first time. A race builds two and
   keeps either: equal tests."
  (let ((k (gensym "KEY")))
    `(let ((,k ,key))
       (or (gethash ,k *class-tests*)
           (setf (gethash ,k *class-tests*) (progn ,@build))))))

(defun char-property-test (name negated-p)
  "Return a predicate function for \\p{NAME} or \\P{NAME}.
   Handles both general categories (Lu, Nd) and blocks (IsBasicLatin).
   The name is resolved here, once — see the section above — and the test
   is shared by every pattern that names it (%SHARED-TEST)."
  (%shared-test (list :property name (and negated-p t))
    (%char-property-test name negated-p)))

(defun %char-property-test (name negated-p)
  (let* ((is-block (and (> (length name) 2)
                        (or (string= name "Is" :end1 2)
                            ;; Block names are typically multi-word
                            (find #\Space name))))
         (base (if is-block
                   (multiple-value-bind (ranges stripped) (%block-ranges name)
                     (if ranges
                         (lambda (c)
                           (let ((cp (char-code c)))
                             (loop for (lo . hi) in ranges thereis (<= lo cp hi))))
                         ;; another block cl-unicode knows, and nothing
                         ;; else: not a script, not a binary property
                         (let ((block (or (%cl-unicode-block stripped)
                                          (error "no Unicode block named ~s" stripped))))
                           (lambda (c) (string= (cl-unicode:code-block c) block)))))
                   ;; a general category, and nothing else (XSD's IsCategory)
                   (or (%category-test name)
                       (error "~s is not a general category" name)))))
    (%ascii-accelerated
     (if negated-p
         (lambda (c) (not (funcall base c)))
         base))))

;;; ===================================================================
;;; XML character classes
;;; ===================================================================

(defparameter +name-start-char-ranges+
  '((#x3A . #x3A) (#x41 . #x5A) (#x5F . #x5F) (#x61 . #x7A)
    (#xC0 . #xD6) (#xD8 . #xF6) (#xF8 . #x2FF)
    (#x370 . #x37D) (#x37F . #x1FFF) (#x200C . #x200D)
    (#x2070 . #x218F) (#x2C00 . #x2FEF) (#x3001 . #xD7FF)
    (#xF900 . #xFDCF) (#xFDF0 . #xFFFD) (#x10000 . #xEFFFF))
  "XML NameStartChar, verbatim from the XML 1.0 5th edition grammar.

   \\i is defined as this production, NOT as Unicode \\p{L}. The two
   differ in both directions — \\p{L} admits letters outside these
   ranges and excludes `_` and `:` — and both backends approximated it
   as `\\p{L}_:`, which is what regex-syntax-0986 measures.

   Held as DATA so the predicate below and the PCRE2 class string share
   one definition; an approximation written twice is two things to keep
   in step.")

(defparameter +name-char-extra-ranges+
  '((#x2D . #x2E) (#x30 . #x39) (#xB7 . #xB7)
    (#x300 . #x36F) (#x203F . #x2040))
  "What NameChar adds to NameStartChar: '-' '.' digits, and the
   combining/extender ranges.")

(defun char-in-ranges-p (char ranges)
  (let ((cp (char-code char)))
    (loop for (lo . hi) in ranges thereis (<= lo cp hi))))

(defun xml-initial-name-char-p (char)
  "True if CHAR is an XML initial name character (NameStartChar)."
  (char-in-ranges-p char +name-start-char-ranges+))

(defun xml-name-char-p (char)
  "True if CHAR is an XML name character (NameChar)."
  (or (xml-initial-name-char-p char)
      (char-in-ranges-p char +name-char-extra-ranges+)))

(defun xml-class-test (kind &optional negated)
  "Return a predicate for XML character class \\i, \\I, \\c, \\C.

   NEGATION ARRIVES AS A FLAG, never as the case of KIND — see the
   2026-08-20 note in SHORTHAND-TEST for the bug that taught this."
  (let ((base (ecase kind
                (:i #'xml-initial-name-char-p)
                (:c #'xml-name-char-p))))
    (if negated
        (lambda (c) (not (funcall base c)))
        base)))

;;; ===================================================================
;;; Shorthand character classes
;;; ===================================================================

(defun xpath-whitespace-p (char)
  "XPath \\s: space, tab, newline, carriage return. NOT form-feed."
  (member char '(#\Space #\Tab #\Newline #\Return) :test #'char=))

(defun xpath-digit-p (char)
  "XPath \\d: Unicode decimal digit (\\p{Nd})."
  (= (%category-id char) 8))            ; Nd in +CATEGORY-NAMES+

(defparameter +non-word-mask+ (logior (%category-mask "P") (%category-mask "Z") (%category-mask "C"))
  "The category IDs XPath's \\w excludes.")

(defun xpath-word-p (char)
  "XPath \\w: [^\\p{P}\\p{Z}\\p{C}] — not punctuation, separator, or control:
   the first letter of the general category decides all three."
  (not (logbitp (%category-id char) +non-word-mask+)))

;; The core's hook for the dialect's \w (executor.lisp), read by `\b` and
;; `\B`; and what was worked out before it was set is worked out again.
(setf *xpath-word-test* #'xpath-word-p
      *context-kinds-ascii* nil
      *context-charsets* nil)

(defun shorthand-test (kind &optional negated)
  "Return a predicate for shorthand class \\d \\D \\s \\S \\w \\W.

   NEGATION IS A FLAG. It used to be the CASE of KIND — (:d ...) and
   (:D ...) as separate ECASE clauses — which cannot work, because CL's
   reader upcases and :d and :D are one keyword. The ECASE therefore
   had duplicate keys, the first clause always won, and \\D \\S \\W
   silently behaved as \\d \\s \\w for the whole life of the native
   engine. ECASE could not complain: it never saw an unhandled key,
   only an unreachable clause.

   Invisible until 2026-08-20 because :pcre2 was the default backend
   and translates these escapes to PCRE2's own classes; only :native
   and :thompson ran this code, and nothing compared them on a negated
   shorthand until :auto routing sent the gate's own gap tests here."
  (%shared-test (list :shorthand kind (and negated t))
    (%shorthand-test kind negated)))

(defun %shorthand-test (kind negated)
  (let ((base (ecase kind
                (:d #'xpath-digit-p)
                (:s #'xpath-whitespace-p)
                (:w #'xpath-word-p))))
    (%ascii-accelerated
     (if negated
         (lambda (c) (not (funcall base c)))
         base))))

;;; ===================================================================
;;; Case folding
;;; ===================================================================

(defmethod char-node-test ((node rx-property) case-insensitive)
  (declare (ignore case-insensitive))
  (char-property-test (rx-property-name node) (rx-property-negated-p node)))

(defmethod char-node-test ((node rx-xml-class) case-insensitive)
  (declare (ignore case-insensitive))
  (xml-class-test (rx-xml-class-kind node) (rx-xml-class-negated-p node)))

(defmethod char-node-test ((node rx-shorthand) case-insensitive)
  (declare (ignore case-insensitive))
  (shorthand-test (rx-shorthand-kind node) (rx-shorthand-negated-p node)))

(defun case-fold-char (char)
  "The fold the i flag compares characters by: CHAR's code point in the
   table *CASE-FOLD-PROVIDER* answers, read at each call, or CHAR when the
   table does not move it; with no provider, cl-unicode's lowercase mapping
   (UCD 13.0)."
  (let ((provider *case-fold-provider*))
    (if provider
        (let ((folded (gethash (char-code char) (the hash-table (funcall (the function provider))))))
          ;; a fold to a code with no character (a surrogate, on CCL)
          ;; leaves CHAR
          (or (and folded (code-char folded)) char))
        (cl-unicode:lowercase-mapping char))))

(defun char-equal-case-fold (a b)
  "True if characters A and B are equal under Unicode case folding."
  (char= (case-fold-char a) (case-fold-char b)))

;;; ===================================================================
;;; Charsets of the dialect's nodes (charset.lisp)
;;; ===================================================================
;;;
;;; Each mirrors the node's test exactly. A general category comes from ONE
;;; scan of every code point with CL-UNICODE:GENERAL-CATEGORY, the call the
;;; tests make, keyed as they compare (ignoring case, so the surrogates'
;;; "CS" is Cs). A block comes from %BLOCK-RANGES, as its test does. A name
;;; only cl-unicode's HAS-PROPERTY answers has NO charset (%SCANNED-CHARSET):
;;; scanning it would cost gigabytes, and per-character keys are exact.

(defvar *category-charsets* nil
  "Upcased category name (\"LU\", and a major class \"L\") → its charset.")

(defvar *scanned-charsets* (make-hash-table :test 'equal)
  "A property name answered by HAS-PROPERTY → the charset of that predicate.")

(defvar *charset-lock* (host:make-mutex :name "heddle unicode charsets"))

(defun %category-charsets ()
  (or *category-charsets*
      (host:with-mutex (*charset-lock*)
        (or *category-charsets*
            ;; Runs are found by the NAME OBJECT, which GENERAL-CATEGORY
            ;; returns the same for a category each time: one key per run, not
            ;; one upcased string per code point. The first cut made 1.1
            ;; million of those, 35 MB once per image, and a gate with every
            ;; regex warm from the start saw it as 245 MB on its first pass
            ;; (2026-10-09).
            (let ((pairs (make-hash-table :test 'equal)) (run-start 0) (run-name nil) (run-key nil))
              (flet ((close-run (end)
                       (when run-key
                         (push (cons run-start end) (gethash run-key pairs))
                         (push (cons run-start end) (gethash (subseq run-key 0 1) pairs)))))
                (dotimes (code +code-point-limit+)
                  ;; asked by code point: CCL has no character for a surrogate
                  (let ((name (cl-unicode:general-category code)))
                    (unless (eq name run-name)
                      (let ((key (string-upcase name)))
                        (unless (equal key run-key)
                          (close-run (1- code))
                          (setf run-start code run-key key)))
                      (setf run-name name))))
                (close-run (1- +code-point-limit+)))
              (let ((table (make-hash-table :test 'equal)))
                (maphash (lambda (k v) (setf (gethash k table) (charset-from-pairs v))) pairs)
                (setf *category-charsets* table)))))))

(defun %category-charset (name)
  (or (gethash (string-upcase name) (%category-charsets)) +empty-charset+))

(defun %scanned-charset (key predicate)
  "NIL: a name only cl-unicode's HAS-PROPERTY answers has no charset. Its
   test asks HAS-PROPERTY per character, about 5 KB consed per call, so
   scanning every code point would cost gigabytes. The pattern keeps
   per-character DFA keys instead, which is exact. KEY and PREDICATE say
   what a scan would have used."
  (declare (ignore key predicate))
  nil)

(defun property-charset (name)
  "The charset of \\p{NAME}, decided as CHAR-PROPERTY-TEST decides its test."
  (let ((is-block (and (> (length name) 2)
                       (or (string= name "Is" :end1 2) (find #\Space name)))))
    (if is-block
        (multiple-value-bind (ranges stripped) (%block-ranges name)
          (if ranges
              (charset-from-pairs (copy-list ranges))
              (%scanned-charset (list :property stripped)
                                (lambda (c) (cl-unicode:has-property c stripped)))))
        (if (member name +general-categories+ :test #'string=)
            (%category-charset name)
            (%scanned-charset (list :category name) (lambda (c) (char-in-category-p c name)))))))

(defmethod char-node-charset ((node rx-property) case-insensitive)
  (declare (ignore case-insensitive))
  ;; a name with no charset (PROPERTY-CHARSET's NIL) has none negated
  ;; either: complementing "none known" gave every code point, so
  ;; \P{IsEmoticons} keyed its DFA states as if it matched anything
  ;; (wrong answers once warm, since c10e0aa; found 2026-10-09)
  (let ((cs (property-charset (rx-property-name node))))
    (and cs (if (rx-property-negated-p node) (charset-complement cs) cs))))

(defmethod char-node-charset ((node rx-shorthand) case-insensitive)
  (declare (ignore case-insensitive))
  (let ((cs (ecase (rx-shorthand-kind node)
              (:d (%category-charset "Nd"))
              (:s (charset-of-codes (mapcar #'char-code '(#\Space #\Tab #\Newline #\Return))))
              (:w (charset-complement (charset-union (%category-charset "P") (%category-charset "Z")
                                                     (%category-charset "C")))))))
    (if (rx-shorthand-negated-p node) (charset-complement cs) cs)))

(defmethod char-node-charset ((node rx-xml-class) case-insensitive)
  (declare (ignore case-insensitive))
  (let ((cs (ecase (rx-xml-class-kind node)
              (:i (charset-from-pairs (copy-tree +name-start-char-ranges+)))
              (:c (charset-from-pairs (append (copy-tree +name-start-char-ranges+)
                                              (copy-tree +name-char-extra-ranges+)))))))
    (if (rx-xml-class-negated-p node) (charset-complement cs) cs)))

;;; ===================================================================
;;; cl-unicode's one-time initialisation, paid at load
;;; ===================================================================
;;;
;;; cl-unicode builds its property data lazily: the first HAS-PROPERTY
;;; call conses about 3.5 MB. A cost paid once per image belongs to no one
;;; match. But it fell on whichever regex first asked, and cl-xml's QT3
;;; consing ceilings charge it to a SET. While heddle validated \p{Nd} through
;;; HAS-PROPERTY, an early set paid it. Once categories read GENERAL-CATEGORY
;;; (710d8a8), the first HAS-PROPERTY waited for fn/replace's \p{IsEmoticons},
;;; a block heddle's table does not hold. In gate order that put fn/replace at
;;; 5.55 MB against a 5.0 ceiling (2026-10-09). Paid at load instead, no set
;;; carries it: fn/replace 4.29, as 8993526 (4.35).

(defvar *warm-unicode-at-load* t
  "When true as heddle/xpath loads, WARM-UNICODE runs then. Bind or set it
   NIL before loading to defer cl-unicode's initialisation to first use.")

(defun warm-unicode ()
  "Pay cl-unicode's one-time initialisations now: its property data (a
   category and a block through HAS-PROPERTY), GENERAL-CATEGORY and
   LOWERCASE-MAPPING. Idempotent; run at load (*WARM-UNICODE-AT-LOAD*), and
   callable by a harness that measures per-set allocation."
  (cl-unicode:has-property #\a "Nd")
  (cl-unicode:has-property (code-char #x1F600) "Emoticons")
  (cl-unicode:general-category #\a)
  (cl-unicode:lowercase-mapping #\A)
  (values))

(when *warm-unicode-at-load* (warm-unicode))

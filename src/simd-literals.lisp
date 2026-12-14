;;;; simd-literals.lisp — finding the first of a set of literals: Teddy.
;;;;
;;;; WHY. A pattern that is an alternation of plain literals
;;;; (alpha|bravo|…|walnut, X3/X4 of the baseline) has no prefix or first-
;;;; character prefilter: its literals start with every letter. So the search
;;;; DFA read every character, 1.1 ns each: 108 us over 99 KB of prose that
;;;; holds none of 50 keywords, where Rust's regex, with Teddy, took 53
;;;; (2026-10-10).
;;;;
;;;; WHAT. Teddy (Hyperscan's, as the aho-corasick crate has it). Each literal
;;;; goes to one of 8 buckets; for each of its first W characters (W = 3, or
;;;; the shortest literal's length), a table per nibble of that character
;;;; marks its bucket. NEON narrows sixteen characters to bytes (a code past
;;;; 255 to 255) at each of the W offsets, looks both nibbles up (TBL), and
;;;; ANDs: a lane left with a bucket bit is where a literal of that bucket
;;;; may start. A candidate is verified from a table of the literals by a
;;;; hash of their first W characters, least index first, so the answer is
;;;; the leftmost position any literal matches at and, there, the first
;;;; literal in the alternation: the regex's own leftmost-first answer. Over
;;;; the 99 KB, 6,000 candidates ("qui" begins quince, "fox" foxtrot): 38 us.
;;;;
;;;; WHERE. arm64 with sb-simd (:HEDDLE-SIMD). Elsewhere %MAKE-LITERAL-SET
;;;; makes none and the DFAs search as before; a string not of CHARACTERs
;;;; (a BASE-STRING) is searched a position at a time by the same tables.
;;;;
;;;; WHY A FILE OF ITS OWN. As simd.lisp: forms behind a reader conditional
;;;; for another machine read as nothing here, and the structure editors
;;;; cannot place them.

(in-package #:heddle)

(defvar *literal-set-enabled* t
  "When true, a pattern that is an alternation of plain literals searches
   for them with a literal set (simd-literals.lisp), where NEON is. NIL
   leaves it to the DFAs.")

(defconstant +literal-set-max+ 256
  "The most literals a set holds; past it the buckets say little.")

(defconstant +literal-set-hash-size+ 1024)

(defstruct (literal-set (:conc-name ls-))
  ;; the literals, in alternation order, each a (SIMPLE-ARRAY CHARACTER (*))
  (lits #() :type simple-vector)
  ;; whether group 1 is the whole match
  (group nil)
  ;; how many leading characters the buckets and the hash read: 1 to 3
  (width 3 :type (integer 1 3))
  ;; per hash of a literal's first WIDTH characters, the indices of the
  ;; literals with it, least first, or NIL
  (prefix #() :type simple-vector)
  ;; per offset 0..2, the bucket bits by low and by high nibble (16 bytes
  ;; each), and their AND per byte for the scalar test (256 bytes each);
  ;; the offsets at and past WIDTH are never read
  (lo #() :type simple-vector)
  (hi #() :type simple-vector)
  (byte-masks #() :type simple-vector)
  ;; the same literals as UTF-8 octets, an OCTET-SET, made the first time
  ;; octets are searched (%LS-OCTET-SET)
  (octets :unbuilt))

(declaim (inline %ls-hash))
(defun %ls-hash (width a b c)
  "The prefix hash of the characters with codes A, B, C (those past WIDTH
   ignored)."
  (declare (type (integer 1 3) width) (type fixnum a b c))
  (logand (logxor a
                  (if (>= width 2) (ash b 3) 0)
                  (if (>= width 3) (logxor (ash c 6) (ash c -4)) 0))
          (1- +literal-set-hash-size+)))

(defun %make-literal-set (strings group)
  "A LITERAL-SET for STRINGS (non-empty, in alternation order), or NIL:
   with no NEON here, or with too many."
  #-(and heddle-simd arm64) (declare (ignore strings group))
  #-(and heddle-simd arm64) nil
  #+(and heddle-simd arm64)
  (when (and (<= 2 (length strings) +literal-set-max+) (every #'plusp (mapcar #'length strings)))
    (let* ((lits (map 'simple-vector (lambda (s) (coerce s '(simple-array character (*)))) strings))
           (width (min 3 (reduce #'min (map 'list #'length lits))))
           (lo (coerce (loop repeat 3 collect (make-array 16 :element-type '(unsigned-byte 8) :initial-element 0))
                       'simple-vector))
           (hi (coerce (loop repeat 3 collect (make-array 16 :element-type '(unsigned-byte 8) :initial-element 0))
                       'simple-vector))
           (prefix (make-array +literal-set-hash-size+ :initial-element nil)))
      (loop for i from (1- (length lits)) downto 0
            for lit = (svref lits i)
            for bit = (ash 1 (mod i 8))
            do (dotimes (k width)
                 ;; its low byte, as %LS-NARROW16 reads the input
                 (let ((c (logand 255 (char-code (char lit k)))))
                   (setf (aref (svref lo k) (logand c 15)) (logior (aref (svref lo k) (logand c 15)) bit)
                         (aref (svref hi k) (ash c -4)) (logior (aref (svref hi k) (ash c -4)) bit))))
               (push i (svref prefix (%ls-hash width (char-code (char lit 0))
                                               (if (> (length lit) 1) (char-code (char lit 1)) 0)
                                               (if (> (length lit) 2) (char-code (char lit 2)) 0)))))
      (make-literal-set
       :lits lits :group group :width width
       :prefix (map 'simple-vector (lambda (l) (and l (coerce l '(simple-array fixnum (*))))) prefix)
       :lo lo :hi hi
       :byte-masks (coerce (loop for k below 3
                                 collect (let ((m (make-array 256 :element-type '(unsigned-byte 8))))
                                           (dotimes (c 256 m)
                                             (setf (aref m c) (logand (aref (svref lo k) (logand c 15))
                                                                      (aref (svref hi k) (ash c -4)))))))
                           'simple-vector)))))

(declaim (inline %ls-verify))
(defun %ls-verify (ls input j end)
  "The least index of a literal of LS at J of INPUT, or NIL: those whose
   first WIDTH characters hash as INPUT's there, compared whole."
  (declare (type literal-set ls) (type simple-string input) (type fixnum j end)
           (optimize speed))
  (let ((width (ls-width ls)))
    (when (<= (+ j width) end)
      (let ((cands (svref (ls-prefix ls)
                          (%ls-hash width (char-code (schar input j))
                                    (if (>= width 2) (char-code (schar input (+ j 1))) 0)
                                    (if (>= width 3) (char-code (schar input (+ j 2))) 0))))
            (lits (ls-lits ls)))
        (when cands
          (loop for li of-type fixnum across (the (simple-array fixnum (*)) cands)
                do (let* ((lit (svref lits li))
                          (n (length (the (simple-array character (*)) lit))))
                     (declare (type (simple-array character (*)) lit))
                     (when (and (<= (+ j n) end)
                                (loop for k of-type fixnum below n
                                      always (char= (schar lit k) (schar input (+ j k)))))
                       (return li)))))))))

(defun %ls-find-scalar (ls input start end)
  "%LITERAL-SET-FIND a position at a time, by the byte masks."
  (declare (type literal-set ls) (type simple-string input) (type fixnum start end))
  (let ((masks (ls-byte-masks ls)) (width (ls-width ls)))
    (flet ((mask (k j)
             (aref (the (simple-array (unsigned-byte 8) (*)) (svref masks k))
                   (logand 255 (char-code (schar input j))))))
      (loop for j of-type fixnum from start to (- end width)
            do (when (plusp (logand (mask 0 j)
                                    (if (>= width 2) (mask 1 (+ j 1)) 255)
                                    (if (>= width 3) (mask 2 (+ j 2)) 255)))
                 (let ((li (%ls-verify ls input j end)))
                   (when li (return-from %ls-find-scalar (values j li)))))))
    nil))

#+(and heddle-simd arm64)
(defmacro %ls-narrow16 (input i)
  "Sixteen characters of INPUT from I as bytes: each code's low byte. Not
   saturated at 255: that sent every Greek or CJK character to one byte,
   and every position of such text was a candidate (2026-10-10).

   Four UNCHECKED loads (%NEON-CHARS): INPUT is a (SIMPLE-ARRAY CHARACTER
   (*)) and I + 16 within it, which %LS-FIND-NEON's loop sees to."
  `(sb-simd-neon:u8.16-from-u16.8-hi
    (sb-simd-neon:u8.16-from-u16.8
     (sb-simd-neon:u16.8-from-u32.4-hi
      (sb-simd-neon:u16.8-from-u32.4 (%neon-chars ,input ,i))
      (%neon-chars ,input (+ ,i 4))))
    (sb-simd-neon:u16.8-from-u32.4-hi
     (sb-simd-neon:u16.8-from-u32.4 (%neon-chars ,input (+ ,i 8)))
     (%neon-chars ,input (+ ,i 12)))))

#+(and heddle-simd arm64)
(defmacro %ls-lanes (w base)
  "Each lane of the four set in W, a 32-bit word of the candidate mask,
   lowest first: the candidate at BASE + lane, verified; the first that
   holds returns from %LS-FIND-NEON."
  `(let ((w ,w))
     (declare (type (unsigned-byte 32) w))
     (loop while (plusp w)
           do (let ((lane (ash (1- (integer-length (logand w (- w)))) -3)))
                (declare (type (integer 0 3) lane))
                (setf w (logand w (lognot (ash 255 (* 8 lane)))))
                (let ((li (%ls-verify ls input (+ ,base lane) end)))
                  (when li (return-from %ls-find-neon (values (+ ,base lane) li))))))))

#+(and heddle-simd arm64)
(defun %ls-find-neon (ls input start end)
  "%LITERAL-SET-FIND with NEON: sixteen candidates a step.

   UNCHECKED LOADS (%NEON-CHARS, in %LS-NARROW16; simd-load.lisp says why
   and lists the guards). This routine's two: %LITERAL-SET-FIND, its only
   caller, comes here only for a (SIMPLE-ARRAY CHARACTER (*)) with 0 <=
   START and END <= its length; and the loop runs only while I + 15 +
   WIDTH <= END, a step reading sixteen characters at each of I .. I +
   WIDTH - 1, the last of them at I + WIDTH + 14. Change either and build
   with :HEDDLE-CHECKED-LOADS to try it. The six table loads are once a
   call, by sb-simd's checked accessor."
  (declare (type literal-set ls) (type (simple-array character (*)) input)
           (type fixnum start end) (optimize speed (safety 0)))
  (let* ((lo (ls-lo ls)) (hi (ls-hi ls))
         (l0 (sb-simd-neon:u8.16-aref (the (simple-array (unsigned-byte 8) (*)) (svref lo 0)) 0))
         (h0 (sb-simd-neon:u8.16-aref (the (simple-array (unsigned-byte 8) (*)) (svref hi 0)) 0))
         (l1 (sb-simd-neon:u8.16-aref (the (simple-array (unsigned-byte 8) (*)) (svref lo 1)) 0))
         (h1 (sb-simd-neon:u8.16-aref (the (simple-array (unsigned-byte 8) (*)) (svref hi 1)) 0))
         (l2 (sb-simd-neon:u8.16-aref (the (simple-array (unsigned-byte 8) (*)) (svref lo 2)) 0))
         (h2 (sb-simd-neon:u8.16-aref (the (simple-array (unsigned-byte 8) (*)) (svref hi 2)) 0))
         (nib (sb-simd-neon:u8.16 15))
         (width (ls-width ls))
         (i start))
    (declare (type fixnum i) (type (integer 1 3) width))
    (flet ((buckets (l h b)
             (sb-simd-neon:u8.16-and (sb-simd-neon:u8.16-shuffle l (sb-simd-neon:u8.16-and b nib))
                                     (sb-simd-neon:u8.16-shuffle h (sb-simd-neon:u8.16-shiftr b 4)))))
      (declare (inline buckets))
      ;; the offsets read are those under WIDTH; a block needs WIDTH - 1
      ;; characters after its sixteen
      (loop while (<= (+ i 15 width) end)
            do (let ((r (buckets l0 h0 (%ls-narrow16 input i))))
                 (when (>= width 2)
                   (setf r (sb-simd-neon:u8.16-and r (buckets l1 h1 (%ls-narrow16 input (+ i 1))))))
                 (when (>= width 3)
                   (setf r (sb-simd-neon:u8.16-and r (buckets l2 h2 (%ls-narrow16 input (+ i 2))))))
                 (when (plusp (sb-simd-neon:u8.16-horizontal-max r))
                   (multiple-value-bind (w0 w1 w2 w3) (sb-simd-neon:u32.4-values (sb-simd-neon:u32.4! r))
                     (%ls-lanes w0 i)
                     (%ls-lanes w1 (+ i 4))
                     (%ls-lanes w2 (+ i 8))
                     (%ls-lanes w3 (+ i 12))))
                 (incf i 16))))
    ;; the last few positions
    (%ls-find-scalar ls input i end)))

(defun %literal-set-find (ls input start end)
  "(values position index): the leftmost position in [START, END) of
   INPUT at which a literal of LS matches, and there the least index of one
   that does; NIL when none does."
  (declare (type literal-set ls) (type simple-string input) (type fixnum start end))
  #+(and heddle-simd arm64)
  ;; START and END within INPUT: %LS-FIND-NEON loads unchecked (%NEON-LOAD)
  (when (and (typep input '(simple-array character (*)))
             (<= 0 start) (<= end (length input)))
    (return-from %literal-set-find (%ls-find-neon ls input start end)))
  (%ls-find-scalar ls input start end))

(defstruct (octet-set (:conc-name os-))
  ;; A LITERAL-SET's literals as their UTF-8 octets, for text that is octets
  ;; (%MATCH-P-OCTETS, search-dfa.lisp). Teddy is at home in octets: a
  ;; register holds sixteen of them as they are, where characters are
  ;; narrowed first. Each literal's octets, in the set's order.
  (lits #() :type simple-vector)
  ;; WIDTH, 1 to 3, octets of each literal are read by the buckets and the
  ;; hash, at OFFSETS from its start (%OS-OFFSETS): not always its first
  ;; three, for a multi-octet character's lead octet says little — every
  ;; Greek letter's is CE or CF. Offsets past WIDTH are 0 and unread.
  (width 3 :type (integer 1 3))
  (offsets (make-array 3 :element-type 'fixnum :initial-element 0) :type (simple-array fixnum (3)))
  ;; PREFIX, LO, HI and BYTE-MASKS as LITERAL-SET's, over the octets at
  ;; OFFSETS
  (prefix #() :type simple-vector)
  (lo #() :type simple-vector)
  (hi #() :type simple-vector)
  (byte-masks #() :type simple-vector))

(defun %os-offsets (lits)
  "Where in each of LITS, vectors of UTF-8 octets, an OCTET-SET reads: up to
   three ascending offsets, all inside the shortest. An offset where no
   literal has a lead octet (C0 and up) is taken first, for a lead octet is
   shared by a whole script and says little: with a Greek word's first
   three octets, lead, continuation, lead, nearly every position of Greek
   text was a candidate and a case-insensitive word's 128 spellings shared
   a few hash slots, 314 us over 85 K characters where the old decode took
   113 (2026-10-10). Then the earliest of the rest, to make three."
  (let* ((shortest (reduce #'min (map 'list #'length lits)))
         (plain (loop for k below shortest
                      when (every (lambda (lit) (< (aref lit k) #xC0)) lits) collect k))
         (chosen (subseq plain 0 (min 3 (length plain)))))
    (loop for k below shortest
          while (< (length chosen) (min 3 shortest))
          do (unless (member k chosen) (push k chosen)))
    (sort chosen #'<)))

(defun %make-octet-set (strings)
  "An OCTET-SET of STRINGS' UTF-8 octets, in their order: %MAKE-LITERAL-SET
   over octets, read at %OS-OFFSETS."
  (let* ((lits (map 'simple-vector (lambda (s) (host:string-to-octets s :external-format :utf-8)) strings))
         (offsets (%os-offsets lits))
         (width (length offsets))
         (lo (coerce (loop repeat 3 collect (make-array 16 :element-type '(unsigned-byte 8) :initial-element 0))
                     'simple-vector))
         (hi (coerce (loop repeat 3 collect (make-array 16 :element-type '(unsigned-byte 8) :initial-element 0))
                     'simple-vector))
         (prefix (make-array +literal-set-hash-size+ :initial-element nil)))
    (flet ((at (lit k) (if (< k width) (aref lit (nth k offsets)) 0)))
      (loop for i from (1- (length lits)) downto 0
            for lit = (svref lits i)
            for bit = (ash 1 (mod i 8))
            do (dotimes (k width)
                 (let ((c (at lit k)))
                   (setf (aref (svref lo k) (logand c 15)) (logior (aref (svref lo k) (logand c 15)) bit)
                         (aref (svref hi k) (ash c -4)) (logior (aref (svref hi k) (ash c -4)) bit))))
               (push i (svref prefix (%ls-hash width (at lit 0) (at lit 1) (at lit 2))))))
    (make-octet-set
     :lits lits :width width
     :offsets (make-array 3 :element-type 'fixnum
                            :initial-contents (append offsets (make-list (- 3 width) :initial-element 0)))
     :prefix (map 'simple-vector (lambda (l) (and l (coerce l '(simple-array fixnum (*))))) prefix)
     :lo lo :hi hi
     :byte-masks (coerce (loop for k below 3
                               collect (let ((m (make-array 256 :element-type '(unsigned-byte 8))))
                                         (dotimes (c 256 m)
                                           (setf (aref m c) (logand (aref (svref lo k) (logand c 15))
                                                                    (aref (svref hi k) (ash c -4)))))))
                         'simple-vector))))

(defun %ls-octet-set (ls)
  "LS's literals as an OCTET-SET, made the first time octets are searched
   and published whole, or NIL when one holds U+FFFD, which ill-formed
   octets read as too, so its octets are not the only place it stands
   (%OCTET-SAFE-LITERAL-P). Two threads may both make it: equal sets,
   either kept."
  (declare (type literal-set ls))
  (let ((os (ls-octets ls)))
    (cond ((octet-set-p os) os)
          ((eq os :unsafe) nil)
          ((notevery #'%octet-safe-literal-p (ls-lits ls))
           (setf (ls-octets ls) :unsafe)
           nil)
          (t (let ((made (%make-octet-set (coerce (ls-lits ls) 'list))))
               (host:barrier (:write))
               (setf (ls-octets ls) made))))))

(declaim (inline %os-verify))

(defun %os-verify (os buffer j end width o0 o1 o2)
  "The least index of a literal of OS whose octets stand at J of BUFFER, or
   NIL: those whose octets at the offsets O0, O1, O2 (OS's, WIDTH of them
   read; passed in, for read from OS at each candidate they cost 2 ns of
   its 6) hash as BUFFER's there, compared whole. The caller has J + the
   last offset below END. A literal's octets found in UTF-8 are that
   literal."
  (declare (type octet-set os) (type (simple-array (unsigned-byte 8) (*)) buffer)
           (type fixnum j end o0 o1 o2) (type (integer 1 3) width) (optimize speed (safety 0)))
  (let ((cands (svref (os-prefix os)
                      (%ls-hash width (aref buffer (+ j o0))
                                (if (>= width 2) (aref buffer (+ j o1)) 0)
                                (if (>= width 3) (aref buffer (+ j o2)) 0))))
        (lits (os-lits os)))
    (when cands
      (loop for li of-type fixnum across (the (simple-array fixnum (*)) cands)
            do (let* ((lit (svref lits li))
                      (n (length (the (simple-array (unsigned-byte 8) (*)) lit))))
                 (declare (type (simple-array (unsigned-byte 8) (*)) lit))
                 (when (and (<= (+ j n) end)
                            (loop for k of-type fixnum below n
                                  always (= (aref lit k) (aref buffer (+ j k)))))
                   (return li)))))))

(defmacro %define-octet-set-find (name o0 o1 o2 reach)
  "NAME, an OCTET-SET's search of (OS BUFFER START END) → (values position
   index) or NIL, reading each candidate's octets at the offsets O0, O1, O2
   (forms over OFFSETS and WIDTH), the last of them REACH. Two are made:
   one for the leading octets, its offsets constants, and one for any. One
   function with the offsets as variables cost every step of the ASCII
   search 2 ns of its 5 (2026-10-10).

   UNCHECKED LOADS (%NEON-OCTETS; simd-load.lisp says why and lists the
   guards). The two guards of a function made here: %OCTET-SET-FIND, the
   only caller, has refused a BUFFER that is not simple octets, a START
   below 0 and an END past its length; and the loop runs only while I +
   16 + REACH <= END, a step reading sixteen octets at I + each offset,
   none past REACH, the last of them at I + REACH + 15. Change either
   and build with :HEDDLE-CHECKED-LOADS to try it."
  `(defun ,name (os buffer start end)
     (declare (type octet-set os) (type (simple-array (unsigned-byte 8) (*)) buffer)
              (type fixnum start end) (optimize speed (safety 0)))
     (let* ((width (os-width os))
            (offsets (os-offsets os))
            (o0 ,o0) (o1 ,o1) (o2 ,o2)
            ;; the last octet a candidate's test reads, from its position
            (reach ,reach)
            (i start))
       (declare (ignorable offsets) (type fixnum i o0 o1 o2 reach) (type (integer 1 3) width))
       #+(and heddle-simd arm64)
       (let* ((lo (os-lo os)) (hi (os-hi os))
              (l0 (sb-simd-neon:u8.16-aref (the (simple-array (unsigned-byte 8) (*)) (svref lo 0)) 0))
              (h0 (sb-simd-neon:u8.16-aref (the (simple-array (unsigned-byte 8) (*)) (svref hi 0)) 0))
              (l1 (sb-simd-neon:u8.16-aref (the (simple-array (unsigned-byte 8) (*)) (svref lo 1)) 0))
              (h1 (sb-simd-neon:u8.16-aref (the (simple-array (unsigned-byte 8) (*)) (svref hi 1)) 0))
              (l2 (sb-simd-neon:u8.16-aref (the (simple-array (unsigned-byte 8) (*)) (svref lo 2)) 0))
              (h2 (sb-simd-neon:u8.16-aref (the (simple-array (unsigned-byte 8) (*)) (svref hi 2)) 0))
              (nib (sb-simd-neon:u8.16 15)))
         (flet ((buckets (l h b)
                  (sb-simd-neon:u8.16-and (sb-simd-neon:u8.16-shuffle l (sb-simd-neon:u8.16-and b nib))
                                          (sb-simd-neon:u8.16-shuffle h (sb-simd-neon:u8.16-shiftr b 4)))))
           (declare (inline buckets))
           (macrolet ((lanes (w base)
                        ;; each lane of the four set in W, lowest first: the
                        ;; candidate at BASE + lane, verified
                        `(let ((w ,w))
                           (declare (type (unsigned-byte 32) w))
                           (loop while (plusp w)
                                 do (let ((lane (ash (1- (integer-length (logand w (- w)))) -3)))
                                      (declare (type (integer 0 3) lane))
                                      (setf w (logand w (lognot (ash 255 (* 8 lane)))))
                                      (let ((li (%os-verify os buffer (+ ,base lane) end width o0 o1 o2)))
                                        (when li
                                          (return-from ,',name (values (+ ,base lane) li)))))))))
             ;; a block's sixteen positions read REACH octets past its last
             (loop while (<= (+ i 16 reach) end)
                   do (let ((r (buckets l0 h0 (%neon-octets buffer (+ i o0)))))
                        (when (>= width 2)
                          (setf r (sb-simd-neon:u8.16-and r (buckets l1 h1 (%neon-octets buffer (+ i o1))))))
                        (when (>= width 3)
                          (setf r (sb-simd-neon:u8.16-and r (buckets l2 h2 (%neon-octets buffer (+ i o2))))))
                        (when (plusp (sb-simd-neon:u8.16-horizontal-max r))
                          (multiple-value-bind (w0 w1 w2 w3) (sb-simd-neon:u32.4-values (sb-simd-neon:u32.4! r))
                            (lanes w0 i)
                            (lanes w1 (+ i 4))
                            (lanes w2 (+ i 8))
                            (lanes w3 (+ i 12))))
                        (incf i 16))))))
       ;; the last few positions, and every one where NEON is not
       (let ((masks (os-byte-masks os)))
         (flet ((mask (k j)
                  (aref (the (simple-array (unsigned-byte 8) (*)) (svref masks k)) (aref buffer j))))
           (declare (inline mask))
           (loop for j of-type fixnum from i below (- end reach)
                 do (when (plusp (logand (mask 0 (+ j o0))
                                         (if (>= width 2) (mask 1 (+ j o1)) 255)
                                         (if (>= width 3) (mask 2 (+ j o2)) 255)))
                      (let ((li (%os-verify os buffer j end width o0 o1 o2)))
                        (when li (return-from ,name (values j li))))))))
       nil)))

(%define-octet-set-find %os-find-leading 0 1 2 (1- width))

(%define-octet-set-find %os-find-at (aref offsets 0) (aref offsets 1) (aref offsets 2) (aref offsets (1- width)))

(defun %octet-set-find (os buffer start end)
  "(values position index): the leftmost position in the octets
   BUFFER[START, END) at which a literal of OS stands, and there the least
   index of one that does; NIL when none does. With NEON sixteen positions
   a step, each octet's two nibbles looked up (TBL) at each of the WIDTH
   offsets and ANDed; the last few positions, and every one where NEON is
   not, by the byte masks.

   THE ENTRY GUARD of the two searches below it, whose loads are
   unchecked (%NEON-OCTETS; simd-load.lisp says why and lists the
   guards): an error unless BUFFER is a (SIMPLE-ARRAY (UNSIGNED-BYTE 8)
   (*)), 0 <= START and END <= its length. Nothing else calls them."
  (declare (type octet-set os) (type fixnum start end))
  ;; a simple octet vector with START and END within it, asked here once
  ;; a call: the searches load unchecked (%NEON-LOAD, simd.lisp)
  (unless (and (typep buffer '(simple-array (unsigned-byte 8) (*)))
               (<= 0 start) (<= end (length buffer)))
    (error "%OCTET-SET-FIND: [~S, ~S) is not within a simple octet vector~@[ of ~S~]"
           start end (and (vectorp buffer) (length buffer))))
  (let ((offsets (os-offsets os)) (width (os-width os)))
    ;; the leading octets, as ASCII literals always read: the loop made for
    ;; them
    (if (loop for k below width always (= (aref offsets k) k))
        (%os-find-leading os buffer start end)
        (%os-find-at os buffer start end))))

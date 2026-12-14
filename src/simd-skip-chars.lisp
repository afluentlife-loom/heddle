;;;; simd-skip-chars.lisp — passing the characters of a set, sixteen at a
;;;; time: simd-skip.lisp's skip, for a search over a character string.
;;;;
;;;; WHY. The octet search passes the octets that leave its state where it
;;;; is without stepping through them (simd-skip.lisp, which says why that
;;;; is worth doing). The string search had only a loop that asked a bit a
;;;; character, and only for a search that began idle. So the same miss
;;;; that took 3.8 us over octets took 108 over the string those octets
;;;; decode to: \p{Lu}\p{Lu}\d over 99 KB of prose, 2026-10-10.
;;;;
;;;; WHAT. %SKIP-CHARS finds the first character of a range of a string
;;;; that is not in an OCTET-SKIP's set, reading the set as one of
;;;; characters: its ASCII codes, and with WIDE every character past
;;;; U+007F. In two parts, as %SKIP-OCTETS:
;;;;
;;;;  - %SKIP-CHAR-SIXTEENS, with NEON. A string holds its characters four
;;;;    bytes each, so sixteen of them are four registers. Each is narrowed
;;;;    twice, saturating (UQXTN: four 32-bit codes to four of 16 bits,
;;;;    then eight of those to eight octets), into one register of sixteen
;;;;    octets: an ASCII character's is its code, and any other's is some
;;;;    octet past 127, since a code that does not fit becomes the largest
;;;;    that does. That register is then asked exactly as %SKIP-SIXTEENS
;;;;    asks sixteen octets of a buffer: two table lookups for the ASCII
;;;;    members, the top bit for the rest.
;;;;  - the set's bits, asked a character at a time, from where that
;;;;    stopped: fifteen steps at most where NEON ran, and all of the work
;;;;    where it did not.
;;;;
;;;; As there, the lookups only ever save steps, and the tests ask
;;;; %SKIP-CHAR-SIXTEENS itself how far it went (test-string-skip).
;;;;
;;;; WHO ASKS. search-dfa.lisp's %SEARCH-FORWARD, of the set %OCTET-SKIP-FOR
;;;; made for the state it found itself looping in.
;;;;
;;;; UNCHECKED LOADS. %SKIP-CHAR-SIXTEENS loads by %NEON-CHARS
;;;; (simd-load.lisp, which says why its loads carry no bounds check and
;;;; what stands in the check's place). The guards are two, as that file
;;;; requires of every routine that uses the load:
;;;;
;;;;  1. on entry to %SKIP-CHARS, once a call: an error unless 0 <= START
;;;;     and END <= the string's length; and %SKIP-CHAR-SIXTEENS is called
;;;;     only when the string is a (SIMPLE-ARRAY CHARACTER (*)), which
;;;;     %SKIP-CHARS asks by TYPEP. (The tests call it too, and keep the
;;;;     same bounds.)
;;;;  2. each loop's bound: a step of sixteen runs only while I + 16 <= END
;;;;     (or NEAR, which is at most END), a step of sixty-four only while
;;;;     I + 64 <= END; the bits' loop reads one character, at I < END.
;;;;
;;;; Change either and build with :HEDDLE-CHECKED-LOADS to try it.
;;;;
;;;; WHERE. arm64 with sb-simd (:HEDDLE-SIMD). Anywhere else, and for a
;;;; BASE-STRING, %SKIP-CHAR-SIXTEENS is not asked or passes nothing, and
;;;; the bits do all the work, with the same answers.
;;;;
;;;; WHY A FILE OF ITS OWN. As simd-skip.lisp: a form behind a reader
;;;; conditional for another machine reads as nothing here.

(in-package #:heddle)

(declaim (inline %skip-char-sixteens))

(defun %skip-char-sixteens (skip input start end)
  "An index I in [START, END] of INPUT with every character of [START, I)
   in SKIP's set: as far as whole steps of sixteen members go. Either the
   sixteen characters at I hold one outside the set, or fewer than sixteen
   are left before END. With NEON the first sixty-four characters sixteen
   at a time, then sixty-four a step, as %SKIP-SIXTEENS; without it, START.

   UNCHECKED LOADS (%NEON-CHARS; this file's heading lists the guards, and
   simd-load.lisp says why): 0 <= START and END <= INPUT's length are the
   caller's to have asked, as %SKIP-CHARS does; each loop here runs only
   while the last character its step reads is before END."
  (declare (type octet-skip skip)
           (type (simple-array character (*)) input) (type fixnum start end)
           (ignorable skip input end)
           (optimize speed (safety 0)))
  (let ((i start))
    (declare (type fixnum i))
    #+(and heddle-simd arm64)
    (let ((lo (sb-simd-neon:u8.16-aref (osk-lo skip) 0))
          (hi (sb-simd-neon:u8.16-aref (osk-hi skip) 0))
          (nibble (sb-simd-neon:u8.16 15))
          (zero (sb-simd-neon:u8.16 0))
          ;; an octet past 127, shifted right seven, is 1: kept, it marks
          ;; the character a member, as a bit from the tables does
          (past (sb-simd-neon:u8.16 (if (osk-wide skip) 1 0))))
      (flet ((out (k)
               ;; per character of the sixteen at K: all ones where it is
               ;; not in the set. B is the sixteen as octets: a code under
               ;; 128 itself, any other saturated to an octet past 127
               (let ((b (sb-simd-neon:u8.16-from-u16.8-saturating-hi
                         (sb-simd-neon:u8.16-from-u16.8-saturating
                          (sb-simd-neon:u16.8-from-u32.4-saturating-hi
                           (sb-simd-neon:u16.8-from-u32.4-saturating (%neon-chars input k))
                           (%neon-chars input (+ k 4))))
                         (sb-simd-neon:u16.8-from-u32.4-saturating-hi
                          (sb-simd-neon:u16.8-from-u32.4-saturating (%neon-chars input (+ k 8)))
                          (%neon-chars input (+ k 12))))))
                 (sb-simd-neon:u8.16=
                  (sb-simd-neon:u8.16-or
                   (sb-simd-neon:u8.16-and
                    (sb-simd-neon:u8.16-shuffle lo (sb-simd-neon:u8.16-and b nibble))
                    (sb-simd-neon:u8.16-shuffle hi (sb-simd-neon:u8.16-shiftr b 4)))
                   (sb-simd-neon:u8.16-and (sb-simd-neon:u8.16-shiftr b 7) past))
                  zero))))
        (declare (inline out))
        (block sixteens
          (let ((near (min end (+ i 64))))
            (declare (type fixnum near))
            (loop while (<= (+ i 16) near)
                  do (when (plusp (sb-simd-neon:u8.16-horizontal-max (out i)))
                       (return-from sixteens))
                     (incf i 16)))
          (loop while (<= (+ i 64) end)
                do (when (plusp (sb-simd-neon:u8.16-horizontal-max
                                 (sb-simd-neon:u8.16-or
                                  (sb-simd-neon:u8.16-or (out i) (out (+ i 16)))
                                  (sb-simd-neon:u8.16-or (out (+ i 32)) (out (+ i 48))))))
                     (return))
                   (incf i 64))
          ;; the sixteen of the sixty-four that stopped the loop above, or
          ;; the sixteens left when it ran out of sixty-fours
          (loop while (<= (+ i 16) end)
                do (when (plusp (sb-simd-neon:u8.16-horizontal-max (out i)))
                     (return))
                   (incf i 16)))))
    i))

(defun %skip-char-sixteens-paged (skip input start end)
  "%SKIP-CHAR-SIXTEENS for a SKIP with a page: a character is in the set by
   its ASCII bit, as there, or by its bit in the page. The sixteen are
   narrowed twice, as they stand and less the page's first code: a code
   below the page wraps to one past any octet and saturates, as a code
   past the page does, to an octet no table has. About twice the work a
   sixteen, for text that is otherwise stepped through a character at a
   time (Greek or accented prose under a pattern of capitals, 1.15 ns a
   character, 2026-10-11).

   UNCHECKED LOADS, as %SKIP-CHAR-SIXTEENS: 0 <= START and END <= INPUT's
   length are the caller's to have asked, and each loop runs only while the
   last character its step reads is before END."
  (declare (type octet-skip skip)
           (type (simple-array character (*)) input) (type fixnum start end)
           (ignorable skip input end)
           (optimize speed (safety 0)))
  (let ((i start))
    (declare (type fixnum i))
    #+(and heddle-simd arm64)
    (let ((lo (sb-simd-neon:u8.16-aref (osk-lo skip) 0))
          (hi (sb-simd-neon:u8.16-aref (osk-hi skip) 0))
          (plo (sb-simd-neon:u8.16-aref (the (simple-array (unsigned-byte 8) (16)) (osk-plo skip)) 0))
          (phi (sb-simd-neon:u8.16-aref (the (simple-array (unsigned-byte 8) (16)) (osk-phi skip)) 0))
          (base (sb-simd-neon:u32.4 (osk-page skip)))
          (nibble (sb-simd-neon:u8.16 15))
          (zero (sb-simd-neon:u8.16 0)))
      (flet ((out (k)
               ;; per character of the sixteen at K: all ones where it is
               ;; in neither table
               (let* ((c0 (%neon-chars input k)) (c1 (%neon-chars input (+ k 4)))
                      (c2 (%neon-chars input (+ k 8))) (c3 (%neon-chars input (+ k 12)))
                      (b (sb-simd-neon:u8.16-from-u16.8-saturating-hi
                          (sb-simd-neon:u8.16-from-u16.8-saturating
                           (sb-simd-neon:u16.8-from-u32.4-saturating-hi
                            (sb-simd-neon:u16.8-from-u32.4-saturating c0) c1))
                          (sb-simd-neon:u16.8-from-u32.4-saturating-hi
                           (sb-simd-neon:u16.8-from-u32.4-saturating c2) c3)))
                      (p (sb-simd-neon:u8.16-from-u16.8-saturating-hi
                          (sb-simd-neon:u8.16-from-u16.8-saturating
                           (sb-simd-neon:u16.8-from-u32.4-saturating-hi
                            (sb-simd-neon:u16.8-from-u32.4-saturating (sb-simd-neon:u32.4- c0 base))
                            (sb-simd-neon:u32.4- c1 base)))
                          (sb-simd-neon:u16.8-from-u32.4-saturating-hi
                           (sb-simd-neon:u16.8-from-u32.4-saturating (sb-simd-neon:u32.4- c2 base))
                           (sb-simd-neon:u32.4- c3 base)))))
                 (sb-simd-neon:u8.16=
                  (sb-simd-neon:u8.16-or
                   (sb-simd-neon:u8.16-and
                    (sb-simd-neon:u8.16-shuffle lo (sb-simd-neon:u8.16-and b nibble))
                    (sb-simd-neon:u8.16-shuffle hi (sb-simd-neon:u8.16-shiftr b 4)))
                   (sb-simd-neon:u8.16-and
                    (sb-simd-neon:u8.16-shuffle plo (sb-simd-neon:u8.16-and p nibble))
                    (sb-simd-neon:u8.16-shuffle phi (sb-simd-neon:u8.16-shiftr p 4))))
                  zero))))
        (declare (inline out))
        (loop while (<= (+ i 16) end)
              do (when (plusp (sb-simd-neon:u8.16-horizontal-max (out i)))
                   (return))
                 (incf i 16))))
    i))

(defun %skip-chars (skip input start end)
  "The first index in [START, END) of INPUT, a simple string, whose
   character is not in SKIP's set (its ASCII codes, with WIDE every
   character past them, and the codes of its page if it has one), or END:
   whole steps of sixteen members passed by %SKIP-CHAR-SIXTEENS (or, with a
   page, %SKIP-CHAR-SIXTEENS-PAGED) where INPUT is a string of characters,
   then the character found one at a time by SKIP's bits. A second value,
   for the tests, is how far the sixteens went.

   The first form refuses, with an error, a START below 0 or an END past
   INPUT's length: the sixteens' loads are unchecked, and so, at this
   safety, are the loops here."
  (declare (type octet-skip skip) (type simple-string input) (type fixnum start end)
           (optimize speed (safety 0)))
  (unless (and (<= 0 start) (<= end (length input)))
    (error "%SKIP-CHARS: [~S, ~S) is not within a string of ~S characters"
           start end (length input)))
  (let ((bits (osk-bits skip))
        (wide (osk-wide skip))
        (page (osk-page skip)))
    (declare (type fixnum page))
    (macrolet ((rest-from (type far)
                 `(let ((s input) (far ,far))
                    (declare (type ,type s) (type fixnum far))
                    (let ((i far))
                      (declare (type fixnum i))
                      (loop
                        (when (>= i end) (return (values i far)))
                        (let ((code (char-code (schar s i))))
                          (unless (cond ((< code 128) (= 1 (sbit bits code)))
                                        (wide t)
                                        ((minusp page) nil)
                                        (t (let ((k (- code page)))
                                             (and (<= 0 k 127)
                                                  (= 1 (sbit (the (simple-bit-vector 128) (osk-pbits skip))
                                                             k))))))
                            (return (values i far))))
                        (incf i))))))
      (if (typep input '(simple-array character (*)))
          (rest-from (simple-array character (*))
                     (if (minusp page)
                         (%skip-char-sixteens skip input start end)
                         (%skip-char-sixteens-paged skip input start end)))
          (rest-from simple-string start)))))

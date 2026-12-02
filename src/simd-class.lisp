;;;; simd-class.lisp — finding the first character of a class several at a time.
;;;;
;;;; WHY. A pattern that is one class repeated (\d+, [a-z]+) searches as a
;;;; run of that class (%CLASS-RUN-SPAN, thompson.lisp): skip to the class's
;;;; first character, then take the run. Between \d+'s matches in prose the
;;;; skip is the whole cost: 94 of R05's 144 us, ~0.95 ns a character, one
;;;; character at a time, where Rust's regex took 57 us for the row
;;;; (2026-10-10).
;;;;
;;;; WHAT. %FIND-CHAR (simd.lisp) for a class instead of one character. The
;;;; class's ASCII members as at most four ranges, and when it has members
;;;; past ASCII one more range, everything past it (%CLASS-RANGES); NEON
;;;; tests four characters a register against each range, (C - LO) <= SPAN
;;;; unsigned, sixteen a step. A character in an ASCII range is in the class;
;;;; one past ASCII only may be, and the caller asks the class.
;;;;
;;;; WHERE. arm64 with sb-simd (:HEDDLE-SIMD) only. Without NEON
;;;; %CLASS-RANGES answers NIL and the run is searched a character at a
;;;; time, as before; x86-64 has no unsigned 32-bit compare before AVX-512,
;;;; and no x86 machine here has loaded sb-simd to check one built of
;;;; signed compares, so it has none yet.
;;;;
;;;; WHY A FILE OF ITS OWN. As simd.lisp: forms behind a reader conditional
;;;; for another machine read as nothing here, and the structure editors
;;;; cannot place them.

(in-package #:heddle)

(defconstant +class-ranges-max+ 4
  "The most ranges %FIND-IN-RANGES tests: past that, a class is searched a
   character at a time. \\d, [a-z], \\p{L}, [^,\\s] fit; XPath's \\w, whose
   ASCII members are split by every punctuation mark, does not.")

(defconstant +class-ranges-near+ 8
  "How many characters a class run tests one at a time before it asks
   %FIND-IN-RANGES. Between words the next member is a character or two
   away, and a NEON call to find it cost [a-z]+ over prose 24% and
   [a-zà-ÿ]+ over French 30% (2026-10-10); only a gap longer than this one
   pays for the call.")

(defconstant +class-ranges-probe+ 256
  "How many %FIND-IN-RANGES calls a class run counts before deciding
   whether they pay (%CLASS-RANGES-PROBE, thompson.lisp).")

(defconstant +class-ranges-min-gap+ 16
  "The fewest characters a %FIND-IN-RANGES call must move on average for a
   class run to keep calling it. \\d+ over CJK moves none: every character
   past ASCII is a candidate for a class with members there, so each call
   stopped at the next one and cost the row 11% (2026-10-10).")

(defun %class-ranges (ascii charset)
  "The ranges %FIND-IN-RANGES looks for, for a class whose ASCII members are
   the bits ASCII and whose members are CHARSET: each run of ASCII members,
   and every code past ASCII when CHARSET has one there — as LO, SPAN pairs,
   C in one when (C - LO) mod 2^32 <= SPAN. NIL when there are more than
   +CLASS-RANGES-MAX+, none at all, or no NEON here."
  #-(and heddle-simd arm64) (declare (ignore ascii charset))
  #-(and heddle-simd arm64) nil
  #+(and heddle-simd arm64)
  (let ((ranges '()) (lo nil))
    (declare (type simple-bit-vector ascii) (type charset charset))
    (dotimes (code 129)
      (let ((in (and (< code 128) (= 1 (sbit ascii code)))))
        (cond ((and in (null lo)) (setf lo code))
              ((and (not in) lo) (push (cons lo (- code 1 lo)) ranges) (setf lo nil)))))
    (when (and (plusp (length charset)) (>= (aref charset (1- (length charset))) 128))
      (push (cons 128 (- +code-point-limit+ 1 128)) ranges))
    (and ranges (<= (length ranges) +class-ranges-max+)
         (make-array (* 2 (length ranges)) :element-type '(unsigned-byte 32)
                     :initial-contents (loop for (l . s) in (reverse ranges) collect l collect s)))))

#+(and heddle-simd arm64)
(defmacro %ranges-scan (k)
  "%FIND-IN-RANGES-NEON's loops for K ranges, each range's LO and SPAN in a
   register: sixteen characters a step (four registers, one test for any
   lane), then four. Leaves I at the block holding the hit, or at the tail."
  (let ((los (loop repeat k collect (gensym "LO")))
        (spans (loop repeat k collect (gensym "SPAN"))))
    `(let (,@(loop for l in los for s in spans for r from 0 by 2
                   collect `(,l (sb-simd-neon:u32.4 (aref ranges ,r)))
                   collect `(,s (sb-simd-neon:u32.4 (aref ranges ,(1+ r))))))
       (flet ((hit (v)
                ,(reduce (lambda (a b) `(sb-simd-neon:u32.4-or ,a ,b))
                         (loop for l in los for s in spans
                               collect `(sb-simd-neon:u32.4<= (sb-simd-neon:u32.4- v ,l) ,s)))))
         (declare (inline hit))
         (loop while (<= (+ i 16) end)
               do (when (plusp (sb-simd-neon:u32.4-horizontal-max
                                (sb-simd-neon:u32.4-or
                                 (sb-simd-neon:u32.4-or (hit (%neon-chars input i))
                                                        (hit (%neon-chars input (+ i 4))))
                                 (sb-simd-neon:u32.4-or (hit (%neon-chars input (+ i 8)))
                                                        (hit (%neon-chars input (+ i 12)))))))
                    (return))
                  (incf i 16))
         (loop while (<= (+ i 4) end)
               do (when (plusp (sb-simd-neon:u32.4-horizontal-max (hit (%neon-chars input i))))
                    (return))
                  (incf i 4))))))

#+(and heddle-simd arm64)
(defun %find-in-ranges-neon (ranges input start end)
  "%FIND-IN-RANGES with NEON.

   UNCHECKED LOADS (%NEON-CHARS, in %RANGES-SCAN; simd-load.lisp says why
   and lists the guards). This routine's two: %FIND-IN-RANGES, its only
   caller, refuses with an error an INPUT that is not a (SIMPLE-ARRAY
   CHARACTER (*)), a START below 0 and an END past its length; and
   %RANGES-SCAN's loops run only while the last character a step reads
   is before END (I + 16, I + 4 <= END). Change either and build with
   :HEDDLE-CHECKED-LOADS to try it."
  (declare (type (simple-array (unsigned-byte 32) (*)) ranges)
           (type (simple-array character (*)) input) (type fixnum start end)
           (optimize speed (safety 0)))
  (let ((i start))
    (declare (type fixnum i))
    (case (length ranges)
      (2 (%ranges-scan 1))
      (4 (%ranges-scan 2))
      (6 (%ranges-scan 3))
      (t (%ranges-scan 4)))
    ;; the hit, in the block a step found it in, or the last few characters
    (loop for j of-type fixnum from i below end
          when (let ((code (char-code (schar input j))))
                 (loop for r of-type fixnum from 0 below (length ranges) by 2
                       thereis (<= (logand (- code (aref ranges r)) #xFFFFFFFF) (aref ranges (1+ r)))))
            return j)))

(defun %find-in-ranges (ranges input start end)
  "The first index in [START, END) of INPUT whose code is in one of RANGES
   (%CLASS-RANGES), or NIL. RANGES is only ever made where NEON is, and the
   caller passes a (SIMPLE-ARRAY CHARACTER (*)) with START and END within
   it — asked here, once a call, since the search loads unchecked
   (%NEON-LOAD, simd.lisp)."
  #+(and heddle-simd arm64)
  (progn
    (unless (and (typep input '(simple-array character (*)))
                 (typep start 'fixnum) (typep end 'fixnum)
                 (<= 0 start) (<= end (length input)))
      (error "%FIND-IN-RANGES: [~S, ~S) is not within a character string of ~S"
             start end (length input)))
    (%find-in-ranges-neon ranges input start end))
  #-(and heddle-simd arm64) (declare (ignore ranges input start end))
  #-(and heddle-simd arm64) (error "%FIND-IN-RANGES: no NEON here, so no ranges to search"))

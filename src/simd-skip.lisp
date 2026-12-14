;;;; simd-skip.lisp — passing the octets of a set, sixteen at a time.
;;;;
;;;; WHY. A search DFA's step costs about 1.1 ns a character on an M5, and
;;;; nothing in the step's own loop brings that down: the next state's
;;;; vector cannot be fetched before this one's has arrived, and that wait
;;;; is the step (a walk with every test taken out of it ran no faster,
;;;; 2026-10-10). But most of a search that finds nothing is spent in ONE
;;;; state, the one with no match under way, stepping to itself: of 99 KB
;;;; of prose searched for \p{Lu}\p{Lu}\d, all of it. Those steps need not
;;;; be taken. The octets that leave a state where it is, accepting nothing,
;;;; are a set; the search passes a run of them without stepping, and steps
;;;; again at the first octet outside it. That search took 107 us stepping
;;;; and takes 3.8 passing; Rust's regex, which passes such a run an octet
;;;; at a time, took 30.
;;;;
;;;; WHAT. An OCTET-SKIP is a set of octets: any ASCII codes, and either
;;;; every octet past 127 or none. %SKIP-OCTETS finds the first octet of a
;;;; range that is not in it, in two parts:
;;;;
;;;;  - %SKIP-SIXTEENS, with NEON, passes whole registers of sixteen
;;;;    members by two table lookups (TBL): an octet's low nibble picks a
;;;;    byte holding one bit for each high nibble that completes a member,
;;;;    its high nibble picks that bit, and the two ANDed are zero where the
;;;;    octet is no member. The ASCII high nibbles are eight, so the byte's
;;;;    eight bits; an octet past 127 has no bit, and is a member only by
;;;;    the set's WIDE flag, which keeps the octet's top bit as its mark.
;;;;    It stops at a register that holds an octet outside the set, or with
;;;;    fewer than sixteen octets left.
;;;;  - a bit vector, asked an octet at a time, finds the octet from there:
;;;;    fifteen steps at most where NEON ran, and the whole of the work
;;;;    where it did not.
;;;;
;;;; So the lookups only ever save steps: a table that called a member no
;;;; member would cost time, not a wrong answer. The tests therefore ask
;;;; %SKIP-SIXTEENS itself how far it went (test-octet-skip).
;;;;
;;;; A set with every octet past 127 in it ends its runs at an ASCII octet,
;;;; which is a character's first: a run never ends inside a sequence.
;;;;
;;;; WHO BUILDS ONE. search-dfa.lisp, for a search state (%OCTET-SKIP-FOR),
;;;; and its octet search asks (%SEARCH-FORWARD-OCTETS).
;;;;
;;;; UNCHECKED LOADS. %SKIP-SIXTEENS loads by %NEON-OCTETS (simd-load.lisp,
;;;; which says why its loads carry no bounds check and what stands in the
;;;; check's place). The guards are two, as that file requires of every
;;;; routine that uses the load:
;;;;
;;;;  1. on entry to %SKIP-OCTETS, once a call: an error unless 0 <= START
;;;;     and END <= the buffer's length. %SKIP-SIXTEENS is reached only
;;;;     from there (and from the tests, which keep the same bounds). The
;;;;     buffer's kind is the declaration's, which SAFETY 0 trusts:
;;;;     %SEARCH-FORWARD-OCTETS, the one caller, is typed so and reached
;;;;     only through %MATCH-P-OCTETS, which asks it.
;;;;  2. each loop's bound: a step of sixteen runs only while I + 16 <= END
;;;;     (or NEAR, which is at most END), a step of sixty-four only while
;;;;     I + 64 <= END; the bit vector's loop reads one octet, at I < END.
;;;;
;;;; Change either and build with :HEDDLE-CHECKED-LOADS to try it: every
;;;; load is then sb-simd's checked accessor, and a read past the buffer is
;;;; an error where it happens.
;;;;
;;;; WHERE. The lookups are arm64's, with sb-simd (:HEDDLE-SIMD). x86-64 has
;;;; the same lookup (PSHUFB) and no routine here yet: there, and on every
;;;; other machine, %SKIP-SIXTEENS passes nothing and the bit vector does
;;;; all the work, with the same answers.
;;;;
;;;; WHY A FILE OF ITS OWN. As simd.lisp: forms behind a reader conditional
;;;; for another machine read as nothing here, and the structure editors
;;;; cannot place them.

(in-package #:heddle)

(defstruct (octet-skip (:conc-name osk-)
                       (:constructor %make-octet-skip (bits lo hi wide)))
  "A set of octets for %SKIP-OCTETS to pass: the ASCII codes whose bit is
   set in BITS, and with WIDE every octet past 127. LO and HI are BITS
   again, as the two tables NEON looks an octet up in: LO per low nibble a
   byte with bit H set where the code of high nibble H and that low nibble
   is a member; HI per high nibble H below 8 the byte with only bit H set,
   and zero from 8 up.

   For the string search only (%SKIP-CHARS), a set may have a PAGE: 128
   codes past ASCII, from PAGE up, with a bit each in PBITS, and PLO and
   PHI the same two tables for a code less PAGE. The octet search does not
   read them. -1 for none."
  (bits nil :type (simple-bit-vector 128))
  (lo nil :type (simple-array (unsigned-byte 8) (16)))
  (hi nil :type (simple-array (unsigned-byte 8) (16)))
  (wide nil :type boolean)
  (page -1 :type fixnum)
  (pbits nil)
  (plo nil)
  (phi nil))

(defun make-octet-skip (bits wide)
  "The OCTET-SKIP of the ASCII codes whose bit is set in BITS, a bit vector
   of 128, and with WIDE of every octet past 127."
  (declare (type (simple-bit-vector 128) bits))
  (let ((lo (make-array 16 :element-type '(unsigned-byte 8) :initial-element 0))
        (hi (make-array 16 :element-type '(unsigned-byte 8) :initial-element 0)))
    (dotimes (code 128)
      (when (= 1 (sbit bits code))
        (setf (aref lo (logand code 15))
              (logior (aref lo (logand code 15)) (ash 1 (ash code -4))))))
    (dotimes (h 8)
      (setf (aref hi h) (ash 1 h)))
    (%make-octet-skip bits lo hi (and wide t))))

(defun make-paged-octet-skip (skip page pbits)
  "SKIP's set and, for the string search, the codes PAGE + K whose bit K is
   set in PBITS, a bit vector of 128: a new OCTET-SKIP, SKIP left as it is.
   PAGE is past ASCII."
  (declare (type octet-skip skip) (type fixnum page) (type (simple-bit-vector 128) pbits))
  (let ((tables (make-octet-skip pbits nil))
        (paged (copy-octet-skip skip)))
    (setf (osk-pbits paged) pbits
          (osk-plo paged) (osk-lo tables)
          (osk-phi paged) (osk-hi tables))
    ;; last: a reader that finds the page finds its tables
    (setf (osk-page paged) page)
    paged))

(declaim (inline %skip-sixteens))

(defun %skip-sixteens (skip buffer start end)
  "An index I in [START, END] of BUFFER with every octet of [START, I) in
   SKIP's set: as far as whole registers of sixteen members go. Either the
   sixteen octets at I hold one outside the set, or fewer than sixteen are
   left before END. With NEON the first sixty-four octets sixteen at a
   time, then sixty-four a step, as %FIND-OCTET; without it, START.

   UNCHECKED LOADS (%NEON-OCTETS; this file's heading lists the guards, and
   simd-load.lisp says why): 0 <= START and END <= BUFFER's length are the
   caller's to have asked, as %SKIP-OCTETS does; each loop here runs only
   while the last octet its step reads is before END."
  (declare (type octet-skip skip)
           (type (simple-array (unsigned-byte 8) (*)) buffer) (type fixnum start end)
           (ignorable skip buffer end)
           (optimize speed (safety 0)))
  (let ((i start))
    (declare (type fixnum i))
    #+(and heddle-simd arm64)
    (let ((lo (sb-simd-neon:u8.16-aref (osk-lo skip) 0))
          (hi (sb-simd-neon:u8.16-aref (osk-hi skip) 0))
          (nibble (sb-simd-neon:u8.16 15))
          (zero (sb-simd-neon:u8.16 0))
          ;; an octet past 127, shifted right seven, is 1: kept, it marks
          ;; the octet a member, as a bit from the tables does
          (past (sb-simd-neon:u8.16 (if (osk-wide skip) 1 0))))
      (flet ((out (k)
               ;; per octet of the sixteen at K: all ones where it is not
               ;; in the set
               (let ((b (%neon-octets buffer k)))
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
          ;; the register of the sixty-four that stopped the loop above, or
          ;; the registers left when it ran out of sixty-fours
          (loop while (<= (+ i 16) end)
                do (when (plusp (sb-simd-neon:u8.16-horizontal-max (out i)))
                     (return))
                   (incf i 16)))))
    i))

(defun %skip-octets (skip buffer start end)
  "The first index in [START, END) of BUFFER, a simple octet vector, whose
   octet is not in SKIP's set, or END: whole registers of members passed by
   %SKIP-SIXTEENS, then the octet found one at a time by SKIP's bits. A
   second value, for the tests, is how far the registers went: fewer than
   sixteen octets before the first value, where there are registers.

   The first form refuses, with an error, a START below 0 or an END past
   BUFFER's length: %SKIP-SIXTEENS' loads are unchecked, and so, at this
   safety, is the loop here."
  (declare (type octet-skip skip)
           (type (simple-array (unsigned-byte 8) (*)) buffer) (type fixnum start end)
           (optimize speed (safety 0)))
  (unless (and (<= 0 start) (<= end (length buffer)))
    (error "%SKIP-OCTETS: [~S, ~S) is not within a buffer of ~S octets"
           start end (length buffer)))
  (let* ((far (%skip-sixteens skip buffer start end))
         (i far)
         (bits (osk-bits skip))
         (wide (osk-wide skip)))
    (declare (type fixnum far i))
    (loop
      (when (>= i end) (return (values i far)))
      (let ((b (aref buffer i)))
        (unless (if (< b 128) (= 1 (sbit bits b)) wide)
          (return (values i far))))
      (incf i))))

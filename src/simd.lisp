;;;; simd.lisp — finding one character several at a time.
;;;;
;;;; WHY. Every scan a prefilter makes starts by finding one character: the
;;;; inner literal's first (the @ of \w+@\w+, the i of [a-z]+ing), the
;;;; prefix's, a single first character (prefilter.lisp). A character at a
;;;; time that ran at ~4.5 characters a ns, and on a miss it is the whole
;;;; search: \w+@\w+ over 99 KB of prose took 44 us where Rust's regex, with
;;;; memchr, took 0.8 (2026-10-09).
;;;;
;;;; WHAT. With sb-simd the scan compares several characters of a string in
;;;; one register and asks once whether any lane matched: on arm64 four with
;;;; NEON, sixteen a step (~15 characters a ns, 44 -> 7.2 us); on x86-64
;;;; eight with AVX2 or, without it, four with SSE2, which every x86-64 has.
;;;; On x86-64 INSTRUCTION-SET-CASE picks by the CPU the image runs on, and
;;;; again when a saved image starts on another. Any other platform, and a
;;;; BASE-STRING, takes the loop.
;;;;
;;;; OPTIONAL. sb-simd is an SBCL contrib, and not every SBCL has it: the
;;;; MacPorts SBCL 2.6.8 on the x86-64 Intel Mac worker answers "Don't know how to
;;;; REQUIRE SB-SIMD" (2026-10-09). So the REQUIRE is tried, and the feature
;;;; :HEDDLE-SIMD pushed only when it loads; every form below that names
;;;; sb-simd is read only under that feature, and without it %FIND-CHAR is
;;;; the loop. Tried at compile time and again at load, in the same image
;;;; as ever, since a fasl is only loaded by the SBCL that compiled it.
;;;;
;;;; THE LIMIT. A string holds four bytes a character, so a register holds a
;;;; quarter of the characters a byte scan's does: this reaches ~15
;;;; characters a ns where memchr over UTF-8 reaches ~128. The rest of that
;;;; gap is in the representation, not the instructions.
;;;;
;;;; COST. sb-simd loads in ~50 ms, once an image.
;;;;
;;;; WHY A FILE OF ITS OWN. Each machine's code sits behind a reader
;;;; conditional, and a form for another machine reads as nothing on this
;;;; one, so the structure editors cannot place it from here; a file of its
;;;; own is written whole.

(in-package #:heddle)

(eval-when (:compile-toplevel :load-toplevel :execute)
  #+(or arm64 x86-64)
  (when (ignore-errors (require :sb-simd) t)
    (pushnew :heddle-simd *features*)))

#+(and heddle-simd arm64)
(defun %find-char-neon (code input start end)
  "%FIND-CHAR over a character string with NEON: sixteen characters a step
   (four compares of four, one test for any lane), then four, then one.

   UNCHECKED LOADS (%NEON-CHARS; simd-load.lisp says why and lists the
   guards). This routine's two: %FIND-CHAR, its only caller, has asked
   that INPUT is a (SIMPLE-ARRAY CHARACTER (*)) with 0 <= START and END
   <= its length; and each loop below runs only while the last character
   its step reads is before END (I + 16, I + 64, I + 4 <= END). Change
   either and build with :HEDDLE-CHECKED-LOADS to try it."
  (declare (type (simple-array character (*)) input) (type fixnum start end)
           (type (unsigned-byte 21) code) (optimize speed (safety 0)))
  (let ((needle (sb-simd-neon:u32.4 code))
        (i start))
    (declare (type fixnum i))
    (flet ((hit (v) (sb-simd-neon:u32.4= v needle)))
      (declare (inline hit))
      (macrolet ((sixteen (base)
                   `(sb-simd-neon:u32.4-or
                     (sb-simd-neon:u32.4-or (hit (%neon-chars input ,base))
                                            (hit (%neon-chars input (+ ,base 4))))
                     (sb-simd-neon:u32.4-or (hit (%neon-chars input (+ ,base 8)))
                                            (hit (%neon-chars input (+ ,base 12)))))))
        (block sixteens
          ;; near: the first sixty-four characters sixteen at a time, so a
          ;; hit there pays only for its own block. Sixty-four a step from
          ;; the start cost [a-z]+ing missing over 99 KB, its i every ~49
          ;; characters, 16.7 -> 24.7 us (2026-10-10)
          (let ((near (min end (+ i 64))))
            (declare (type fixnum near))
            (loop while (<= (+ i 16) near)
                  do (when (plusp (sb-simd-neon:u32.4-horizontal-max (sixteen i)))
                       (return-from sixteens))
                     (incf i 16)))
          ;; far: sixty-four a step, asking for a hit once: as near as one
          ;; core streams from L2, 52 -> 65 GB/s; \w+@\w+ missing over 99
          ;; KB, R03, 7.6 -> 6.6 us (2026-10-10)
          (loop while (<= (+ i 64) end)
                do (when (plusp (sb-simd-neon:u32.4-horizontal-max
                                 (sb-simd-neon:u32.4-or
                                  (sb-simd-neon:u32.4-or (sixteen i) (sixteen (+ i 16)))
                                  (sb-simd-neon:u32.4-or (sixteen (+ i 32)) (sixteen (+ i 48))))))
                     (return))
                   (incf i 64))
          (loop while (<= (+ i 16) end)
                do (when (plusp (sb-simd-neon:u32.4-horizontal-max (sixteen i)))
                     (return))
                   (incf i 16))))
      (loop while (<= (+ i 4) end)
            do (when (plusp (sb-simd-neon:u32.4-horizontal-max (hit (%neon-chars input i))))
                 (return))
               (incf i 4)))
    ;; the hit, in the block a step found it in, or the last few characters
    (loop for j of-type fixnum from i below end
          when (= (char-code (schar input j)) code) return j)))

#+(and heddle-simd x86-64)
(defun %find-char-avx2 (code input start end)
  "%FIND-CHAR over a character string with AVX2: thirty-two characters a
   step (four compares of eight, one movemask for any lane), then eight,
   then one. Called only where INSTRUCTION-SET-CASE found AVX2.

   UNCHECKED LOADS (%AVX-CHARS; simd-load.lisp says why and lists the
   guards). This routine's two: %FIND-CHAR, its only caller, has asked
   that INPUT is a (SIMPLE-ARRAY CHARACTER (*)) with 0 <= START and END
   <= its length; and each loop below runs only while the last character
   its step reads is before END (I + 32, I + 8 <= END). Change either and
   build with :HEDDLE-CHECKED-LOADS to try it."
  (declare (type (simple-array character (*)) input) (type fixnum start end)
           (type (unsigned-byte 21) code) (optimize speed (safety 0)))
  (let ((needle (sb-simd-avx:u32.8 code))
        (i start))
    (declare (type fixnum i))
    (flet ((hit (v) (sb-simd-avx2:u32.8= v needle)))
      (declare (inline hit))
      (loop while (<= (+ i 32) end)
            do (when (plusp (sb-simd-avx2:u32.8-movemask
                             (sb-simd-avx2:u32.8-or
                              (sb-simd-avx2:u32.8-or (hit (%avx-chars input i))
                                                     (hit (%avx-chars input (+ i 8))))
                              (sb-simd-avx2:u32.8-or (hit (%avx-chars input (+ i 16)))
                                                     (hit (%avx-chars input (+ i 24)))))))
                 (return))
               (incf i 32))
      (loop while (<= (+ i 8) end)
            do (when (plusp (sb-simd-avx2:u32.8-movemask (hit (%avx-chars input i))))
                 (return))
               (incf i 8)))
    (loop for j of-type fixnum from i below end
          when (= (char-code (schar input j)) code) return j)))

#+(and heddle-simd x86-64)
(defun %find-char-sse2 (code input start end)
  "%FIND-CHAR over a character string with SSE2, which every x86-64 has:
   sixteen characters a step (four compares of four, one movemask for any
   lane), then four, then one.

   UNCHECKED LOADS (%SSE2-CHARS; simd-load.lisp says why and lists the
   guards). This routine's two: %FIND-CHAR, its only caller, has asked
   that INPUT is a (SIMPLE-ARRAY CHARACTER (*)) with 0 <= START and END
   <= its length; and each loop below runs only while the last character
   its step reads is before END (I + 16, I + 4 <= END). Change either and
   build with :HEDDLE-CHECKED-LOADS to try it."
  (declare (type (simple-array character (*)) input) (type fixnum start end)
           (type (unsigned-byte 21) code) (optimize speed (safety 0)))
  (let ((needle (sb-simd-sse2:u32.4 code))
        (i start))
    (declare (type fixnum i))
    (flet ((hit (v) (sb-simd-sse2:u32.4= v needle)))
      (declare (inline hit))
      (loop while (<= (+ i 16) end)
            do (when (plusp (sb-simd-sse2:u32.4-movemask
                             (sb-simd-sse2:u32.4-or
                              (sb-simd-sse2:u32.4-or (hit (%sse2-chars input i))
                                                     (hit (%sse2-chars input (+ i 4))))
                              (sb-simd-sse2:u32.4-or (hit (%sse2-chars input (+ i 8)))
                                                     (hit (%sse2-chars input (+ i 12)))))))
                 (return))
               (incf i 16))
      (loop while (<= (+ i 4) end)
            do (when (plusp (sb-simd-sse2:u32.4-movemask (hit (%sse2-chars input i))))
                 (return))
               (incf i 4)))
    (loop for j of-type fixnum from i below end
          when (= (char-code (schar input j)) code) return j)))

(defun %find-char (code input start end)
  "The first index in [START, END) of INPUT whose character has CODE, or
   NIL: a (SIMPLE-ARRAY CHARACTER (*)) with sb-simd where it loaded
   (:HEDDLE-SIMD, arm64 and x86-64), anything else a character at a time."
  (declare (type simple-string input) (type fixnum start end) (type (unsigned-byte 21) code)
           (optimize speed))
  ;; a short range a character at a time: the vector routine's setup is
  ;; not worth it. On x86 AVX2's was ~0.1 us a call, and %LITERAL-GROUPS
  ;; asks within each match: (\w+) (\d+)'s scan of a character string took
  ;; 449 us against a base string's 205, which takes the loop (the x86-64 Linux machine,
  ;; 2026-10-10)
  #+heddle-simd
  ;; START and END within INPUT: the vector routines load unchecked
  ;; (%NEON-LOAD), so this is the check
  (when (and (>= (- end start) 32)
             (typep input '(simple-array character (*)))
             (<= 0 start) (<= end (length input)))
    (return-from %find-char
      #+arm64 (%find-char-neon code input start end)
      #+x86-64 (sb-simd:instruction-set-case
                 (:avx2 (%find-char-avx2 code input start end))
                 (:sse2 (%find-char-sse2 code input start end)))))
  ;; typed for the strings that come here short, so SCHAR does not ask
  ;; the string's kind at every character
  (if (typep input '(simple-array character (*)))
      (let ((input input))
        (declare (type (simple-array character (*)) input))
        (loop for i of-type fixnum from start below end
              when (= (char-code (schar input i)) code) return i))
      (loop for i of-type fixnum from start below end
            when (= (char-code (schar input i)) code) return i)))

(defun %find-octet (octet buffer start end)
  "The first index in [START, END) of BUFFER, a simple octet vector,
   holding OCTET, or NIL. With NEON sixteen octets a register: the first
   sixty-four sixteen at a time, then sixty-four a step, as
   %FIND-CHAR-NEON; elsewhere an octet at a time. An ASCII character's
   octet is exact in UTF-8, being no part of a longer sequence: 99 KB
   without an @ in 1.05 us, where the same text as a character string,
   four bytes a character, takes 3.5 (2026-10-10).

   UNCHECKED LOADS (%NEON-OCTETS; simd-load.lisp says why and lists the
   guards). This routine's two: its first form refuses, with an error, a
   START below 0 or an END past BUFFER's length; and each loop runs only
   while the last octet its step reads is before END (I + 16, I + 64 <=
   END). BUFFER's kind is the declaration's, which SAFETY 0 trusts:
   %FIND-OCTETS, the one caller, is typed and checks it. Change any of
   these and build with :HEDDLE-CHECKED-LOADS to try it."
  (declare (type (simple-array (unsigned-byte 8) (*)) buffer) (type fixnum start end)
           (type (unsigned-byte 8) octet) (optimize speed (safety 0)))
  ;; START and END within BUFFER, asked here once a call: the loads below
  ;; are unchecked (%NEON-LOAD) and so, at this safety, is the last loop
  (unless (and (<= 0 start) (<= end (length buffer)))
    (error "%FIND-OCTET: [~S, ~S) is not within a buffer of ~S octets"
           start end (length buffer)))
  (let ((i start))
    (declare (type fixnum i))
    #+(and heddle-simd arm64)
    (let ((needle (sb-simd-neon:u8.16 octet)))
      (flet ((hit (k) (sb-simd-neon:u8.16= (%neon-octets buffer k) needle)))
        (declare (inline hit))
        (block sixteens
          (let ((near (min end (+ i 64))))
            (declare (type fixnum near))
            (loop while (<= (+ i 16) near)
                  do (when (plusp (sb-simd-neon:u8.16-horizontal-max (hit i)))
                       (return-from sixteens))
                     (incf i 16)))
          (loop while (<= (+ i 64) end)
                do (when (plusp (sb-simd-neon:u8.16-horizontal-max
                                 (sb-simd-neon:u8.16-or
                                  (sb-simd-neon:u8.16-or (hit i) (hit (+ i 16)))
                                  (sb-simd-neon:u8.16-or (hit (+ i 32)) (hit (+ i 48))))))
                     (return))
                   (incf i 64))
          (loop while (<= (+ i 16) end)
                do (when (plusp (sb-simd-neon:u8.16-horizontal-max (hit i)))
                     (return))
                   (incf i 16)))))
    ;; the hit, in the block a step found it in, or the last few octets
    (loop for j of-type fixnum from i below end
          when (= (aref buffer j) octet) return j)))

(defun %find-octets (needle buffer start end)
  "The first index in [START, END) of BUFFER at which the octets NEEDLE
   stand, or NIL: its first octet by %FIND-OCTET, the rest compared. A
   string's UTF-8 octets found so are that string: no sequence's lead octet
   is another's continuation."
  (declare (type (simple-array (unsigned-byte 8) (*)) needle buffer) (type fixnum start end))
  (let* ((n (length needle))
         (first (aref needle 0))
         (last (- end n))
         (i start))
    (declare (type fixnum n last i))
    (loop
      (let ((j (and (<= i last) (%find-octet first buffer i (1+ last)))))
        (unless j (return nil))
        (when (loop for k of-type fixnum from 1 below n
                    always (= (aref buffer (+ j k)) (aref needle k)))
          (return j))
        (setf i (1+ (the fixnum j)))))))

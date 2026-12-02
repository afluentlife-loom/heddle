;;;; simd-load.lisp — how heddle loads a NEON register: by an sb-simd
;;;; INTERNAL, with no bounds check, and what stands in that check's place.
;;;;
;;;; Read this before adding a NEON load anywhere, and before touching one
;;;; of the routines listed under THE GUARDS.
;;;;
;;;; WHY. sb-simd's public accessors check every load themselves. In its
;;;; code/define-vrefs.lisp each is
;;;;
;;;;   (define-inline NAME (array index)
;;;;     (sb-kernel:check-bound array (array-total-size array)
;;;;                            (+ index (1- simd-width)))
;;;;     (multiple-value-bind (vector index)
;;;;         (sb-kernel:%data-vector-and-index array index)
;;;;       (VOP vector index 0)))
;;;;
;;;; and an explicit CHECK-BOUND is not removed by (SAFETY 0): that policy
;;;; drops the checks the compiler inserts, not the ones a program writes.
;;;; So every load in every search loop came with the vector's length read,
;;;; an add, a compare and a branch to INVALID-VECTOR-INDEX-ERROR. A step of
;;;; %FIND-OCTET's 64-octet loop was 46 instructions and 6 branches where
;;;; the loop needs 26 and 2, and Rust's memchr, whose loop is the same four
;;;; compares, three ORs and one test, searched twice the octets a ns.
;;;; Without the checks, \w+@\w+ missing over 99 KB went 6.25 -> 3.5 us as a
;;;; string and 1.75 -> 1.05 as octets, against memchr's 0.8 (2026-10-10).
;;;;
;;;; THE INTERNALS USED. The VOP each accessor ends in, called directly:
;;;;
;;;;   SB-SIMD-NEON::%U8.16-LOAD
;;;;     ((simple-array (unsigned-byte 8) (*)) (unsigned-byte 45) (integer 0 0))
;;;;     -> sixteen octets; beneath SB-SIMD-NEON:U8.16-AREF
;;;;   SB-SIMD-NEON::%U32.4-LOAD-FROM-STRING
;;;;     ((simple-array character (*)) (unsigned-byte 45) (integer 0 0))
;;;;     -> four characters' codes; beneath SB-SIMD-NEON:U32.4-STRING-REF
;;;;
;;;; Both are symbols INTERNAL to SB-SIMD-NEON (note the two colons): no
;;;; part of sb-simd's interface, made by its DEFINE-VREF-VOPS, and free to
;;;; be renamed or reshaped by any SBCL release. The arguments are the DATA
;;;; vector (a simple one: these do not follow displacement), an index in
;;;; elements, and an addend the arm64 VOP declares (INTEGER 0 0) and
;;;; ignores. They compile to an add and one LDR of a Q register. Verified
;;;; on SBCL 2.6.9, arm64. Nothing else of sb-simd's internals is used:
;;;; every compare, OR, narrow, table lookup and reduction is a public
;;;; function, and x86-64's loops (simd.lisp) use the public accessors and
;;;; still carry their checks.
;;;;
;;;; HOW ONE IS CHOSEN. %NEON-LOAD is the only place either name is written,
;;;; and it writes them as strings. When a form using it is compiled it
;;;; looks the name up in SB-SIMD-NEON and asks the compiler's own table
;;;; whether it knows a function of that name ((SB-INT:INFO :FUNCTION :INFO
;;;; symbol): the DEFKNOWN a VOP translates). So:
;;;;   - the internal is there: the load is the VOP, unchecked;
;;;;   - it is not (another SBCL renamed or dropped it): the load is the
;;;;     public accessor, checked, and the compilation says so once a name
;;;;     with a STYLE-WARNING (%NEON-LOAD-MISSING). heddle is then correct
;;;;     and its NEON searches about half as fast. test-neon-load fails
;;;;     too, on purpose: it is the alarm that the fast path has gone;
;;;;   - :HEDDLE-CHECKED-LOADS is in *FEATURES*: the public accessor,
;;;;     whatever is there (see HOW TO TRY THE GUARDS).
;;;; A file that uses %NEON-LOAD therefore reads and compiles on any SBCL,
;;;; with or without sb-simd; the forms that expand it are all behind
;;;; #+(and heddle-simd arm64).
;;;;
;;;; THE GUARDS. With sb-simd's check gone, what keeps a load inside its
;;;; vector is heddle's own, in two layers. Both must hold for every load.
;;;;
;;;; 1. ONCE A CALL, ON ENTRY: the routine a search is entered by asks that
;;;;    the vector is the simple kind its loads assume and that START and
;;;;    END lie within it. The NEON code is reached only through these:
;;;;
;;;;    %FIND-CHAR (simd.lisp)             -> %FIND-CHAR-NEON
;;;;        takes the NEON routine only when INPUT is a
;;;;        (SIMPLE-ARRAY CHARACTER (*)), 0 <= START, END <= its length
;;;;        (and END - START >= 32); otherwise a character at a time
;;;;    %FIND-OCTET (simd.lisp)            its own loops
;;;;        an ERROR unless 0 <= START and END <= the buffer's length;
;;;;        BUFFER is declared a simple octet vector, which its one caller
;;;;        (%FIND-OCTETS, from %MATCH-P-OCTETS, which TYPEPs it) has
;;;;        established
;;;;    %FIND-IN-RANGES (simd-class.lisp)  -> %FIND-IN-RANGES-NEON
;;;;        an ERROR unless INPUT is a (SIMPLE-ARRAY CHARACTER (*)), START
;;;;        and END are fixnums, 0 <= START and END <= its length
;;;;    %LITERAL-SET-FIND (simd-literals.lisp) -> %LS-FIND-NEON
;;;;        takes the NEON routine only when INPUT is a
;;;;        (SIMPLE-ARRAY CHARACTER (*)), 0 <= START, END <= its length;
;;;;        otherwise %LS-FIND-SCALAR
;;;;    %OCTET-SET-FIND (simd-literals.lisp) -> %OS-FIND-LEADING, %OS-FIND-AT
;;;;        an ERROR unless BUFFER is a (SIMPLE-ARRAY (UNSIGNED-BYTE 8) (*)),
;;;;        0 <= START and END <= its length
;;;;
;;;;    Three refuse with an error and two fall back, by what the routine
;;;;    can do instead: a string search has a scalar loop to take; the
;;;;    others have no business being called out of range, and say so.
;;;;
;;;; 2. EVERY STEP, IN THE LOOP: a loop runs only while the LAST element its
;;;;    step reads is before END. The index never goes below START (it only
;;;;    counts up from it), so with layer 1 every load reads inside
;;;;    [START, END) of the caller's own vector:
;;;;
;;;;    %FIND-CHAR-NEON       16 characters a step while I + 16 <= END (the
;;;;                          first 64), then 64 while I + 64 <= END, then
;;;;                          16, then 4 while I + 4 <= END
;;;;    %FIND-OCTET           16 octets while I + 16 <= END (the first 64),
;;;;                          then 64 while I + 64 <= END, then 16
;;;;    %RANGES-SCAN          16 characters while I + 16 <= END, then 4
;;;;                          while I + 4 <= END
;;;;    %LS-FIND-NEON         16 positions while I + 15 + WIDTH <= END: it
;;;;                          reads 16 characters at each of I .. I + WIDTH
;;;;                          - 1, the last of them at I + WIDTH + 14
;;;;    %OS-FIND-LEADING/-AT  16 positions while I + 16 + REACH <= END: it
;;;;                          reads 16 octets at I + each offset, none past
;;;;                          REACH, the last of them at I + REACH + 15
;;;;
;;;;    What is left after the last full step is read one element at a time
;;;;    below END, by SCHAR or AREF. Those loops were unchecked before this
;;;;    file existed (the routines are SAFETY 0), which is why the entry
;;;;    checks are not new in kind: the routines always trusted START and
;;;;    END; sb-simd's check only happened to cover the part of each range
;;;;    read sixteen at a time.
;;;;
;;;; Nothing is ever written through these loads. The worst a broken guard
;;;; could do is read memory beside the vector: a wrong answer or a fault,
;;;; not corruption. The Teddy tables (sixteen-octet vectors heddle makes)
;;;; are loaded once a call with the public, checked U8.16-AREF.
;;;;
;;;; HOW TO TRY THE GUARDS. Compile with :HEDDLE-CHECKED-LOADS in
;;;; *FEATURES* (push it before heddle is loaded, into a fresh fasl
;;;; directory) and every load is sb-simd's checked accessor again: a load
;;;; one element past its vector's end is then an INVALID-VECTOR-INDEX-ERROR
;;;; where it happens, instead of a silent read. Run the suite, the fuzzer
;;;; (tests/fuzz.lisp) and the thread races that way after any change to a
;;;; loop bound or an entry check. On 2026-10-10: suite 284/284 with the
;;;; DFAs' warm-up at its default and at zero, the fuzzer 6 x 12,000 cases,
;;;; two races, and every QT3 pattern against every QT3 input over octets
;;;; (32,956 pairs), none trapping.
;;;;
;;;; In the ordinary build, (DISASSEMBLE 'HEDDLE::%FIND-OCTET) should show
;;;; no INVALID-VECTOR-INDEX-ERROR, and test-neon-load holds the unchecked
;;;; lanes to the checked ones at every index a search may ask, and each
;;;; entry to refusing a range past its vector's end and before its start.
;;;;
;;;; TO ADD A LOAD. Use %NEON-OCTETS or %NEON-CHARS, never the internal's
;;;; name. Then show both layers for it and write them down here: which
;;;; entry check covers the vector's kind and START and END, and which loop
;;;; condition puts INDEX + the register's width at or before END. A load
;;;; whose index is not bounded that way belongs in a checked accessor.
;;;;
;;;; WHY A FILE OF ITS OWN. The one use of an internal that is not heddle's
;;;; should be findable in one place, with its reasons; and a file's
;;;; heading comment is written whole, where the structure editors cannot
;;;; reach one that exists (simd.lisp's still says the gap to memchr is
;;;; all in the representation: half of it was these checks).

(in-package #:heddle)

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defvar *simd-loads-missing* '()
    "The sb-simd internals %SIMD-LOAD looked for and did not find, as
     PACKAGE::NAME strings, each warned of once.")
  (defun %simd-load-missing (package primitive checked)
    "Say, once a name, that this SBCL's sb-simd has no internal PRIMITIVE
     in PACKAGE, so %SIMD-LOAD is loading by its public accessor CHECKED
     and that accessor's bounds check: a STYLE-WARNING, for the
     compilation to show and nothing to fail on."
    (let ((name (format nil "~A::~A" package primitive)))
      (unless (member name *simd-loads-missing* :test #'string=)
        (push name *simd-loads-missing*)
        (sb-int:style-warn "heddle: this sb-simd has no ~A, so those loads go ~
                            through ~A and its bounds check: the searches are ~
                            right and slower by a quarter to a half ~
                            (simd-load.lisp)."
                           name checked)))))

(defmacro %simd-load (package primitive checked vector index)
  "A SIMD register loaded from VECTOR at INDEX by the sb-simd internal
   named PRIMITIVE, with NO bounds check; or by sb-simd's public accessor
   CHECKED, with its check, where this SBCL has no such internal or
   :HEDDLE-CHECKED-LOADS is in *FEATURES*. PACKAGE, PRIMITIVE and CHECKED
   are strings: an sb-simd instruction set's package and two names in it,
   looked up when the form is expanded.

   Not for use directly: %NEON-OCTETS, %NEON-CHARS, %SSE2-CHARS and
   %AVX-CHARS are its uses. The file's heading says why an internal, how
   the choice is made, and — the part a caller owes — THE GUARDS: the
   entry check and the loop condition that together keep INDEX and the
   register's width inside VECTOR now that nothing else does. It was
   written for NEON; what it says holds for x86-64 with these names:

     SB-SIMD-SSE2::%U32.4-LOAD-FROM-STRING  beneath SB-SIMD-SSE2:U32.4-STRING-REF
     SB-SIMD-AVX::%U32.8-LOAD-FROM-STRING   beneath SB-SIMD-AVX:U32.8-STRING-REF
       ((simple-array character (*)) (unsigned-byte 44)
        (integer -536870911 536870912))

   the last argument there a constant displacement, 0 as written here
   (arm64's is an addend its VOP declares (INTEGER 0 0) and ignores).
   Probed on SBCL 2.6.9, x86-64, on two machines (2026-10-10): the public
   accessors carry the same explicit SB-KERNEL:CHECK-BOUND, 31 of a
   search loop's 90 instructions with SSE2 and of its 93 with AVX, and
   860 searches answered the same either way."
  (let* ((pk (find-package package))
         (raw (and pk (find-symbol primitive pk))))
    (cond ((member :heddle-checked-loads *features*)
           ;; asked for: every load checked, to try the guards
           `(,(find-symbol checked pk) ,vector ,index))
          ;; the compiler knows a function of that name: the VOP
          ((and raw (sb-int:info :function :info raw))
           ;; INDEX is within VECTOR, the caller's guards say
           `(,raw ,vector (sb-ext:truly-the sb-int:index ,index) 0))
          (t (%simd-load-missing package primitive checked)
             `(,(find-symbol checked pk) ,vector ,index)))))

(defmacro %neon-load (primitive checked vector index)
  "%SIMD-LOAD for arm64's NEON: PRIMITIVE and CHECKED are names in
   SB-SIMD-NEON."
  `(%simd-load "SB-SIMD-NEON" ,primitive ,checked ,vector ,index))

(defmacro %neon-octets (buffer index)
  "Sixteen octets of BUFFER from INDEX, UNCHECKED (%NEON-LOAD). BUFFER
   must be a (SIMPLE-ARRAY (UNSIGNED-BYTE 8) (*)) and INDEX + 16 within
   it: the caller's guards, as the file's heading sets them out."
  `(%neon-load "%U8.16-LOAD" "U8.16-AREF" ,buffer ,index))

(defmacro %neon-chars (string index)
  "Four characters of STRING from INDEX, as their codes, UNCHECKED
   (%NEON-LOAD). STRING must be a (SIMPLE-ARRAY CHARACTER (*)) and INDEX
   + 4 within it: the caller's guards, as the file's heading sets them
   out."
  `(%neon-load "%U32.4-LOAD-FROM-STRING" "U32.4-STRING-REF" ,string ,index))

(defmacro %sse2-chars (string index)
  "Four characters of STRING from INDEX, as their codes, in an SSE
   register, UNCHECKED (%SIMD-LOAD: SB-SIMD-SSE2::%U32.4-LOAD-FROM-STRING).
   STRING must be a (SIMPLE-ARRAY CHARACTER (*)) and INDEX + 4 within it.
   The guards of its one user, %FIND-CHAR-SSE2 (simd.lisp): %FIND-CHAR
   has asked the string's kind, 0 <= START and END <= its length; and its
   loops run only while I + 16 <= END, then I + 4 <= END."
  `(%simd-load "SB-SIMD-SSE2" "%U32.4-LOAD-FROM-STRING" "U32.4-STRING-REF" ,string ,index))

(defmacro %avx-chars (string index)
  "Eight characters of STRING from INDEX, as their codes, in an AVX
   register, UNCHECKED (%SIMD-LOAD: SB-SIMD-AVX::%U32.8-LOAD-FROM-STRING).
   STRING must be a (SIMPLE-ARRAY CHARACTER (*)) and INDEX + 8 within it.
   The guards of its one user, %FIND-CHAR-AVX2 (simd.lisp): %FIND-CHAR
   has asked the string's kind, 0 <= START and END <= its length; and its
   loops run only while I + 32 <= END, then I + 8 <= END."
  `(%simd-load "SB-SIMD-AVX" "%U32.8-LOAD-FROM-STRING" "U32.8-STRING-REF" ,string ,index))

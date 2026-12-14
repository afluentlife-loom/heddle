;;;; src/host/sbcl.lisp — the SBCL backend of HEDDLE/HOST (plan-1007,
;;;; decision 2368), loaded on SBCL only (:IF-FEATURE :SBCL in heddle.asd).
;;;;
;;;; EQUAL, every name: each is SBCL's own, and each macro here expands to
;;;; exactly the form heddle wrote before the layer, so the code SBCL
;;;; compiles is the code it compiled (the benchmark and the test counts
;;;; before and after are in plan-1007's report). Functions are kept for
;;;; the names heddle takes as #' (SLOT-DEFINITION-NAME) or calls only at
;;;; macro-expansion time.

(in-package #:heddle/host)

;;; ------------------------------------------------ concurrency and atomics

(defmacro compare-and-swap (place old new)
  "EQUAL: SB-EXT:COMPARE-AND-SWAP — store NEW in PLACE if it holds OLD (EQ);
   answer the value PLACE held."
  `(sb-ext:compare-and-swap ,place ,old ,new))

(defmacro barrier ((kind) &body body)
  "EQUAL: SB-THREAD:BARRIER — (barrier (:write)) orders the stores before
   it before the stores after it."
  `(sb-thread:barrier (,kind) ,@body))

(defmacro make-mutex (&rest args)
  "EQUAL: SB-THREAD:MAKE-MUTEX (&key name)."
  `(sb-thread:make-mutex ,@args))

(defmacro with-mutex ((mutex &rest options) &body body)
  "EQUAL: SB-THREAD:WITH-MUTEX."
  `(sb-thread:with-mutex (,mutex ,@options) ,@body))

(define-symbol-macro *current-thread* sb-thread:*current-thread*)

(defmacro with-locked-hash-table ((table) &body body)
  "EQUAL: SB-EXT:WITH-LOCKED-HASH-TABLE — BODY holds TABLE's own lock."
  `(sb-ext:with-locked-hash-table (,table) ,@body))

(defmacro make-hash-table* (&rest args)
  "EQUAL: MAKE-HASH-TABLE with SBCL's keywords (:SYNCHRONIZED, :WEAKNESS)
   as given."
  `(make-hash-table ,@args))

;;; ------------------------------------------------------ strings and octets

(defmacro octets-to-string (&rest args)
  "EQUAL: SB-EXT:OCTETS-TO-STRING (octets &key start end external-format)."
  `(sb-ext:octets-to-string ,@args))

(defmacro string-to-octets (&rest args)
  "EQUAL: SB-EXT:STRING-TO-OCTETS (string &key start end external-format)."
  `(sb-ext:string-to-octets ,@args))

;;; ------------------------------------------------------------------- CLOS

(declaim (inline class-finalized-p finalize-inheritance class-slots slot-definition-name))

(defun class-finalized-p (class)
  "EQUAL: SB-MOP:CLASS-FINALIZED-P."
  (sb-mop:class-finalized-p class))

(defun finalize-inheritance (class)
  "EQUAL: SB-MOP:FINALIZE-INHERITANCE."
  (sb-mop:finalize-inheritance class))

(defun class-slots (class)
  "EQUAL: SB-MOP:CLASS-SLOTS."
  (sb-mop:class-slots class))

(defun slot-definition-name (slot)
  "EQUAL: SB-MOP:SLOT-DEFINITION-NAME."
  (sb-mop:slot-definition-name slot))

;;; ----------------------------------------------------------- the compiler

(defmacro declaim-maybe-inline (&rest names)
  "EQUAL: (DECLAIM (SB-EXT:MAYBE-INLINE . NAMES))."
  `(declaim (sb-ext:maybe-inline ,@names)))

(defmacro style-warn (&rest args)
  "EQUAL: SB-INT:STYLE-WARN (format-control &rest arguments)."
  `(sb-int:style-warn ,@args))

(defun compiler-knows-function-p (name)
  "EQUAL: (SB-INT:INFO :FUNCTION :INFO NAME) — the compiler's own entry for
   NAME (a VOP's function), or NIL."
  (sb-int:info :function :info name))

(defmacro truly-the (type form)
  "EQUAL: SB-EXT:TRULY-THE."
  `(sb-ext:truly-the ,type ,form))

(deftype index ()
  "EQUAL: SB-INT:INDEX, an array index."
  'sb-int:index)

;;; ------------------------------------------------------------- the tests'

(defun seed-random-state (&optional state)
  "EQUAL: SB-EXT:SEED-RANDOM-STATE."
  (sb-ext:seed-random-state state))

(defmacro with-timeout (seconds &body body)
  "EQUAL: SB-EXT:WITH-TIMEOUT."
  `(sb-ext:with-timeout ,seconds ,@body))

(deftype timeout ()
  "EQUAL: SB-EXT:TIMEOUT, what WITH-TIMEOUT signals."
  'sb-ext:timeout)

(defun get-bytes-consed ()
  "EQUAL: SB-EXT:GET-BYTES-CONSED."
  (sb-ext:get-bytes-consed))

(defun encapsulate (name type function)
  "EQUAL: SB-INT:ENCAPSULATE — FUNCTION is called with NAME's definition
   and the arguments."
  (sb-int:encapsulate name type function))

(defun unencapsulate (name type)
  "EQUAL: SB-INT:UNENCAPSULATE."
  (sb-int:unencapsulate name type))

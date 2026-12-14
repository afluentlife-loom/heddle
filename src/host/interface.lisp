;;;; src/host/interface.lisp — HEDDLE/HOST: the names heddle calls where
;;;; its host's own are not standard Common Lisp (plan-1007, decision 2368).
;;;;
;;;; WHY. heddle is written on SBCL: CAS, a write barrier, mutexes, the
;;;; current thread, synchronized hash tables, octet decoding, three MOP
;;;; readers. Each is reached as `host:NAME' (HEDDLE's local nickname for
;;;; this package), and each implementation's backend defines every name
;;;; exported here: sbcl.lisp (SBCL's own names, the code as it was) and
;;;; ccl.lisp (Clozure CL), chosen by ASDF :IF-FEATURE. heddle depends on
;;;; no library for this.
;;;;
;;;; KINDS. A backend defines each name as its implementation's EQUAL, a
;;;; PORTABLE form (its cost named in the docstring), or a REFUSAL: a call
;;;; that signals UNSUPPORTED naming the name. docs/host-layer.md is the
;;;; census: every SBCL name heddle uses, and CCL 1.14's equal as verified.

(defpackage #:heddle/host
  (:use #:cl)
  (:export
   ;; the interface's own: what a REFUSAL signals
   #:unsupported #:unsupported-name
   ;; concurrency and atomics
   #:compare-and-swap #:barrier #:make-mutex #:with-mutex #:*current-thread*
   #:with-locked-hash-table #:make-hash-table*
   ;; strings and octets
   #:octets-to-string #:string-to-octets
   ;; CLOS
   #:class-finalized-p #:finalize-inheritance #:class-slots #:slot-definition-name
   ;; the compiler
   #:declaim-maybe-inline #:style-warn #:compiler-knows-function-p
   #:truly-the #:index
   ;; the tests' (tests/heddle-tests.lisp)
   #:seed-random-state #:with-timeout #:timeout #:get-bytes-consed
   #:encapsulate #:unencapsulate))

(in-package #:heddle/host)

(define-condition unsupported (error)
  ((name :initarg :name :reader unsupported-name
         :documentation "The interface's name (a symbol of this package) called.")
   (why :initarg :why :initform nil :reader unsupported-why
        :documentation "Why this implementation has no equal, or NIL."))
  (:report (lambda (condition stream)
             (format stream "heddle: ~s is not available on ~a ~a~@[: ~a~]"
                     (unsupported-name condition)
                     (lisp-implementation-type) (lisp-implementation-version)
                     (unsupported-why condition))))
  (:documentation
   "Signalled by a backend's REFUSAL: a call of the interface's NAME on an
    implementation with no equal of it (docs/host-layer.md). The SBCL
    backend signals it nowhere."))

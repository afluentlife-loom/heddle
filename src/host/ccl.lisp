;;;; src/host/ccl.lisp — the CLOZURE CL backend of HEDDLE/HOST (plan-1007,
;;;; decision 2368), loaded on CCL only (:IF-FEATURE :CCL in heddle.asd).
;;;; sbcl.lisp is SBCL's. CCL 1.14 is SUPPORTED (decision 2373).
;;;;
;;;; KINDS. Each docstring begins with its kind:
;;;;   EQUAL     CCL's own name, kept to the contract the SBCL backend gives;
;;;;   PORTABLE  a portable form, its cost or loss named;
;;;;   REFUSAL   a call signals UNSUPPORTED, naming the name.
;;;; Every CCL name here was looked up and exercised in Clozure CL 1.14
;;;; (darwinarm64), 2026-12-09: docs/host-layer.md, the census. CCL:: names
;;;; are CCL's internals, as unstable across its releases as SB-INT's are
;;;; across SBCL's: this file is their one site in heddle.

(in-package #:heddle/host)

(defun %refuse (name &optional why)
  "Signal UNSUPPORTED for the interface's NAME: the REFUSAL kind's one body."
  (error 'unsupported :name name :why why))

;;; ------------------------------------------------ concurrency and atomics

(defmacro compare-and-swap (place old new)
  "EQUAL, converted: CCL::CONDITIONAL-STORE answers T or NIL; SBCL's CAS
   answers the value PLACE held. So: read PLACE; not OLD (EQ), answer it;
   else store NEW conditionally and answer OLD, or read again if another
   thread stored first. PLACE's subforms are evaluated on each read."
  (let ((o (gensym "OLD")) (n (gensym "NEW")) (seen (gensym "SEEN")))
    `(let ((,o ,old) (,n ,new))
       (loop (let ((,seen ,place))
               (unless (eq ,seen ,o) (return ,seen))
               (when (ccl::conditional-store ,place ,o ,n) (return ,o)))))))

(defmacro barrier ((kind) &body body)
  "EQUAL for (:WRITE): CCL::%STORE-STORE-BARRIER, a dmb ishst on arm64 (as
   SBCL's). Any other KIND is refused at expansion."
  (unless (eq kind :write)
    (%refuse 'barrier (format nil "only (:write) is defined, not (~s)" kind)))
  `(progn (ccl::%store-store-barrier) ,@body))

(defun make-mutex (&key name)
  "EQUAL: CCL:MAKE-LOCK (a recursive lock)."
  (ccl:make-lock name))

(defmacro with-mutex ((mutex) &body body)
  "EQUAL: CCL:WITH-LOCK-GRABBED."
  `(ccl:with-lock-grabbed (,mutex) ,@body))

(define-symbol-macro *current-thread* ccl:*current-process*)

(defvar *hash-table-lock* (ccl:make-lock "heddle hash tables")
  "WITH-LOCKED-HASH-TABLE's one lock, for every table.")

(defmacro with-locked-hash-table ((table) &body body)
  "PORTABLE: CCL exports no table's own lock, so BODY holds heddle's one
   lock for every table (*HASH-TABLE-LOCK*): right, and a contention SBCL
   does not have between threads working on different tables."
  `(progn ,table (ccl:with-lock-grabbed (*hash-table-lock*) ,@body)))

;;; A key-weak EQ table is corrupted when another thread's allocation runs CCL's
;;; EPHEMERAL collector while this thread writes it (`Duplicate key' from
;;; CCL::%LOCK-FREE-REHASH-IN-PLACE, then memory faults). The race is in the C
;;; kernel's ephemeral GC; CCL master fixed it in 9c461d88 (issue #708), no
;;; release has it, and arm64 and x86-64 1.14 both race. Found and measured by
;;; cl-xml-vocabularies (its host-differences row ccl-weak-key-table-gc-race),
;;; whose host layer makes the same rule. So the collector is turned off only
;;; where the running KERNEL is not known to carry the fix: its revision string
;;; (the C global kernel_vc_revision), not the image's version, is read.
;;; Decision 2476.
(defparameter *kernel-weak-fix-revisions* '("v1.14-137-ga150bf4b")
  "The CCL kernel revisions, as kernel_vc_revision writes them, known to carry
   master's 9c461d88: master a150bf4b. A clean release tag after v1.14 is
   taken as fixed too.")

(defvar *kernel-weak-fix*
  (let ((v (ccl:getenv "CCL_KERNEL_WEAK_FIX")))
    (cond ((equal v "1") t) ((equal v "0") nil) (t :auto)))
  "Whether the running kernel carries the key-weak GC fix: :AUTO reads its
   revision; T asserts it; NIL denies it. From $CCL_KERNEL_WEAK_FIX, 1 or 0.")

(defun %kernel-revision ()
  "PORTABLE: the running CCL kernel's kernel_vc_revision, or NIL."
  (ignore-errors
   (let ((address (ccl:foreign-symbol-address "kernel_vc_revision")))
     (and address (ccl:%get-cstring (ccl:%get-ptr address))))))

(defun %release-after-1.14-p (revision)
  "True when REVISION is a clean release tag (vN.M, nothing after) past 1.14."
  (and (stringp revision) (> (length revision) 1) (char= (char revision 0) #\v)
       (every (lambda (c) (or (digit-char-p c) (char= c #\.))) (subseq revision 1))
       (let ((numbers (loop with start = 1
                            for dot = (position #\. revision :start start)
                            collect (ignore-errors (parse-integer revision :start start :end dot))
                            while dot do (setf start (1+ dot)))))
         (and (every #'integerp numbers)
              (loop for n in numbers for m in '(1 14)
                    when (> n m) return t
                    when (< n m) return nil
                    finally (return nil))))))

(defun %kernel-weak-fix-p ()
  "PORTABLE: whether the running kernel carries the key-weak GC fix."
  (case *kernel-weak-fix*
    ((t) t)
    ((nil) nil)
    (t (let ((revision (%kernel-revision)))
         (or (and (member revision *kernel-weak-fix-revisions* :test #'equal) t)
             (%release-after-1.14-p revision))))))

(defun %ephemeral-gc-off ()
  "PORTABLE: before a key-weak table is made, turn CCL's ephemeral collector
   off unless the kernel carries the fix (%KERNEL-WEAK-FIX-P). The cost where
   it is turned off: every collection is a full one."
  (when (and (not (%kernel-weak-fix-p)) (ccl:egc-enabled-p))
    (ccl:egc nil)))

(defun make-hash-table* (&rest args &key synchronized weakness &allow-other-keys)
  "EQUAL, keywords translated: SBCL's :SYNCHRONIZED is CCL's :SHARED, its
   :WEAKNESS CCL's :WEAK; the rest as given. Making a key-weak table turns
   CCL's ephemeral collector off, which such a table races (%EPHEMERAL-GC-OFF)."
  (let ((rest (loop for (k v) on args by #'cddr
                    unless (member k '(:synchronized :weakness)) append (list k v))))
    (when (eq weakness :key)
      (%ephemeral-gc-off))
    (apply #'make-hash-table
           (append (and synchronized (list :shared t))
                   (and weakness (list :weak weakness))
                   rest))))

;;; ------------------------------------------------------ strings and octets

(defun octets-to-string (octets &key (start 0) end (external-format :utf-8))
  "EQUAL: CCL:DECODE-STRING-FROM-OCTETS, its second value dropped."
  (values (ccl:decode-string-from-octets octets :start start :end end
                                                :external-format external-format)))

(defun string-to-octets (string &key (start 0) end (external-format :utf-8))
  "EQUAL: CCL:ENCODE-STRING-TO-OCTETS, its second value dropped."
  (values (ccl:encode-string-to-octets string :start start :end end
                                              :external-format external-format)))

;;; ------------------------------------------------------------------- CLOS

(defun class-finalized-p (class)
  "EQUAL: CCL:CLASS-FINALIZED-P."
  (ccl:class-finalized-p class))

(defun finalize-inheritance (class)
  "EQUAL: CCL:FINALIZE-INHERITANCE."
  (ccl:finalize-inheritance class))

(defun class-slots (class)
  "EQUAL: CCL:CLASS-SLOTS."
  (ccl:class-slots class))

(defun slot-definition-name (slot)
  "EQUAL: CCL:SLOT-DEFINITION-NAME."
  (ccl:slot-definition-name slot))

;;; ----------------------------------------------------------- the compiler

(defmacro declaim-maybe-inline (&rest names)
  "PORTABLE: CCL has no MAYBE-INLINE; nothing is declared, and NAMES are
   called."
  (declare (ignore names))
  nil)

(define-condition heddle-style-warning (style-warning simple-condition) ()
  (:documentation "STYLE-WARN's condition."))

(defun style-warn (control &rest arguments)
  "PORTABLE: WARN of a STYLE-WARNING of heddle's own (CCL exports none
   with a format control)."
  (warn 'heddle-style-warning :format-control control :format-arguments arguments))

(defun compiler-knows-function-p (name)
  "REFUSAL: SBCL's compiler table has no CCL equal. Asked only when an
   sb-simd load is expanded, which CCL never does (no :HEDDLE-SIMD)."
  (%refuse 'compiler-knows-function-p (format nil "asked of ~s" name)))

(defmacro truly-the (type form)
  "PORTABLE: THE, which CCL may check where SBCL's TRULY-THE does not."
  `(the ,type ,form))

(deftype index ()
  "EQUAL: an array index, SB-INT:INDEX's type."
  `(mod ,array-dimension-limit))

;;; ------------------------------------------------------------- the tests'

(defun seed-random-state (&optional state)
  "PORTABLE: a RANDOM-STATE from the integer STATE by
   CCL::INITIALIZE-MRG31K3P-STATE's six seeds (CCL's generator: the
   numbers are not SBCL's). NIL or T: MAKE-RANDOM-STATE's."
  (if (integerp state)
      (flet ((seed (k m) (1+ (mod (+ (abs state) (* k 7919)) (- m 2)))))
        (ccl::initialize-mrg31k3p-state
         (seed 1 ccl::mrg31k3p-m1) (seed 2 ccl::mrg31k3p-m1) (seed 3 ccl::mrg31k3p-m1)
         (seed 4 ccl::mrg31k3p-m2) (seed 5 ccl::mrg31k3p-m2) (seed 6 ccl::mrg31k3p-m2)))
      (make-random-state state)))

(define-condition timeout (error) ()
  (:report "heddle: a WITH-TIMEOUT body ran out of time")
  (:documentation "PORTABLE: what WITH-TIMEOUT signals (SB-EXT:TIMEOUT's place)."))

(defun call-with-timeout (seconds thunk)
  "WITH-TIMEOUT's body: a watcher thread interrupts this one with TIMEOUT
   after SECONDS unless THUNK has returned."
  (let* ((me ccl:*current-process*) (done nil)
         (watcher (ccl:process-run-function
                   "heddle timeout"
                   (lambda ()
                     (sleep seconds)
                     (unless done
                       (ccl:process-interrupt me (lambda () (unless done (error 'timeout)))))))))
    (unwind-protect (funcall thunk)
      (setf done t)
      (ccl:process-kill watcher))))

(defmacro with-timeout (seconds &body body)
  "PORTABLE: CCL has no WITH-TIMEOUT; CALL-WITH-TIMEOUT's watcher thread."
  `(call-with-timeout ,seconds (lambda () ,@body)))

(defun get-bytes-consed ()
  "EQUAL: CCL::TOTAL-BYTES-ALLOCATED."
  (ccl::total-bytes-allocated))

(defvar *encapsulations* (make-hash-table :test 'equal)
  "(NAME . TYPE) → the definition ENCAPSULATE replaced.")

(defun encapsulate (name type function)
  "PORTABLE: NAME's definition replaced by one calling FUNCTION with the
   old definition and the arguments, kept to be restored (CCL::ENCAPSULATE
   is internal, with another contract). Callers that reach NAME through
   its symbol see it, as with SBCL's."
  (let ((original (fdefinition name)))
    (setf (gethash (cons name type) *encapsulations*) original
          (fdefinition name) (lambda (&rest args) (apply function original args)))
    name))

(defun unencapsulate (name type)
  "PORTABLE: ENCAPSULATE undone: NAME's definition restored."
  (let ((original (gethash (cons name type) *encapsulations*)))
    (when original
      (remhash (cons name type) *encapsulations*)
      (setf (fdefinition name) original))
    name))

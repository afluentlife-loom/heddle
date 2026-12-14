;;;; scripts/run-tests.lisp — heddle/tests, cold, on SBCL or Clozure CL.
;;;;
;;;;   sbcl --noinform --no-userinit --non-interactive --load scripts/run-tests.lisp
;;;;   ccl -n -b -l scripts/run-tests.lisp           (darm64cl, dx86cl64, ...)
;;;;
;;;; Loads heddle from the tree this file is in (not from wherever ASDF
;;;; would otherwise find it), with Quicklisp's setup when there is one for
;;;; cl-unicode, which heddle/xpath needs; runs HEDDLE-TESTS:RUN; prints
;;;; "heddle: N passed, M failed" and the seconds taken; and exits 0 when
;;;; all passed, 1 when any failed or the run ended by an error.
;;;; docs/host-layer.md lists the implementations heddle supports.

(require :asdf)

(defparameter cl-user::*heddle-tree*
  (merge-pathnames "../" (make-pathname :name nil :type nil :defaults *load-truename*)))

(asdf:initialize-source-registry
 `(:source-registry (:directory ,(truename cl-user::*heddle-tree*)) :inherit-configuration))

(let ((setup (merge-pathnames "quicklisp/setup.lisp" (user-homedir-pathname))))
  (when (probe-file setup) (load setup)))

(format t "~&heddle from ~a on ~a ~a~%" (asdf:system-source-directory "heddle")
        (lisp-implementation-type) (lisp-implementation-version))

(let ((t0 (get-internal-real-time))
      (passed nil))
  (handler-case
      (progn (asdf:load-system "heddle/tests")
             (setf passed (uiop:symbol-call '#:heddle-tests '#:run)))
    (serious-condition (c)
      (format t "~&heddle: the run ended by an error: ~a~%" c)))
  (format t "~&heddle: ~,1f s~%" (/ (- (get-internal-real-time) t0) internal-time-units-per-second))
  (finish-output)
  (uiop:quit (if passed 0 1)))

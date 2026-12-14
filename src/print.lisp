;;;; print.lisp — how a compiled regex and its machinery print: briefly.
;;;;
;;;; WHY. A warm compiled regex reaches graphs with cycles: the search DFAs'
;;;; states name each other through their transition vectors, the lazy
;;;; DFA's and the one-pass machine's likewise, and an NFA's loops point
;;;; back. A structure prints every slot by default, and with
;;;; *PRINT-CIRCLE* NIL (the default) the printer follows a cycle until
;;;; the control stack runs out. On the x86-64 Intel Mac gate (2026-10-10) a QT3 case
;;;; signalled a TYPE-ERROR whose message held a COMPILED-THOMPSON-REGEX;
;;;; printing it exhausted the stack and left the image faulting. Any error
;;;; message, log line or REPL result that holds a regex could do the same,
;;;; and even with *PRINT-LEVEL* 8 a regex printed as ~30 KB.
;;;;
;;;; WHAT. Each structure that is, or holds, a part of those graphs prints
;;;; unreadably, as its type, a detail that tells one from another (a
;;;; regex's pattern, a state's size) and its identity, never its slots.
;;;; Each graph node prints briefly as well as each regex, so a node
;;;; printed on its own (a stepper's state, a DFA's start) is safe too. The
;;;; AST, a match result and a literal prefilter hold no cycle and print as
;;;; structures still.

(in-package #:heddle)

(defmacro define-brief-printer (type (object stream) &body detail)
  "PRINT-OBJECT for TYPE as #<TYPE detail {identity}>: DETAIL writes to
   STREAM with OBJECT bound, or is empty."
  `(defmethod print-object ((,object ,type) ,stream)
     (print-unreadable-object (,object ,stream :type t :identity t)
       ,@detail)))

(defun %print-pattern (pattern stream)
  "PATTERN as a string, its first 40 characters and an ellipsis when longer:
   a 50-keyword alternation should not fill a backtrace line."
  (prin1 (if (> (length pattern) 40)
             (concatenate 'string (subseq pattern 0 40) "…")
             pattern)
         stream))

(define-brief-printer compiled-thompson-regex (o s)
  (%print-pattern (compiled-thompson-regex-pattern o) s))

(define-brief-printer compiled-nfa-regex (o s)
  (%print-pattern (compiled-nfa-regex-pattern o) s))

(define-brief-printer nfa-state (o s)
  (prin1 (nfa-state-kind o) s))

(define-brief-printer thompson-program (o s)
  (format s "~D state~:P" (tp-n o)))

(define-brief-printer search-dfa (o s)
  (format s "~S ~D state~:P" (sd-mode o) (hash-table-count (sd-table o))))

(define-brief-printer sd-state (o s)
  (format s "~D id~:P" (length (sds-raw o))))

(define-brief-printer dfa-state (o s)
  (format s "~D id~:P" (length (dfas-raw-ids o))))

(define-brief-printer onepass-state (o s)
  (format s "~D id~:P" (length (ops-ids o))))

(define-brief-printer onepass-cstate (o s)
  (format s "~D" (opc-id o)))

(define-brief-printer onepass-cstep (o s))

(define-brief-printer reverse-inner (o s)
  (prin1 (ri-literal o) s))

(define-brief-printer class-run (o s))

(define-brief-printer tsim (o s))

(define-brief-printer regex-stepper (o s))

(define-brief-printer alphabet (o s))

(define-brief-printer tagged-literals (o s))

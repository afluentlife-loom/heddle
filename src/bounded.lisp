;;;; bounded.lisp — a backtracker that never visits the same place twice.
;;;;
;;;; WHY. A backtracker's first successful path, in priority order, is the
;;;; leftmost-first answer, captures included. It needs no thread list and
;;;; no row per thread: one row, saved and restored. What makes :native
;;;; exponential is coming back to the same (state, position) over and
;;;; over by different routes. This is RE2's BitState and Rust's
;;;; BoundedBacktracker. It keeps one bit per (state, K, position). The
;;;; first visit explores everything below it. A later visit is skipped,
;;;; because the first one failed: had it succeeded, the search would have
;;;; returned. So the work is at most states × positions, and the bitmap
;;;; is the bound: a run whose bitmap would pass +BOUNDED-MAX-BITS+ is not
;;;; taken.
;;;;
;;;; WHY A VISIT'S OUTCOME DOES NOT DEPEND ON THE ROUTE. With no
;;;; back-reference, what happens below (state, position) reads no capture,
;;;; so the row a route carries changes the groups and never the verdict.
;;;; One thing does change the verdict: the empty-iteration rule. A
;;;; :loop-back whose iteration consumed nothing exits instead of looping
;;;; (COMPILE-UNBOUNDED-LOOP). Which loops are empty here is the innermost K
;;;; of the state's enclosing loops. These are the loops whose iteration
;;;; began at this very position, and an inner iteration always begins
;;;; after its outer one. That is the K the Pike VM dedups on. :native
;;;; keeps the same fact as each loop's start position, compared with the
;;;; position at its :loop-back. So K goes in the key, and the bit is per
;;;; (state, K, position).
;;;;
;;;; WHAT IT ANSWERS. The DFS here walks the flattened program in
;;;; %EXECUTE-BACKTRACKING's own order: next1 before next2, the same loop
;;;; rule, the same group writes. It skips only subtrees that are known to
;;;; fail. So its first success is the path :native would take. That makes
;;;; it the engine for a CAPTURE ZONE (AST-CAPTURE-ZONE-P). There F&O 3.1
;;;; leaves the captured value implementation-dependent, and :AUTO has
;;;; promised :native's value. Before this, it could keep that promise only
;;;; by running :native, which is exponential on exactly those patterns.
;;;;
;;;; A CONSUMPTION LIMIT. A run pinned at the start of a match whose end E
;;;; is already known (the search DFAs found it) consumes no character past
;;;; E. Assertions still read the real end, so `$` means what it always
;;;; meant. Cutting a route off can only make it fail. The route that wins
;;;; without the limit ends at E, so it survives the limit, and anything
;;;; that ranks above it fails either way. The answer is unchanged, and the
;;;; bitmap covers only [start, E].

(in-package #:heddle)

(defconstant +bounded-max-bits+ (* 8 256 1024)
  "The largest visited bitmap a run may use: 256 KB, Rust's default.")

(defstruct (bt-scratch (:conc-name bts-))
  (visited (make-array 0 :element-type 'bit) :type simple-bit-vector)
  (stack (make-array 192 :element-type 'fixnum) :type (simple-array fixnum (*)))
  (row (make-array 0 :element-type 'fixnum) :type (simple-array fixnum (*))))

(defun %borrow-bt (compiled w)
  (let ((cached (compiled-thompson-regex-bt compiled)))
    (if (and cached (eq cached (sb-ext:compare-and-swap (compiled-thompson-regex-bt compiled) cached nil)))
        cached
        (make-bt-scratch :row (make-array w :element-type 'fixnum)))))

(defun bounded-fits-p (compiled start limit)
  (let ((program (compiled-thompson-regex-program compiled)))
    (<= (* (tp-n program) (tp-mark-stride program) (1+ (- limit start)))
        +bounded-max-bits+)))

(defun bounded-run (compiled input start end limit)
  "The match pinned at START — (values start match-end groups), or NIL NIL
   NIL — by bounded backtracking, consuming nothing past LIMIT (<= END),
   with END the input's end for assertions. :TOO-BIG when the bitmap would
   pass +BOUNDED-MAX-BITS+."
  (declare (type simple-string input) (type fixnum start end limit))
  (unless (bounded-fits-p compiled start limit)
    (return-from bounded-run :too-big))
  (let* ((program (compiled-thompson-regex-program compiled))
         (multiline (compiled-thompson-regex-multiline compiled))
         (n (tp-n program))
         (stride (tp-mark-stride program))
         (bits (* n stride (1+ (- limit start))))
         (kinds (tp-kinds program))
         (tests (tp-tests program))
         (asserts (tp-asserts program))
         (next1 (tp-next1 program))
         (next2 (tp-next2 program))
         (group-open (tp-group-open program))
         (group-close (tp-group-close program))
         (close-base (tp-close-base program))
         (w (tp-row-width program))
         (scratch (%borrow-bt compiled w))
         (row (bts-row scratch))
         (stack (bts-stack scratch))
         (sp 0)
         (visited (bts-visited scratch)))
    (declare (type fixnum n stride bits w sp)
             (type (simple-array fixnum (*)) stack row next1 next2 group-open group-close close-base)
             (type simple-bit-vector visited))
    (when (< (length visited) bits)
      (setf visited (make-array (max bits (* 2 (length visited))) :element-type 'bit)
            (bts-visited scratch) visited))
    (fill visited 0 :end bits)
    (when (/= (length row) w)
      (setf row (make-array w :element-type 'fixnum) (bts-row scratch) row))
    (fill row -1)
    (macrolet ((push3 (a b c)
                 `(progn
                    (when (> (+ sp 3) (length stack))
                      (let ((bigger (make-array (* 2 (length stack)) :element-type 'fixnum)))
                        (replace bigger stack)
                        (setf stack bigger (bts-stack scratch) bigger)))
                    (setf (aref stack sp) ,a (aref stack (+ sp 1)) ,b (aref stack (+ sp 2)) ,c)
                    (incf sp 3)))
               ;; a state to explore, unless its successor is null
               (explore (id pos k)
                 `(let ((id* ,id)) (when (>= id* 0) (push3 id* ,pos ,k))))
               ;; a row cell to put back when the route below fails
               (save (cell)
                 `(let ((cell* ,cell)) (push3 (- -1 cell*) (aref row cell*) 0))))
      (let ((result
              (progn
                (explore (tp-start program) start 0)
                (loop
                  (when (zerop sp) (return nil))
                  (decf sp 3)
                  (let ((a (aref stack sp)) (pos (aref stack (+ sp 1))) (k (aref stack (+ sp 2))))
                    (declare (type fixnum a pos k))
                    (if (minusp a)
                        (setf (aref row (- -1 a)) pos)        ; a restore: POS holds the old value
                        (let ((bit (the fixnum (+ (the fixnum (* (the fixnum (+ (the fixnum (* (the fixnum (- pos start)) n)) a)) stride)) k))))
                          (%check-loop-context k stride)
                          (when (zerop (sbit visited bit))
                            (setf (sbit visited bit) 1)
                            (ecase (svref kinds a)
                              (:accept (return pos))
                              (:match
                               (let ((test (svref tests a)))
                                 (cond (test
                                        (when (and (< pos limit) (funcall (the function test) (schar input pos)))
                                          (explore (aref next1 a) (1+ pos) 0)))
                                       ((plusp (aref group-open a))
                                        (let ((cell (1- (aref group-open a))))
                                          (save cell)
                                          (setf (aref row cell) pos)
                                          (explore (aref next1 a) pos k)))
                                       ((plusp (aref group-close a))
                                        (let ((base (aref close-base a)))
                                          (save base) (save (1+ base))
                                          (setf (aref row base) (aref row (1- (aref group-close a)))
                                                (aref row (1+ base)) pos)
                                          (explore (aref next1 a) pos k)))
                                       (t (explore (aref next1 a) pos k)))))
                              ;; next2 pushed first, so next1 is tried first
                              (:split (explore (aref next2 a) pos k)
                                      (explore (aref next1 a) pos k))
                              (:loop-enter (explore (aref next1 a) pos (1+ k)))
                              (:loop-exit (explore (aref next1 a) pos (max 0 (1- k))))
                              (:loop-back (if (plusp k)
                                              (explore (aref next2 a) pos k)
                                              (explore (aref next1 a) pos 1)))
                              (:assert (when (check-assert (svref asserts a) input pos end multiline)
                                         (explore (aref next1 a) pos k))))))))))))
        (multiple-value-prog1
            (if result
                (values start result
                        (and (tp-capture-table program) (plusp w)
                             (%row-groups program (tp-capture-table program) row)))
                (values nil nil nil))
          (%publish (compiled-thompson-regex-bt compiled) scratch))))))

(defun %exact-groups (compiled input s e end)
  "(values s e groups) for a capture zone's match [S, E): the bounded
   backtracker's groups when its bitmap fits and it is enabled, else
   :native's executor's — the same path either way."
  (multiple-value-bind (ms me groups)
      (if *bounded-backtracker-enabled*
          (bounded-run compiled input s end e)
          :too-big)
    (if (eq ms :too-big)
        (let* ((native (compiled-thompson-regex-exact compiled))
               (m (execute-backtracking (compiled-nfa-regex-start-state native) input s end
                                        (compiled-nfa-regex-table native)
                                        (compiled-nfa-regex-multiline native))))
          (if m
              (values (match-result-start m) (match-result-end m) (match-result-groups m))
              (error "exact captures: the span [~d, ~d) has no backtracking match" s e)))
        (progn
          (unless (eql me e)
            (error "exact captures: the bounded backtracker ends at ~a, the span at ~d" me e))
          (values ms me groups)))))

;;;; delegate.lisp — sub-expression delegation: the backtracker hands the
;;;; parts of a pattern that need no backtracking to the linear engine.
;;;;
;;;; The back-port of fancy-regex's hybrid (docs.rs fancy-regex; its
;;;; src/compile.rs, read 2026-09-24; narrative
;;;; heddle-delegation-no-pcre2-2026-09). ROUTING already works per whole
;;;; pattern: a pattern with no back-reference goes to :thompson entire
;;;; (REGEX-ROUTING-INFO). What fancy-regex adds is the same decision one
;;;; level down, INSIDE a pattern that must run on the backtracker: its
;;;; non-hard sub-expressions still run on the linear engine.
;;;;
;;;; HARD, here: a back-reference, or a group some back-reference NAMES
;;;; (its captured text decides a later match, so every way of capturing it
;;;; must stay open to backtracking — fancy-regex's analyze marks the same).
;;;; Neither may be delegated, nor may a run containing a capture-ZONE
;;;; group (AST-CAPTURE-ZONE-P): there F&O 3.1 permits two answers, and
;;;; delegation must never change which one :native gives.
;;;;
;;;; WHICH RUNS, and why each preserves the backtracker's answer:
;;;;
;;;; - A FIXED-SIZE run anywhere. It has one end position, so there is
;;;;   nothing to backtrack INTO; and since it holds no referenced group,
;;;;   nothing after it depends on HOW it matched. The linear engine's
;;;;   priority-first match is the path the backtracker would have taken.
;;;; - The run AFTER THE LAST HARD CHILD of a sequence nothing follows (the
;;;;   pattern's tail), of any length. Nothing after it can fail, so its
;;;;   priority-first match is the backtracker's first success too.
;;;;
;;;; A delegate is a :thompson program over the run, forced ANCHORED at the
;;;; position it is asked at (anchors stay absolute: `^' is still position
;;;; 0), run with THOMPSON-RUN — the Pike VM's priority match, not
;;;; LEX-TOKEN's longest, which would read `a|ab' as `ab'.

(in-package #:heddle)

(defstruct rx-delegate
  "A run of a hard pattern handed to the linear engine — see this file.
   BODY is the run (one node or an RX-SEQUENCE), GROUP-COUNT the pattern's,
   GROUPS the numbers of the groups inside BODY."
  (body nil)
  (group-count 0 :type fixnum)
  (groups nil :type list))

(defun %const-size (node)
  "The one length NODE can match, or NIL when it has more than one."
  (typecase node
    ((or rx-literal rx-dot rx-char-class rx-property rx-xml-class rx-shorthand rx-char-predicate) 1)
    ((or rx-anchor rx-empty) 0)
    (rx-sequence (loop for c in (rx-sequence-children node)
                       for s = (%const-size c)
                       unless s return nil
                       sum s))
    (rx-alternation (let ((sizes (mapcar #'%const-size (rx-alternation-branches node))))
                      (and (every #'identity sizes)
                           (every (lambda (s) (= s (first sizes))) sizes)
                           (first sizes))))
    (rx-group (%const-size (rx-group-body node)))
    (rx-quantifier (let ((s (%const-size (rx-quantifier-body node))))
                     (and s (eql (rx-quantifier-min node) (rx-quantifier-max node))
                          (* s (rx-quantifier-min node)))))
    (t nil)))

(defun %referenced-groups (ast)
  (let (refs)
    (%ast-some-node-p ast (lambda (n) (when (rx-backref-p n) (pushnew (rx-backref-index n) refs)) nil))
    refs))

(defun %hard-p (node refs)
  (%ast-some-node-p node (lambda (n) (or (rx-backref-p n)
                                         (and (rx-group-p n) (member (rx-group-index n) refs))))))

(defun %groups-in (nodes)
  (let (gs)
    (dolist (n nodes)
      (%ast-some-node-p n (lambda (x) (when (rx-group-p x) (push (rx-group-index x) gs)) nil)))
    gs))

(defun %worth-delegating-p (nodes)
  "More than one character test's worth: a single literal or class is a
   step the backtracker takes for less than a call into the linear engine
   costs."
  (or (rest nodes)
      (typep (first nodes) '(or rx-quantifier rx-alternation rx-group rx-sequence))))

(defun %delegate-run (nodes group-count)
  "NODES as one RX-DELEGATE, or NODES unchanged when not worth it or not
   safe (a capture zone), or when the linear engine would have to unroll it
   past +NFA-STATE-LIMIT+: `^(b)\\1a{100000}$' handed a{100000} to a
   :thompson compile that refuses it, where the backtracker, which counts,
   takes it (plan-0233)."
  (let ((body (if (rest nodes) (make-rx-sequence :children nodes) (first nodes))))
    (if (and (%worth-delegating-p nodes)
             (not (ast-capture-zone-p body))
             (<= (ast-nfa-size-estimate body) +nfa-state-limit+))
        (list (make-rx-delegate :body body :group-count group-count :groups (%groups-in nodes)))
        nodes)))

(defun %delegate-node (node tail refs group-count)
  "NODE with its delegable runs replaced; TAIL when nothing follows NODE in
   the pattern."
  (typecase node
    (rx-sequence
     (let* ((children (rx-sequence-children node))
            (last-hard (position-if (lambda (c) (%hard-p c refs)) children :from-end t))
            (out '())
            (run '()))
       (flet ((flush ()
                (when run
                  (setf out (revappend (%delegate-run (nreverse run) group-count) out)
                        run '()))))
         (loop for c in children
               for k from 0
               do (cond
                    ;; the tail run: everything after the last hard child
                    ((and tail (or (null last-hard) (> k last-hard)))
                     (push c run))
                    ((and (not (%hard-p c refs)) (%const-size c))
                     (push c run))
                    (t (flush)
                       (push (%delegate-node c (and tail (= k (1- (length children)))) refs group-count)
                             out))))
         (flush))
       (let ((children (nreverse out)))
         (if (null (rest children)) (first children) (make-rx-sequence :children children)))))
    (rx-group
     (make-rx-group :index (rx-group-index node) :name (rx-group-name node)
                    :body (%delegate-node (rx-group-body node) tail refs group-count)))
    (rx-alternation
     (make-rx-alternation :branches (mapcar (lambda (b) (%delegate-node b tail refs group-count))
                                            (rx-alternation-branches node))))
    (rx-quantifier
     (make-rx-quantifier :body (%delegate-node (rx-quantifier-body node) nil refs group-count)
                         :min (rx-quantifier-min node) :max (rx-quantifier-max node)
                         :lazy-p (rx-quantifier-lazy-p node)))
    (t node)))

(defun delegate-subexpressions (ast group-count)
  "AST — a pattern bound for the backtracker — with its delegable runs
   replaced by RX-DELEGATE nodes, as a NEW tree (the original still builds
   the capture table). Unchanged when the pattern has no back-reference
   (it is not the backtracker's then) or names its groups."
  (if (or (not (ast-has-backrefs ast))
          ;; nor one with a look-around, which the walk below does not know
          (ast-has-lookaround ast)
          (%ast-some-node-p ast (lambda (n) (and (rx-group-p n) (rx-group-name n)))))
      ast
      (%delegate-node ast t (%referenced-groups ast) group-count)))

(defun %dfa-span-ok-p (body sub)
  "May the delegate for BODY take its span from the lazy DFA's longest
   prefix? Only when the longest match IS the match — a fixed size — and
   no group needs recording, and no anchor asks where it is: the DFA's
   start state holds `^' at the position it starts from, not at 0, and a
   multiline anchor reads the characters around it."
  (and (%const-size body)
       (null (%groups-in (list body)))
       (not (%ast-some-node-p body (lambda (n) (and (rx-anchor-p n)
                                                    (member (rx-anchor-kind n) '(:start :line-start :line-end))))))
       (not (tp-context-asserts (compiled-thompson-regex-program sub)))
       (%dfa-eligible-p sub)))

(defmethod compile-ast-extension ((ast rx-delegate) case-insensitive single-line)
  (let* ((sub (compile-thompson-regex-from-ast (rx-delegate-body ast) (rx-delegate-group-count ast) ""
                                               :case-insensitive case-insensitive
                                               :multiline *delegate-multiline*
                                               :single-line single-line
                                               :anchored-run t))
         (accept (make-nfa-state :kind :match :char-test nil))
         (start (make-nfa-state :kind :delegate
                                :delegate (list* sub (%dfa-span-ok-p (rx-delegate-body ast) sub)
                                                 (rx-delegate-groups ast))
                                :next1 accept)))
    (setf (compiled-thompson-regex-anchored sub) t)
    (make-nfa-fragment :start start :accept accept)))

(defun %backtrack-delegate (state pos input end slots group-slot)
  "The backtracker's step at a :delegate STATE: the run's anchored match at
   POS and its groups written to SLOTS — the one end the delegation rules
   allow. (values END WRITTEN), END NIL when the run does not match there;
   WRITTEN lists (slot . value before) for each slot written, so
   EXECUTE-BACKTRACKING can undo the writes when what follows fails."
  (destructuring-bind (sub dfa-p . groups) (nfa-state-delegate state)
    (multiple-value-bind (ms me vector)
        (if (and dfa-p *dfa-enabled*)
            ;; a fixed-size, group-free, anchor-free run: its longest
            ;; prefix is its one match (%DFA-SPAN-OK-P)
            (let ((e (%dfa-longest-prefix sub (coerce input 'simple-string) pos end)))
              (values (and e pos) e nil))
            (thompson-run sub (coerce input 'simple-string) pos end (and groups t)))
      (when (and ms (= ms pos))
        (values me
                (loop for g in groups
                      for slot = (aref group-slot g)
                      collect (cons slot (aref slots slot))
                      do (setf (aref slots slot) (and vector (svref vector g)))))))))

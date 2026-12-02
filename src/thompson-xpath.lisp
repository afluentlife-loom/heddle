;;;; thompson-xpath.lisp — the :thompson backend's XPath-dialect methods: its
;;;; string compile entry, and fn:replace / fn:tokenize with the dialect's
;;;; replacement syntax and FORX0003 rule. Part of heddle/xpath;
;;;; the engine itself is thompson.lisp, in regex-core (docs/regex-engine-scope.md D′).

(in-package #:heddle)

(defun %trailing-lookahead-rewrite (ast group-count)
  "(values rewritten hidden) when AST's only look-arounds are positive
   lookaheads that END it, else NIL: REWRITTEN is AST with each such
   lookahead `(?=Y)` replaced by a capturing group around Y, numbered past
   GROUP-COUNT, and HIDDEN those numbers. A new tree where it differs; AST
   is left as it was.

   X(?=Y) and X(Y) match from the same places, by the same way through X,
   and capture the same in Y: a backtracker tries X's ways in order and for
   each asks Y, taking the first way Y matches, which is the order the
   automaton's threads are kept in for XY. What differs is where the match
   ENDS, and the hidden group's start says. So the lookahead need not be the
   backtracker's, and the search DFAs, the skips and the cached lists serve
   a pattern that has one.

   'Ends it': the lookahead is the whole pattern, the last piece of its
   top-level sequence, or so in an alternative of its top-level alternation
   (the others having no look-around). Not `X(?=Y)$`: the `$` asks of where
   X ended, and after Y it would ask of somewhere else. Not a negative
   lookahead, which no XY says; nor one inside a group or a repeat, or with
   a look-around inside it."
  (let ((next group-count) (hidden '()))
    (labels ((plain-p (node) (not (ast-has-lookaround node)))
             (lookahead-p (node)
               (and (rx-lookaround-p node)
                    (not (rx-lookaround-behind-p node))
                    (not (rx-lookaround-negated-p node))
                    (plain-p (rx-lookaround-body node))))
             (as-group (node)
               (push (incf next) hidden)
               (make-rx-group :index next :body (rx-lookaround-body node)))
             (branch (node)
               ;; NODE rewritten, :PLAIN when it has no look-around, or NIL
               (cond ((plain-p node) :plain)
                     ((lookahead-p node) (as-group node))
                     ((rx-sequence-p node)
                      (let* ((children (rx-sequence-children node))
                             (last (car (last children))))
                        (and (lookahead-p last)
                             (every #'plain-p (butlast children))
                             (make-rx-sequence :children (append (butlast children)
                                                                 (list (as-group last)))))))
                     (t nil))))
      (let ((rewritten
              (if (rx-alternation-p ast)
                  (let ((branches (mapcar (lambda (b) (let ((r (branch b))) (if (eq r :plain) b r)))
                                          (rx-alternation-branches ast))))
                    (and (notany #'null branches)
                         (make-rx-alternation :branches branches)))
                  (let ((r (branch ast)))
                    (and r (not (eq r :plain)) r)))))
        (and rewritten hidden
             (values rewritten (nreverse hidden)))))))

(defun %trailing-lookahead-splice (ast)
  "AST, one %TRAILING-LOOKAHEAD-REWRITE takes, with each lookahead replaced
   by its body where it stood: XY for X(?=Y). A body that is a sequence
   gives its pieces to the sequence it ends, so that they stand at the top
   level. A new tree where it differs."
  (labels ((splice (node)
             (cond ((rx-lookaround-p node) (rx-lookaround-body node))
                   ((and (rx-sequence-p node)
                         (rx-lookaround-p (car (last (rx-sequence-children node)))))
                    (let ((body (rx-lookaround-body (car (last (rx-sequence-children node))))))
                      (make-rx-sequence
                       :children (append (butlast (rx-sequence-children node))
                                         (if (rx-sequence-p body)
                                             (rx-sequence-children body)
                                             (list body))))))
                   (t node))))
    (if (rx-alternation-p ast)
        (make-rx-alternation :branches (mapcar #'splice (rx-alternation-branches ast)))
        (splice ast))))

(defstruct compiled-trailing-regex
  "A pattern that ends in a positive lookahead, compiled for :thompson
   (%TRAILING-LOOKAHEAD-REWRITE): INNER is the pattern with each lookahead's
   body in a hidden group, HIDDEN those groups' numbers, and GROUP-COUNT the
   pattern's own count. A match of INNER is a match of the pattern that ends
   where the hidden group of its alternative began, with the hidden groups
   left off its vector.

   BARE is the pattern with each lookahead's body spliced in where it
   stood, no group about it: XY. Whether the pattern matches is whether XY
   does, and with the body's pieces at the top level a test for a match
   may start from a literal or a class among them, which a group hides:
   `[a-z]+ \\d+(?=x)` missing over 99 KB took 109 us by INNER and 17 by
   BARE (2026-10-13)."
  (inner nil)
  (bare nil)
  (hidden '() :type list)
  (group-count 0 :type fixnum)
  (pattern "" :type string))

(defun %trailing-match (cr inner-match)
  "The pattern's match for INNER-MATCH, a match of CR's inner regex, or NIL
   for NIL: its end brought back to where the lookahead stood, and its
   groups the pattern's own. A group captured in the lookahead keeps its
   place, past the match's end."
  (when inner-match
    (let* ((groups (match-result-groups inner-match))
           (count (compiled-trailing-regex-group-count cr))
           (end (or (loop for number in (compiled-trailing-regex-hidden cr)
                          for pair = (and (< number (length groups)) (svref groups number))
                          when pair return (car pair))
                    ;; an alternative with no lookahead: the match's own end
                    (match-result-end inner-match))))
      (make-match-result :start (match-result-start inner-match)
                         :end end
                         :groups (subseq groups 0 (min (length groups) (1+ count)))))))

(defmethod xpath-regex-match-p ((cr compiled-trailing-regex) input)
  ;; whether X(?=Y) matches anywhere is whether XY does
  (xpath-regex-match-p (compiled-trailing-regex-bare cr) input))

(defmethod xpath-regex-match-range-p ((cr compiled-trailing-regex) buffer start end)
  (xpath-regex-match-range-p (compiled-trailing-regex-bare cr) buffer start end))

(defmethod xpath-regex-reads-octets-p ((cr compiled-trailing-regex))
  (xpath-regex-reads-octets-p (compiled-trailing-regex-bare cr)))

(defmethod xpath-regex-scan ((cr compiled-trailing-regex) input &key (start 0))
  (%trailing-match cr (xpath-regex-scan (compiled-trailing-regex-inner cr) input :start start)))

(defmethod xpath-regex-scan-all ((cr compiled-trailing-regex) input)
  ;; One search of the inner regex a match, each from where the last match
  ;; of the PATTERN ended, which is before where the inner's did: the text a
  ;; lookahead read is still there for the next match to take. A zero-width
  ;; match is stepped over from its own position, as every backend steps.
  ;;
  ;; THOMPSON-RUN is asked itself, and the pattern's match made from what it
  ;; hands back: through the inner regex's own scan and %TRAILING-MATCH each
  ;; match was made twice, and `.(?=(.))`, which matches at every character,
  ;; took 100 ns a match where the backtracker took 82 (2026-10-13).
  (let* ((s (coerce input 'simple-string))
         (len (length s))
         (inner (compiled-trailing-regex-inner cr))
         (hidden (compiled-trailing-regex-hidden cr))
         (keep (1+ (compiled-trailing-regex-group-count cr)))
         (head (list nil))
         (tail head)
         (pos 0))
    (declare (type fixnum len pos keep))
    (loop while (<= pos len)
          do (multiple-value-bind (ms me groups) (thompson-run inner s pos len t)
               (when (null ms) (return))
               (let* ((groups (or groups (make-array 1 :initial-element nil)))
                      (end (or (dolist (number hidden)
                                 (let ((pair (and (< number (length groups)) (svref groups number))))
                                   (when pair (return (car pair)))))
                               me)))
                 (declare (type simple-vector groups) (type fixnum end))
                 (setf tail (setf (cdr tail)
                                  (list (make-match-result
                                         :start ms :end end
                                         :groups (subseq groups 0 (min (length groups) keep))))))
                 (setf pos (if (= ms end) (1+ end) end)))))
    (cdr head)))

(defmethod xpath-regex-replace-all ((cr compiled-trailing-regex) input replacement)
  (let ((parts (parse-replacement-parts replacement (compiled-trailing-regex-group-count cr)))
        (matches (xpath-regex-scan-all cr input)))
    (if (null matches)
        input
        (%replace-matches (coerce input 'simple-string) matches parts))))

(defmethod xpath-regex-split ((cr compiled-trailing-regex) input)
  ;; As :native's, which had every look-around pattern before this: the
  ;; pattern's own condition (it matches the empty string) is the error, and
  ;; a zero-length match a lookahead allows in a longer string is a place to
  ;; split at.
  (if (string= input "")
      nil
      (progn
        (when (xpath-regex-match-p cr "")
          (error "XPath regex: pattern matches empty string in fn:tokenize"))
        (let ((tokens '()) (pos 0))
          (dolist (m (xpath-regex-scan-all cr input))
            (push (subseq input pos (match-result-start m)) tokens)
            (setf pos (match-result-end m)))
          (push (subseq input pos) tokens)
          (nreverse tokens)))))

(defmethod compile-xpath-regex-with-backend
    ((backend (eql :thompson)) pattern &key case-insensitive multiline
                                            single-line extended quote)
  (multiple-value-bind (ast group-count names lookaround)
      (parse-regex pattern
                   :case-insensitive case-insensitive
                   :single-line single-line
                   :extended extended
                   :quote quote)
    (declare (ignore names))
    (flet ((compiled (ast group-count)
             (compile-thompson-regex-from-ast ast group-count pattern
                                              :case-insensitive (and case-insensitive #'case-fold-char)
                                              :multiline multiline
                                              :single-line single-line)))
      (if (not lookaround)
          (compiled ast group-count)
          ;; A look-around asks a pattern of a position without consuming,
          ;; and the simulation has no thread that does that. One that ends
          ;; the pattern needs none: its body becomes a hidden group
          ;; (%TRAILING-LOOKAHEAD-REWRITE). Any other is refused here, by
          ;; name, as a back-reference is in the compile. The parser says
          ;; whether there is one; only this dialect's parser makes one.
          (multiple-value-bind (rewritten hidden)
              (and *trailing-lookahead-enabled*
                   (not (ast-has-backrefs ast))
                   (%trailing-lookahead-rewrite ast group-count))
            (unless rewritten
              (error "XPath regex: look-around assertions are not supported by the ~
                      :thompson backend, but a positive lookahead that ends the ~
                      pattern; use :native"))
            (make-compiled-trailing-regex
             :inner (compiled rewritten (+ group-count (length hidden)))
             :bare (compiled (%trailing-lookahead-splice ast) group-count)
             :hidden hidden
             :group-count group-count
             :pattern pattern))))))

(defmethod xpath-regex-replace-all ((cr compiled-thompson-regex) input replacement)
  ;; The GROUP COUNT, not 0: until C4 this parsed `$1` against a pattern of
  ;; no groups, so `[$1]` wrote "[]" while SCAN returned the group — a C1
  ;; omission nothing saw because routing kept grouped patterns off this
  ;; backend. Guard 18's backtracking-table parity found it (2026-09-15). A
  ;; tagged machine has no single numbering and keeps 0.
  (let* ((table (tp-capture-table (compiled-thompson-regex-program cr)))
         (parts (parse-replacement-parts replacement
                                         (if table (capture-table-group-count table) 0)))
         (matches (xpath-regex-scan-all cr input)))
    (if (null matches)
        input
        (%replace-matches (coerce input 'simple-string) matches parts))))

(defmethod xpath-regex-split ((cr compiled-thompson-regex) input)
  ;; THE SPEC'S OWN CONDITION, not a proxy for it. F&O fn:tokenize
  ;; raises err:FORX0003 when `matches("", $pattern)` is true — a
  ;; question about the PATTERN, asked directly here. The scan-based
  ;; test below (does any FOUND match have zero length?) was standing
  ;; in for it and is not equivalent: `^(?:.*)$` against "abc" yields
  ;; the single non-empty match 0..3, so nothing looked zero-length and
  ;; this method happily returned ("" "") where the spec demands an
  ;; error.
  ;;
  ;; Found 2026-08-20 by guard 18, when :auto routing made this the
  ;; DEFAULT path for anchored group-free patterns and the new
  ;; parity check compared it against :pcre2, which raises. A dormant
  ;; conformance defect in a non-default backend became a live one the
  ;; moment routing pointed real traffic at it — which is the whole
  ;; reason that guard compares against the backend :auto replaced.
  ;;
  ;; ORDERING, deliberately matched to the other three backends rather
  ;; than reasoned from the spec: the zero-length-input early return
  ;; comes FIRST, so tokenize("", p) returns the empty sequence even
  ;; when p matches "". :pcre2, :ppcre and :native all do this. Whether
  ;; that order is right is a real question — F&O states the error as a
  ;; property of the PATTERN — but it is a pre-existing question about
  ;; all four backends, and settling it inside a routing change would
  ;; be exactly the silent semantic drift routing must not cause.
  ;; Logged to the backlog instead.
  (if (string= input "")
      nil
      (let ((matches (xpath-regex-scan-all cr input)))
        (when (xpath-regex-match-p cr "")
          (error "XPath regex: pattern matches empty string in fn:tokenize"))
        ;; No second check of the matches. There was one, a backstop
        ;; that refused any zero-length match, on the ground that in a
        ;; dialect with no look-around such a match implies the pattern
        ;; matches "". 4.0's `\b` is no look-around and breaks that: on
        ;; "abc" it matches at 0 and at 3 and does not match "", and this
        ;; method refused it where :native split it (the engine's session,
        ;; 2026-10-14). The condition above is the spec's; a zero-length
        ;; match in a longer string is a place to split at, as it is for
        ;; :native and for a pattern that ends in a lookahead.
        (let ((parts '()) (pos 0))
          (dolist (m matches)
            (push (subseq input pos (match-result-start m)) parts)
            (setf pos (match-result-end m)))
          (push (subseq input pos) parts)
          (nreverse parts)))))

(define-brief-printer compiled-trailing-regex (o s)
  (%print-pattern (compiled-trailing-regex-pattern o) s))

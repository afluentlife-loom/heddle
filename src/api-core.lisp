;;;; api-core.lisp — the engine's protocol and its backtracking engine, with
;;;; no dialect in it: the match/scan generics, the :native engine compiled
;;;; from an AST, and the capture readers. Part of heddle,
;;;; which depends on nothing (docs/regex-engine-scope.md D′). The XPath string
;;;; dialect's compile entry, routing, cache and replacement syntax are in
;;;; api.lisp (heddle/xpath).

(in-package #:heddle)

;;; ===================================================================
;;; Protocol generics
;;; ===================================================================

(defgeneric xpath-regex-match-p (compiled-regex input)
  (:documentation
   "True if COMPILED-REGEX matches ANY PART of INPUT — an unanchored
    SEARCH, not a full-string match.

    This docstring said the opposite for a long time (\"fully matches
    … anchored at both ends\"), while all three implementations and
    every caller did the unanchored thing. That is the dangerous
    direction for a contract to be wrong in: a caller who believes it
    omits the anchors, and a pattern facet that should reject `xay` for
    `a` quietly accepts it. Corrected 2026-08-20 after the disagreement
    was noticed between this text and the methods below it.

    fn:matches IS an unanchored search — XPath 2.0 F&O §5.6.3 — because
    the pattern is expected to carry its own ^ and $ when it wants
    them. XSD xs:pattern is the opposite: implicitly anchored to the
    whole lexical form. The XSD side therefore wraps the pattern in
    `^(?:…)$` before compiling (see COMPILE-SINGLE-FACET for :pattern),
    which is required, not belt-and-braces.

    COST, measured 2026-08-20 on the :pcre2 backend with a pre-compiled
    pattern: ~181 ns and 117 bytes per call given a string; ~334 ns and
    688 bytes if the caller has to build the string from octets first.
    INPUT must be a string — there is no (buffer, start, end) entry
    point, and SCAN takes :START but no :END, so matching a substring
    costs a SUBSEQ. See backlog_scan_performance OPEN 4."))

(defgeneric xpath-regex-match-range-p (compiled-regex buffer start end)
  (:documentation
   "True if COMPILED-REGEX matches anywhere in the UTF-8 octets
    BUFFER[START,END) — the entry point for a caller holding BYTES.

    Exists because every other entry takes a STRING, so a caller with a
    borrowed byte range (the scanner's text runs, an mmap, a socket
    buffer) had to materialise one first. Measured cost of that
    materialisation, 2026-08-20: ~120-130 ns and ~570 bytes per value,
    uniformly across backends. See backlog_scan_performance OPEN 4.

    The DEFAULT method decodes and delegates, so every backend answers
    correctly the day this generic appears; a backend that can do
    better overrides it. That ordering is deliberate — the API should
    not wait on the optimisation."))

(defun %range-error (buffer start end)
  "The TYPE-ERROR %CHECK-RANGE signals: for BUFFER not a vector, START or
   END not a fixnum, or either outside [0, BUFFER's length]."
  (check-type buffer vector)
  (check-type start fixnum)
  (check-type end fixnum)
  (let ((length (length buffer)))
    (unless (<= 0 start length)
      (error 'type-error :datum start :expected-type `(integer 0 ,length)))
    (unless (<= 0 end length)
      (error 'type-error :datum end :expected-type `(integer 0 ,length))))
  (values))

;; The range entry's arguments, checked in standard code: SBCL treats a type
;; declaration as an assertion and so refused bad bounds deeper down, by
;; luck of where they were declared; CCL does not, and read on (a float
;; bound accepted, an index past the end another condition's class).
(declaim (inline %check-range))

(defun %check-range (buffer start end)
  "Signal a TYPE-ERROR unless BUFFER is a vector and START and END are
   fixnums each within [0, BUFFER's length]: the range entry's contract
   (XPATH-REGEX-MATCH-RANGE-P), the same on every implementation. START
   past END is no error: an empty range, which matches nothing. Inline,
   the test only; the error is %RANGE-ERROR's, out of line."
  (unless (and (typep start 'fixnum) (typep end 'fixnum) (vectorp buffer)
               (<= 0 start (length buffer)) (<= 0 end (length buffer)))
    (%range-error buffer start end))
  (values))

(defmethod xpath-regex-match-range-p (compiled-regex buffer start end)
  ;; The octets made a string by heddle's own decoder (%UTF8-STRING,
  ;; charset.lisp), not the host's: SBCL's OCTETS-TO-STRING signals on
  ;; ill-formed UTF-8 and CCL's substitutes U+FFFD by another rule, so
  ;; every backend but :thompson answered differently on each
  ;; (plan-1010). One U+FFFD per maximal subpart, everywhere. Any vector
  ;; of octets is read as it lies, so no copy is made first.
  (%check-range buffer start end)
  (xpath-regex-match-p compiled-regex (%utf8-string buffer start end)))

(defgeneric xpath-regex-reads-octets-p (compiled-regex)
  (:documentation
   "True when XPATH-REGEX-MATCH-RANGE-P reads COMPILED-REGEX's input as
    the octets it is handed — in place, or through the regex's own
    scratch — and NIL when it makes a string of them first, as the
    default method does (OCTETS-TO-STRING, a fresh string each call).

    For a caller that holds a value both ways, as octets in a buffer and
    as a string it has made of them already and keeps: where this is NIL
    the string's match is the cheaper one. A back-reference pattern, on
    the :NATIVE backtracker, missing over 99 KB took 534 us a call from
    the octets against 189 from the string (2026-10-10).")
  (:method (compiled-regex)
    (declare (ignore compiled-regex))
    nil))

(defgeneric xpath-regex-range-matcher (compiled-regex)
  (:documentation
   "A function of (BUFFER START END) that answers as
    XPATH-REGEX-MATCH-RANGE-P answers for COMPILED-REGEX: true if it
    matches anywhere in the UTF-8 octets BUFFER[START, END).

    For a caller that asks one regex of many values (a schema's pattern
    facet, of every value of its type in a document): made once and kept,
    the function is called with no generic dispatch, and a backend that
    knows what kind of regex it has settles that when the function is
    made, not at every call. A date's facet over ten octets took 16.7 ns
    through XPATH-REGEX-MATCH-RANGE-P and 8.3 through this; a Greek word
    took 21 either way (2026-10-10, Apple M5).

    The function holds COMPILED-REGEX and nothing of its caches, so it
    stays right for as long as the regex does, whatever is cleared or
    rebuilt beneath it, and may be called from several threads as the
    range entry may. The DEFAULT method's function calls the range entry.")
  (:method (compiled-regex)
    (lambda (buffer start end)
      (xpath-regex-match-range-p compiled-regex buffer start end))))

(defgeneric xpath-regex-scan (compiled-regex input &key start)
  (:documentation
   "Find the first match of COMPILED-REGEX anywhere in INPUT.
    Returns MATCH-RESULT or NIL."))

(defgeneric xpath-regex-scan-all (compiled-regex input)
  (:documentation
   "Find all non-overlapping matches in INPUT.
    Returns a list of MATCH-RESULT objects."))

(defgeneric xpath-regex-scan-range (compiled-regex buffer start end &key from)
  (:documentation
   "The first match of COMPILED-REGEX in the UTF-8 octets BUFFER[START, END),
    as two values, its start and its end as indexes into BUFFER, or NIL:
    XPATH-REGEX-SCAN for a caller holding octets, as
    XPATH-REGEX-MATCH-RANGE-P is XPATH-REGEX-MATCH-P's. The span only: no
    groups.

    FROM, START by default, is where the search begins, the value still
    being all of [START, END): the next match after one that ended at E is
    asked for with :FROM E (or the octet after it, where the match was
    empty), and `^` and a line's start are then read as they stand in the
    value, not as if it began at FROM.

    The DEFAULT method decodes the range and asks XPATH-REGEX-SCAN, then
    counts its way back to octets, so every backend answers; one that can
    read the octets where they lie overrides it (:thompson, from its search
    DFAs). Asked again and again along a long range, the default decodes
    it each time."))

(defmethod xpath-regex-scan-range (compiled-regex buffer start end &key (from start))
  ;; the range decoded by heddle's own decoder (see the range entry's
  ;; default), FROM made a character index and the match's places made
  ;; octet indexes again by the same decoder's widths, ill-formed octets
  ;; too (%UTF8-CHAR-COUNT, %UTF8-OCTET-AFTER)
  (%check-range buffer start end)
  (unless (and (typep from 'fixnum) (<= start from end))
    (error 'type-error :datum from :expected-type `(integer ,start ,end)))
  (let* ((string (%utf8-string buffer start end))
         (match (xpath-regex-scan compiled-regex string
                                  :start (%utf8-char-count buffer start from end))))
    (when match
      (let ((s (%utf8-octet-after buffer start end (match-result-start match))))
        (values s (%utf8-octet-after buffer s end (- (match-result-end match)
                                                     (match-result-start match))))))))

(defun %after-empty-match (buffer e end)
  "Where a scan of the UTF-8 octets BUFFER[.., END) goes on from after an
   empty match at E: past the character there, as the decoder reads it
   (%UTF8-CHAR-AT*, ill-formed octets too), or past END when E is the end."
  (declare (type fixnum e end))
  (if (>= e end)
      (1+ end)
      (+ e (the fixnum (nth-value 1 (%utf8-char-at* buffer e end))))))

(defgeneric xpath-regex-map-range (function compiled-regex buffer start end)
  (:documentation
   "Call FUNCTION with the start and the end of every match of
    COMPILED-REGEX in the UTF-8 octets BUFFER[START, END), in order, the two
    as indexes into BUFFER, and return how many there were: the matches
    XPATH-REGEX-SCAN-ALL finds in the string those octets are, found as
    XPATH-REGEX-SCAN-RANGE finds one, each search from the last match's end
    (past the next character, after an empty one). Spans only, and nothing
    made for them: what to keep is FUNCTION's to decide.

    The DEFAULT method asks XPATH-REGEX-SCAN-RANGE for each."))

(defmethod xpath-regex-map-range (function compiled-regex buffer start end)
  (let ((from start) (count 0))
    (loop
      (multiple-value-bind (s e) (xpath-regex-scan-range compiled-regex buffer start end :from from)
        (when (null s) (return count))
        (funcall function s e)
        (incf count)
        (setf from (if (/= s e) e (%after-empty-match buffer e end)))
        (when (> from end) (return count))))))

;;; ===================================================================
;;; Native backend: compiled-nfa-regex
;;; ===================================================================

(defstruct compiled-nfa-regex
  "Compiled XPath regex using native NFA engine."
  (start-state nil)
  (accept-state nil)
  (num-groups 0 :type fixnum)
  ;; Where each group's capture lives (BUILD-CAPTURE-TABLE) — the executor
  ;; addresses captures by its slots.
  (table nil)
  (has-backrefs nil :type boolean)
  (multiline nil :type boolean)
  ;; The pattern can only match at position 0, so SCAN skips its
  ;; retry loop. Computed once at compile time from the AST — see
  ;; AST-START-ANCHORED-P for why it is deliberately conservative.
  (anchored nil :type boolean)
  ;; Where an unanchored search's matches can begin (prefilter.lisp), or
  ;; NIL: NFA-SCAN tries only those positions.
  (prefilter nil)
  (pattern "" :type string))

(defun compile-nfa-regex-from-ast (ast group-count pattern
                                   &key case-insensitive multiline single-line)
  "A COMPILED-NFA-REGEX from an already-parsed AST. The :native backend's
   compile step, taken apart from its parser so a front end that builds an
   AST — and may NAME its groups (RX-GROUP-NAME) — compiles through the same
   path. PATTERN is kept for display only. MULTILINE rewrites the AST's
   anchors in place, as the parser's caller always did."
  ;; the backtracker COUNTS a large counted repetition (*COUNTING-COMPILE*),
  ;; so its size is the counted one
  (check-nfa-size ast pattern t)
  (when multiline
    (transform-anchors-multiline ast))
  (let* ((frag (let ((*delegate-multiline* multiline)
                     (*counting-compile* t))
                 (compile-ast (if *delegate-subexpressions*
                                ;; A NEW tree with delegable runs replaced;
                                ;; AST itself still builds the capture table.
                                (delegate-subexpressions ast group-count)
                                ast)
                            case-insensitive single-line)))
         (accept (make-nfa-state :kind :accept)))
    (setf (nfa-state-next1 (nfa-fragment-accept frag)) accept)
    (make-compiled-nfa-regex
      :start-state (nfa-fragment-start frag)
      :accept-state accept
      :num-groups group-count
      :table (build-capture-table ast group-count)
      :has-backrefs (ast-has-backrefs ast)
      :multiline multiline
      ;; AFTER the multiline transform above, so `^` under multiline
      ;; has already become :LINE-START and correctly reports NIL.
      :anchored (ast-start-anchored-p ast)
      :prefilter (or (literal-prefilter ast case-insensitive)
                     (anchored-literal-precondition ast case-insensitive))
      :pattern pattern)))

;;; --- Native protocol methods ---

(defmethod xpath-regex-match-p :around ((cr compiled-nfa-regex) input)
  (declare (ignore input))
  (let ((*backtrack-pattern* (compiled-nfa-regex-pattern cr))) (call-next-method)))

(defmethod xpath-regex-scan :around ((cr compiled-nfa-regex) input &key start)
  (declare (ignore input start))
  (let ((*backtrack-pattern* (compiled-nfa-regex-pattern cr))) (call-next-method)))

(defmethod xpath-regex-scan-all :around ((cr compiled-nfa-regex) input)
  (declare (ignore input))
  (let ((*backtrack-pattern* (compiled-nfa-regex-pattern cr))) (call-next-method)))

(defmethod xpath-regex-match-p ((cr compiled-nfa-regex) input)
  "XPath fn:matches — true if pattern matches ANY PART of input."
  (let ((result (nfa-scan (compiled-nfa-regex-start-state cr)
                          input
                          (compiled-nfa-regex-table cr)
                          (compiled-nfa-regex-multiline cr)
                          :anchored (compiled-nfa-regex-anchored cr)
                          :prefilter (compiled-nfa-regex-prefilter cr))))
    (not (null result))))

(defmethod xpath-regex-scan ((cr compiled-nfa-regex) input &key (start 0))
  (nfa-scan (compiled-nfa-regex-start-state cr)
            input
            (compiled-nfa-regex-table cr)
            (compiled-nfa-regex-multiline cr)
            :start start
            :anchored (compiled-nfa-regex-anchored cr)
            :prefilter (compiled-nfa-regex-prefilter cr)))

(defmethod xpath-regex-scan-all ((cr compiled-nfa-regex) input)
  (nfa-scan-all (compiled-nfa-regex-start-state cr)
                input
                (compiled-nfa-regex-table cr)
                (compiled-nfa-regex-multiline cr)
                :prefilter (compiled-nfa-regex-prefilter cr)))

(defun match-capture (match name)
  "The (start . end) MATCH captured under the symbol NAME, or NIL when that
   capture did not participate or the pattern has no such name.

   Read through the match's CAPTURE-TABLE: NAME resolves to a slot, and any
   group mapped to that slot shows the slot's value in the numbered vector.
   Groups sharing a name are one capture (docs/regex-engine-scope.md N3).
   A match from a backend that keeps no table answers NIL for every name."
  (let ((table (match-result-table match)))
    (when table
      (let ((slot (capture-table-slot table name)))
        (when slot
          (svref (match-result-groups match)
                 (aref (capture-table-slot-group table) slot)))))))

(defun ast-has-backrefs (ast)
  "Check if AST contains any backref nodes."
  (cond
    ((rx-backref-p ast) t)
    ((rx-sequence-p ast) (some #'ast-has-backrefs (rx-sequence-children ast)))
    ((rx-alternation-p ast) (some #'ast-has-backrefs (rx-alternation-branches ast)))
    ((rx-group-p ast) (ast-has-backrefs (rx-group-body ast)))
    ((rx-quantifier-p ast) (ast-has-backrefs (rx-quantifier-body ast)))
    ((rx-lookaround-p ast) (ast-has-backrefs (rx-lookaround-body ast)))
    (t nil)))

(defun transform-anchors-multiline (ast)
  "Transform :start → :line-start and :end → :line-end for multiline mode."
  (cond
    ((rx-anchor-p ast)
     (case (rx-anchor-kind ast)
       (:start (setf (rx-anchor-kind ast) :line-start))
       (:end (setf (rx-anchor-kind ast) :line-end))))
    ((rx-sequence-p ast)
     (mapc #'transform-anchors-multiline (rx-sequence-children ast)))
    ((rx-alternation-p ast)
     (mapc #'transform-anchors-multiline (rx-alternation-branches ast)))
    ((rx-group-p ast)
     (transform-anchors-multiline (rx-group-body ast)))
    ((rx-quantifier-p ast)
     (transform-anchors-multiline (rx-quantifier-body ast)))
    ((rx-lookaround-p ast)
     (transform-anchors-multiline (rx-lookaround-body ast)))))

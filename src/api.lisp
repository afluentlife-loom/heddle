;;;; api.lisp — Pluggable XPath regex API.
;;;;
;;;; Protocol: CLOS generics dispatch on the compiled-regex type.
;;;; compile-xpath-regex creates the backend-specific compiled object.
;;;; Operations (match-p, scan, replace-all, split) dispatch on its type.
;;;;
;;;; To add a backend: define a compiled-*-regex class/struct,
;;;; specialize compile-xpath-regex-with-backend, and add methods
;;;; for the 4 protocol generics.

(in-package #:heddle)

;;; ===================================================================
;;; Backend selection
;;; ===================================================================

(defvar *regex-backend* :auto
  "Which regex backend to use: :auto (default), :ppcre (cl-ppcre),
   :native (NFA), :thompson (state-set simulation + lazy deterministic
   finite automaton (DFA)). Changeable at any time; affects subsequent
   compile-xpath-regex calls.

   :AUTO ROUTES PER PATTERN — see REGEX-ROUTING-INFO for the predicate
   and docs/regex-auto-routing-scope.md for why. Naming a backend
   explicitly bypasses routing entirely, which is what every existing
   guard, differential and benchmark does; that is deliberate, so a
   test that names a backend keeps meaning it forever.

   Routing exists because :thompson+DFA measured 8.5x faster than
   :pcre2 on the anchored facet shape over real corpus values, and 19x
   on the streaming stepper — and none of it was reachable while
   :pcre2 was the unconditional default.")

(defvar *auto-fallback-backend* :native
  "Where :AUTO sends everything it will not route to :thompson, and the
   configuration REGEX-ROUTING-INFO's table is chosen by.

   :NATIVE — a backtracker that speaks the XPath dialect itself, and
   delegates its non-hard runs to :thompson (delegate.lisp). Until
   2026-09-24 the PCRE2 adapter raised it to :PCRE2 when its library
   loaded; that adapter is gone (narrative
   heddle-delegation-no-pcre2-2026-09). See REGEX-ROUTING-INFO.")

(defmethod parse-pattern ((pattern string) &key case-insensitive single-line extended quote)
  "An XPath-dialect string: PARSE-REGEX, with CASE-FOLD-CHAR — the dialect's
   Unicode folding — as the fold a case-insensitive compile uses."
  (multiple-value-bind (ast group-count)
      (parse-regex pattern :case-insensitive case-insensitive :single-line single-line
                           :extended extended :quote quote)
    (values ast group-count (and case-insensitive #'case-fold-char))))

(defgeneric xpath-regex-replace-all (compiled-regex input replacement)
  (:documentation
   "Replace all matches in INPUT using REPLACEMENT string.
    REPLACEMENT uses XPath syntax: $0 = whole match, $N = group N."))

(defgeneric xpath-regex-split (compiled-regex input)
  (:documentation
   "Split INPUT by all matches. Returns list of strings.
    XPath semantics: keeps trailing empty strings.
    Signals error if pattern matches empty string."))

;;; ===================================================================
;;; Compilation — dispatches to backend
;;; ===================================================================

(defvar *regex-cache*
  (host:make-hash-table* :test 'equal :synchronized t)
  "Compiled patterns, keyed on the pattern text, the backend and every
   flag that changes the compilation.

   WHY IT EXISTS. FN:MATCHES compiles on every call, and a stylesheet
   evaluates one pattern against every candidate node: on the MOS vol 4
   transform a profile put PCRE2's JIT allocator (SLJIT_MALLOC_EXEC
   plus __MMAP) at ~15% of the whole run — the pattern was being
   PARSED and JIT-COMPILED thousands of times to answer thousands of
   questions about the same regex. The validation parse below is not
   free either; it is a full parse of the pattern string per call.

   Synchronized because the table is global and the engine runs
   transforms concurrently; an unsynchronized PUTHASH from two threads
   can corrupt an SBCL hash table, which is a far worse failure than
   the duplicate compile a benign race would cost.")

(defparameter *regex-cache-limit* 512
  "Entries kept before the cache is dropped wholesale.

   Patterns are normally authored in stylesheets, so the live set is
   small and static; but a pattern can be COMPUTED, and an unbounded
   cache of foreign-memory-holding compiled objects is a leak. Dropping
   everything is cruder than an LRU and needs no bookkeeping on the hot
   path, which is the trade that suits a set this size.")

(defun clear-regex-cache ()
  "Drop every compiled pattern. For benchmarks and for tests that
   switch backend."
  (clrhash *regex-cache*))

(defvar *trailing-lookahead-enabled* t
  "When true, a pattern whose only look-arounds are positive lookaheads
   that end it (`X(?=Y)`, or such alternatives) is :thompson's, compiled as
   X(Y) with Y in a hidden group (thompson-xpath.lisp:
   %TRAILING-LOOKAHEAD-REWRITE, COMPILED-TRAILING-REGEX). NIL leaves every
   look-around pattern to :native's backtracker; the answers are the same.
   Read when a pattern is routed and compiled.")

(defun regex-routing-info (pattern &key case-insensitive multiline single-line
                                           extended quote comments (captures t))
  "Which backend :AUTO would choose for PATTERN, and why.
   Returns (values BACKEND REASON), REASON a keyword naming the rule
   that decided it. Pure function of the pattern and its flags, so a
   caller can ask WITHOUT compiling, and the answer is the same one
   COMPILE-XPATH-REGEX acts on — there is no second copy of this
   predicate anywhere.

   D3 of the scope brief: routing is REPORTED, never silent. Someone
   who benchmarks a pattern and sees :thompson numbers must be able to
   confirm that is what ran, and someone surprised by a slow pattern
   must be able to see WHICH rule sent it to the fallback.

   ONE TABLE since 2026-09-24. There were two, chosen by
   *AUTO-FALLBACK-BACKEND* (docs/pike-vm-scope.md D10; regex-engine-scope
   C4): with PCRE2's JIT as the fallback, :thompson took only the shapes
   where it measured faster (grouped, multiline and unanchored patterns
   went to :pcre2). The :pcre2 adapter is gone (narrative
   heddle-delegation-no-pcre2-2026-09); the fallback is a backtracker, so
   linear time is worth more than the constant:
     :BACKREFERENCES — not a regular language; :thompson refuses them. The
       fallback's delegation (delegate.lisp) keeps the pattern's non-hard
       runs on :thompson all the same.
     :EXPANSION — :thompson UNROLLS a counted repetition, so
       `a{2147483647}` would ask for billions of states (QT3
       cbcl-matches-038 exhausted a 3 GB heap in the no-PCRE2 image,
       2026-09-15). Past +NFA-STATE-LIMIT+ the pattern goes to the
       fallback, :native, which counts a large repetition
       (COMPILE-COUNTED-LOOP). Until plan-0233 this was :ppcre when
       loaded, and cl-ppcre's constant-repetition matcher recursed once a
       copy: `(a){100000}` exhausted the control stack.
     :CAPTURE-ZONE — a capturing group whose capture F&O 3.1 §5.6.1.3
       leaves implementation-dependent (AST-CAPTURE-ZONE-P). The two
       engines agree there today, but the REC permits them not to, and
       :AUTO must never change an answer.
     :LINEAR-TIME — everything else goes to :thompson: grouped or not,
       anchored or not, multiline or not.

   CAPTURES NIL — the caller will read only whether and where the pattern
   matches, never what a group captured (fn:matches, fn:tokenize, an XSD
   pattern facet) — and :CAPTURE-ZONE does not apply: the zone is about
   capture VALUES, and a caller that reads none cannot see them. Added
   2026-10-01 because the fallback is a backtracker, exponential on nested
   nullable repetition: `matches(\"acadaad\",
   \"^((?:b?|(?:d{0,2}a*)*)+(?:(?:d*|c)*|a?)c*)+b*c\")' ran past 60 s on
   :native for a capture it never used, and answers at once on
   :thompson. :BACKREFERENCES still applies — a back-reference reads its
   capture whatever the caller does."
  ;; MULTILINE no longer decides anything: it sent a pattern to :pcre2.
  (declare (ignore multiline))
  (multiple-value-bind (ast group-count names lookaround)
      (parse-regex pattern
                   :case-insensitive case-insensitive
                   :single-line single-line
                   :extended extended
                   :quote quote
                   :comments comments)
    (declare (ignore names))
    (let ((fallback *auto-fallback-backend*))
      (cond
        ;; :LOOKAROUND — 4.0's assertions (F&O 4.0 §6.1.8.3 to 6) test a
        ;; pattern at a position without consuming it, which no state-set
        ;; simulation here expresses; :thompson refuses them, and only the
        ;; backtracker runs them, whatever the fallback is set to. Before
        ;; :BACKREFERENCES: a pattern with both is :native's on either count.
        ;; (the parser says whether there is one: no walk to find out)
        ;;
        ;; :TRAILING-LOOKAHEAD — but a positive lookahead that ENDS the
        ;; pattern needs no backtracker: :thompson compiles X(?=Y) as X(Y)
        ;; and reads the match's end off the hidden group
        ;; (%TRAILING-LOOKAHEAD-REWRITE, thompson-xpath.lisp). Not where a
        ;; group's capture is implementation-dependent and the caller reads
        ;; it (:CAPTURE-ZONE, below): :AUTO must never change an answer.
        ((and lookaround
              *trailing-lookahead-enabled*
              (not (ast-has-backrefs ast))
              (not (and captures (plusp group-count) (ast-capture-zone-p ast)))
              (%trailing-lookahead-rewrite ast group-count))
         (values :thompson :trailing-lookahead))
        (lookaround                        (values :native :lookaround))
        ((ast-has-backrefs ast)            (values fallback :backreferences))
        ((> (ast-nfa-size-estimate ast) +nfa-state-limit+)
         ;; the fallback, :native, COUNTS (COMPILE-COUNTED-LOOP); :ppcre was
         ;; preferred while it was the only engine that did, and recursed
         ;; per repetition on a group (plan-0233)
         (values fallback :expansion))
        ;; :native's capture values, promised: by :native itself, or — when
        ;; the fallback IS :native — by :thompson with exact captures, the
        ;; bounded backtracker giving :native's own first path in
        ;; polynomial time (bounded.lisp)
        ((and captures (plusp group-count) (ast-capture-zone-p ast))
         (values (if (and *bounded-capture-zones* (eq fallback :native)) :thompson fallback)
                 :capture-zone))
        (t (values :thompson :linear-time))))))

(defun compile-xpath-regex (pattern &key case-insensitive multiline single-line
                                         extended quote comments (captures t))
  "Compile — or recall — an XPath regex. See %COMPILE-XPATH-REGEX for
   what compilation means and why validation lives there.

   Only SUCCESSFUL compilations are cached. An invalid pattern must go
   on raising err:FORX0002 every time it is evaluated, not raise once
   and then be remembered.

   Under :AUTO the key carries *AUTO-FALLBACK-BACKEND* too: the fallback
   chooses the routing table (REGEX-ROUTING-INFO), so an object compiled
   under one table must not answer under the other — guard 18 received a
   :thompson object for `^(a+)$` under the :pcre2 table because the
   :native table had compiled it first (2026-09-15).

   CAPTURES NIL promises that the caller reads only whether and where a
   match falls — never a group's value — and lets :AUTO route a capture-
   zone pattern to :thompson (REGEX-ROUTING-INFO). It is part of the key:
   the object compiled for a promise is not the one handed to a caller
   that reads captures.

   Each flag is a generalized boolean, as Lisp keyword flags are: any
   non-NIL value is true. They are made T or NIL here, before the key, so
   `:multiline #\\m' and `:multiline t' are one entry, and no backend's
   BOOLEAN slot sees a character (a TYPE-ERROR until 2026-10-09)."
  (setf case-insensitive (and case-insensitive t)
        multiline (and multiline t)
        single-line (and single-line t)
        extended (and extended t)
        quote (and quote t)
        ;; with q the c flag "has no effect" (F&O 4.0 §6.1.1)
        comments (and comments (not quote) t)
        captures (and captures t))
  ;; The dialect is in the key: `a\b` is a pattern under 4.0 and an error
  ;; under 3.1, and an object compiled under one must not answer under the
  ;; other (nor an error be missed for it).
  (let ((key (list pattern *regex-backend*
                   (and (eq *regex-backend* :auto) *auto-fallback-backend*)
                   case-insensitive multiline single-line extended quote
                   (and (eq *regex-backend* :auto) (not captures))
                   comments *regex-dialect*)))
    (multiple-value-bind (hit presentp) (gethash key *regex-cache*)
      (if presentp
          hit
          (let ((compiled (%compile-xpath-regex
                            pattern
                            :case-insensitive case-insensitive
                            :multiline multiline
                            :single-line single-line
                            :extended extended
                            :quote quote
                            :comments comments
                            :captures captures)))
            (when (> (hash-table-count *regex-cache*) *regex-cache-limit*)
              (clrhash *regex-cache*))
            (setf (gethash key *regex-cache*) compiled))))))

(defun %compile-xpath-regex (pattern &key case-insensitive multiline single-line
                                          extended quote comments (captures t))
  "Compile an XPath regex pattern using the current *regex-backend*.
   Returns a backend-specific compiled object that the protocol generics dispatch on.

   VALIDATION HAPPENS HERE, for every backend. XPath's regex dialect is
   not PCRE's: `\\u0041`, `\\x41`, `\\077`, `\\A`, `\\Z`, `\\b`, `[]]`
   and `(?i:…)` are all things the host libraries accept happily and
   the spec says are err:FORX0002. A backend that delegates to a
   foreign matcher therefore CANNOT be the place validation lives —
   it would inherit that library's dialect instead of the spec's.

   So the native parser runs as the arbiter of what is a legal pattern,
   whichever engine ends up doing the matching. It is the one component
   that implements XSD Part 2 Appendix F as extended by F&O §5.6.1.
   190 of 206 failures in the regex/regex-syntax test sets were this
   gap: the engine matched correctly and never refused anything.

   FN:COMPILE-PATTERN turns the resulting plain error into FORX0002."
  ;; The c flag's comments go here, once, so that every backend's own parse
  ;; reads a pattern that has none (F&O 4.0 §6.1.1; with q the flag "has no
  ;; effect").
  (when (and comments (not quote))
    (setf pattern (strip-regex-comments pattern)))
  (let ((backend *regex-backend*) (reason nil))
    (if (eq backend :auto)
        ;; The routing parse IS the validation parse — same call, two
        ;; purposes, so :auto costs no more parsing than a named
        ;; backend does. An invalid pattern still raises from here and
        ;; still becomes err:FORX0002 upstream; routing never swallows
        ;; a parse error into a backend choice.
        (multiple-value-setq (backend reason)
          (regex-routing-info pattern
                              :case-insensitive case-insensitive
                              :multiline multiline
                              :single-line single-line
                              :extended extended
                              :quote quote
                              :captures captures))
        (unless (eq backend :native)   ; :native parses below anyway
          (parse-regex pattern
                       :case-insensitive case-insensitive
                       :single-line single-line
                       :extended extended
                       :quote quote)))
  ;; a capture zone routed to :thompson must give :native's captures
  (let ((*exact-captures* (and (eq backend :thompson) (eq reason :capture-zone))))
    (compile-xpath-regex-with-backend
      backend pattern
      :case-insensitive case-insensitive
      :multiline multiline
      :single-line single-line
      :extended extended
      :quote quote))))

(defgeneric compile-xpath-regex-with-backend
    (backend pattern &key case-insensitive multiline single-line extended quote)
  (:documentation
   "Backend-specific compilation. Each backend specializes on its keyword."))

(defmethod compile-xpath-regex-with-backend
    ((backend (eql :native)) pattern &key case-insensitive multiline single-line
                                          extended quote)
  (multiple-value-bind (ast group-count)
      (parse-regex pattern
                   :case-insensitive case-insensitive
                   :single-line single-line
                   :extended extended
                   :quote quote)
    (compile-nfa-regex-from-ast ast group-count pattern
                                :case-insensitive (and case-insensitive #'case-fold-char)
                                :multiline multiline
                                :single-line single-line)))

(defmethod xpath-regex-replace-all ((cr compiled-nfa-regex) input replacement)
  (let* ((parts (parse-replacement-parts replacement
                                         (compiled-nfa-regex-num-groups cr)))
         (matches (xpath-regex-scan-all cr input)))
    (if (null matches)
        input
        (%replace-matches (coerce input 'simple-string) matches parts))))

(defmethod xpath-regex-split ((cr compiled-nfa-regex) input)
  (if (string= input "")
      nil
      (progn
        (when (xpath-regex-match-p cr "")
          (error "XPath regex: pattern matches empty string in fn:tokenize"))
        (let ((matches (xpath-regex-scan-all cr input))
              (tokens nil) (pos 0))
          (dolist (m matches)
            (push (subseq input pos (match-result-start m)) tokens)
            (setf pos (match-result-end m)))
          (push (subseq input pos) tokens)
          (nreverse tokens)))))

;;; ===================================================================
;;; Helpers — backend-independent
;;; ===================================================================

(defun regex-group-parents (pattern &key extended quote comments)
  "For each capturing group of PATTERN, the number of the capturing group
   that syntactically encloses it, 0 for none — a fixnum vector indexed
   1..group-count, element 0 unused.

   Match extents cannot answer this: in `(a*)(b)` on \"b\" group 1 is
   (0 . 0) and group 2 is (0 . 1), so ordering by extent would nest one
   sibling inside the other. fn:analyze-string needs the pattern's own
   nesting to write fn:group elements (F&O 3.1 C.1). Only the x, q and c
   flags change which groups a pattern has, so only they are taken."
  (multiple-value-bind (ast group-count)
      (parse-regex pattern :extended extended :quote quote :comments comments)
    (let ((parents (make-array (1+ group-count) :element-type 'fixnum
                                                :initial-element 0)))
      (labels ((walk (node parent)
                 (typecase node
                   (rx-group
                    (setf (aref parents (rx-group-index node)) parent)
                    (walk (rx-group-body node) (rx-group-index node)))
                   (rx-sequence
                    (dolist (child (rx-sequence-children node)) (walk child parent)))
                   (rx-alternation
                    (dolist (branch (rx-alternation-branches node)) (walk branch parent)))
                   (rx-quantifier
                    (walk (rx-quantifier-body node) parent))
                   ;; a group in a lookahead is nested where the lookahead stands
                   (rx-lookaround
                    (walk (rx-lookaround-body node) parent)))))
        (walk ast 0))
      parents)))

(defun regex-group-names (pattern &key extended quote comments)
  "For each capturing group of PATTERN, its name, a string, or NIL for a
   group with none — a vector indexed 1..group-count, element 0 unused.

   F&O 4.0 keys a named group by its name beside its number
   (fn:matching-segments' records, `$<name>` in a replacement, the name
   attribute fn:analyze-string adds), and \"a named capturing group is … 
   numbered in the same way as any other capturing subexpression\" (§6.1.5),
   so a match's numbered groups and this vector are all a caller needs. A
   name is used for one group only, so the vector also answers which
   number a name has. As REGEX-GROUP-PARENTS, a question about the pattern,
   asked without compiling it; the x, q and c flags are the ones that
   change which groups it has."
  (multiple-value-bind (ast group-count names)
      (parse-regex pattern :extended extended :quote quote :comments comments)
    (declare (ignore ast))
    (let ((vector (make-array (1+ group-count) :initial-element nil)))
      (loop for (name . number) in names
            do (setf (svref vector number) name))
      vector)))

(defun regex-lookahead-groups (pattern &key extended quote comments)
  "For each capturing group of PATTERN, whether it lies inside a lookahead,
   positive or negative, at any depth — a vector indexed 1..group-count of
   T and NIL, element 0 unused (NIL).

   F&O 4.0 lets a group in a lookahead capture, and what it captures \"is
   not necessarily a segment of\" the match: fn:analyze-string writes such
   a group apart (fn:lookahead-group), so a caller must know which they
   are. A lookbehind holds no group. As REGEX-GROUP-NAMES and
   REGEX-GROUP-PARENTS, a question about the pattern as written, asked
   without compiling it: how a pattern is compiled (a lookahead that ends
   it becomes a hidden group for :thompson) changes none of the three."
  (multiple-value-bind (ast group-count)
      (parse-regex pattern :extended extended :quote quote :comments comments)
    (let ((inside (make-array (1+ group-count) :initial-element nil)))
      (labels ((walk (node in-lookahead)
                 (typecase node
                   (rx-group
                    (when in-lookahead (setf (svref inside (rx-group-index node)) t))
                    (walk (rx-group-body node) in-lookahead))
                   (rx-sequence
                    (dolist (child (rx-sequence-children node)) (walk child in-lookahead)))
                   (rx-alternation
                    (dolist (branch (rx-alternation-branches node)) (walk branch in-lookahead)))
                   (rx-quantifier
                    (walk (rx-quantifier-body node) in-lookahead))
                   (rx-lookaround
                    (walk (rx-lookaround-body node)
                          (or in-lookahead (not (rx-lookaround-behind-p node))))))))
        (walk ast nil))
      inside)))

;;; ===================================================================
;;; Replacement string parsing — backend-independent
;;; ===================================================================

(defun parse-replacement-parts (replacement num-groups)
  "Parse an XPath replacement string into parts.
   Each part is a string (literal) or integer (group index, 0 = whole match).
   Handles multi-digit backrefs by finding largest valid group."
  (let ((parts nil) (i 0) (len (length replacement))
        (buf (make-array 16 :element-type 'character
                            :fill-pointer 0 :adjustable t)))
    (flet ((flush-buf ()
             (when (plusp (length buf))
               (push (copy-seq (coerce buf 'simple-string)) parts)
               (setf (fill-pointer buf) 0))))
      (loop while (< i len)
            for ch = (char replacement i)
            do (cond
                 ((and (char= ch #\\) (< (1+ i) len) (char= (char replacement (1+ i)) #\$))
                  (vector-push-extend #\$ buf) (incf i 2))
                 ((and (char= ch #\\) (< (1+ i) len) (char= (char replacement (1+ i)) #\\))
                  (vector-push-extend #\\ buf) (incf i 2))
                 ((and (char= ch #\$) (< (1+ i) len) (char= (char replacement (1+ i)) #\0))
                  (flush-buf) (push 0 parts) (incf i 2))
                 ;; `$' and the digits 0 to 9 (ASCII-DIGIT-VALUE), never a
                 ;; digit of another script: `$٣' falls to the FORX0004
                 ;; branch below, and `$1٣' is group 1 then "٣" (plan-1052)
                 ((and (char= ch #\$) (< (1+ i) len) (ascii-digit-value (char replacement (1+ i))))
                  (incf i)
                  (let ((digits (make-array 4 :element-type 'character
                                              :fill-pointer 0 :adjustable t)))
                    (loop while (and (< i len) (ascii-digit-value (char replacement i)))
                          do (vector-push-extend (char replacement i) digits) (incf i))
                    (let* ((num-str (coerce digits 'simple-string))
                           (used 0))
                      (loop for end from (length num-str) downto 1
                            for n = (parse-integer num-str :end end)
                            when (<= n num-groups)
                            do (setf used end) (loop-finish))
                      (if (plusp used)
                          (progn
                            (flush-buf)
                            (push (parse-integer num-str :end used) parts)
                            (loop for j from used below (length num-str)
                                  do (vector-push-extend (char num-str j) buf)))
                          ;; No prefix names a real group. F&O §5.6.4 @no-prefix-names-a-group:
                          ;; such a reference is replaced by a
                          ;; ZERO-LENGTH STRING, not left standing as
                          ;; text. `#$5#` against a two-group pattern is
                          ;; `##`; emitting the literal `$5` is what
                          ;; regex-025 caught. One digit is consumed as
                          ;; the reference; any further digits are
                          ;; ordinary characters.
                          (loop for j from 1 below (length num-str)
                                do (vector-push-extend (char num-str j) buf))))))
                 ;; F&O §5.6.4 @replacement-is-checked makes the replacement string a checked
                 ;; input, not free text: `$` must be followed by a
                 ;; digit and `\` by `\` or `$`. Anything else is
                 ;; err:FORX0004 — the branch below used to accept it
                 ;; as a literal, which is the same answer-instead-of-
                 ;; refuse shape the pattern parser had.
                 ((char= ch #\$)
                  (error "err:FORX0004 — '$' must be followed by a digit in replacement ~s"
                         replacement))
                 ((char= ch #\\)
                  (error "err:FORX0004 — '\\' must be followed by '\\' or '$' in replacement ~s"
                         replacement))
                 (t (vector-push-extend ch buf) (incf i))))
      (flush-buf))
    (nreverse parts)))

(defun apply-replacement (parts input match-result)
  "Apply parsed replacement PARTS using MATCH-RESULT."
  (with-output-to-string (out)
    (dolist (part parts)
      (cond
        ((stringp part) (write-string part out))
        ((zerop part)
         (write-string input out
                       :start (match-result-start match-result)
                       :end (match-result-end match-result)))
        (t
         (let ((group (when (<= part (length (match-result-groups match-result)))
                        (aref (match-result-groups match-result) part))))
           (when (and group (car group) (cdr group))
             (write-string input out
                           :start (car group)
                           :end (cdr group)))))))))

(defun %replace-matches (input matches parts)
  "INPUT with each of MATCHES (in order, not overlapping) replaced by PARTS
   (PARSE-REPLACEMENT-PARTS), as one string built in place: its length
   summed first, then each gap and each replacement copied in. Through
   string streams, the whole and a fresh one per match for APPLY-REPLACEMENT,
   replacing \\d+ by # over 99 KB cost 123 us beyond the scan; this costs
   23, of which copying 99 KB of 4-byte characters is 16 (2026-10-10)."
  (declare (type simple-string input) (type list matches parts) (optimize speed))
  (flet ((group-span (part m)
           ;; group PART of M as (values start end), or NIL when it took no
           ;; part in the match; 0 is the whole match
           (declare (type fixnum part) (type match-result m))
           (if (zerop part)
               (values (match-result-start m) (match-result-end m))
               (let* ((groups (match-result-groups m))
                      (g (and (< part (length groups)) (svref groups part))))
                 (if (and g (car g) (cdr g))
                     (values (the fixnum (car g)) (the fixnum (cdr g)))
                     (values nil 0))))))
    (let ((len 0) (pos 0))
      (declare (type fixnum len pos))
      (dolist (m matches)
        (incf len (- (match-result-start m) pos))
        (dolist (part parts)
          (if (stringp part)
              (incf len (length (the simple-string part)))
              (multiple-value-bind (s e) (group-span part m)
                (when s (incf len (- (the fixnum e) (the fixnum s)))))))
        (setf pos (match-result-end m)))
      (incf len (- (length input) pos))
      (let ((out (make-string len)) (o 0))
        (declare (type fixnum o))
        (setf pos 0)
        ;; REPLACE open-codes to a block copy only with both strings' types
        ;; known: undeclared, each copy was a generic call
        (%string-cases (input)
          (flet ((copy (start end)
                   (declare (type fixnum start end))
                   ;; a piece under 16 characters, a character at a time:
                   ;; REPLACE's block copy costs about 4 ns a call before
                   ;; it moves anything, and a grouped match's pieces are a
                   ;; few characters each — R06's four took 22 ns a match,
                   ;; this 12 (2026-10-15). OUT was sized to them above.
                   (if (< (- end start) 16)
                       (locally (declare (optimize (safety 0)))
                         (loop for j of-type fixnum from start below end
                               do (setf (schar out o) (schar input j))
                                  (incf o)))
                       (progn
                         (replace out input :start1 o :start2 start :end2 end)
                         (incf o (- end start))))))
            (declare (inline copy))
            (dolist (m matches)
              (copy pos (match-result-start m))
              (dolist (part parts)
                (if (stringp part)
                    (loop for c across (the simple-string part)
                          do (setf (schar out o) c) (incf o))
                    (multiple-value-bind (s e) (group-span part m)
                      (when s (copy s e)))))
              (setf pos (match-result-end m)))
            (copy pos (length input))))
        out))))

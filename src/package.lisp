;;;; package.lisp — heddle: a regular-expression engine for Common Lisp.
;;;;
;;;; Engines: :native (a backtracker that hands the parts of a pattern
;;;; needing no backtracking to the linear engine), :thompson (state-set
;;;; simulation, lazy DFA, Pike-VM captures), and — in heddle/ppcre —
;;;; :ppcre (cl-ppcre). Front ends: the XPath / XSD dialect (heddle/xpath)
;;;; and cl-ppcre parse trees (the core). One package across the systems;
;;;; it names no library, so the core loads with none.
;;;; Backend selection at compile time via *regex-backend*.

(defpackage #:heddle
  (:use #:cl)
  ;; the host layer (src/host/, docs/host-layer.md): HOST:NAME wherever the
  ;; host's own is not standard Common Lisp
  (:local-nicknames (#:host #:heddle/host))
  (:export
   ;; Backend selection
   #:*regex-backend*
   #:*auto-fallback-backend*
   #:regex-routing-info
   #:*regex-dialect*
   ;; the i flag's fold table, from the caller (charset.lisp)
   #:*case-fold-provider*
   #:+regex-dialect-features+
   #:+regex-dialect-order+       ; the tiers, lowest first: which is below which

   ;; Compilation (dispatches to selected backend)
   #:compile-xpath-regex
   #:clear-regex-cache
   #:*regex-cache-limit*

   ;; Protocol generics — dispatch on compiled-regex type
   #:xpath-regex-match-p         ; unanchored search (fn:matches)
   #:xpath-regex-match-range-p   ; same, over UTF-8 octets — no string
   #:xpath-regex-reads-octets-p  ; does that entry read them, or decode first?
   #:xpath-regex-range-matcher   ; that entry as a function made once for a regex
   ;; incremental matching: feed units, ask what is still possible
   #:make-regex-stepper #:stepper-feed #:stepper-finish #:stepper-reset
   ;; tagged alternation — value-backed enums
   #:compile-tagged-alternation #:tagged-p
   #:match-tagged #:match-tagged-all #:stepper-live-tags
   #:*literal-trie-enabled* #:*literal-trie-min-nodes*
   #:*literal-prefilter-enabled* #:*onepass-enabled*
   #:*nest-counted-repeats* #:*search-dfa-enabled* #:*class-run-enabled* #:*reverse-inner-enabled* #:*literal-groups-enabled*
   #:*literal-set-enabled* #:*octet-match-enabled* #:*octet-skip-enabled* #:*string-skip-enabled* #:*tracked-enabled*
   #:*tracked-search-enabled* #:*reverse-class-enabled* #:*trailing-lookahead-enabled*
   #:*bounded-backtracker-enabled* #:*bounded-capture-zones*
   ;; the backtracker's step limit (executor.lisp)
   #:*backtrack-step-limit* #:regex-backtrack-limit-exceeded
   #:*alphabet-compression* #:*inner-literal-prefilter-enabled*
   ;; warm-up: the work a regex does before its DFAs are built (thompson.lisp)
   #:*dfa-warm-work* #:*dfa-warm-input*
   ;; cl-unicode's one-time initialisation (unicode.lisp)
   #:warm-unicode #:*warm-unicode-at-load*
   #:regex-backtrack-limit #:regex-backtrack-limit-pattern
   ;; the lexer door: longest prefix, then captures over the span (C3)
   #:lex-token #:lex-token-range
   ;; the s-expression front end: cl-ppcre parse trees, a mapped subset (C5)
   #:compile-sexp-regex #:parse-sexp-regex #:sexp-regex-refused
   #:sexp-regex-refused-form #:sexp-regex-refused-reason
   ;; binding captures by name, checked at expansion (C6)
   #:with-captures #:do-captures #:lex-case #:with-range-captures
   #:capture-binding-error #:capture-binding-error-name #:capture-binding-error-names
   #:ast-name-mandatory-p
   ;; lazy DFA — guard 14's contract (docs/lazy-dfa-scope.md)
   #:*dfa-enabled*
   ;; sub-expression delegation in :native (delegate.lisp)
   #:*delegate-subexpressions*
   #:xpath-regex-scan            ; find first match
   #:xpath-regex-scan-all        ; all non-overlapping matches
   #:xpath-regex-scan-range      ; the first match's span, over UTF-8 octets
   #:xpath-regex-map-range       ; every match's span over them, to a function
   #:xpath-regex-replace-all     ; fn:replace
   #:xpath-regex-split           ; fn:tokenize

   ;; Replacement string parsing (backend-independent)
   #:parse-replacement-parts
   #:apply-replacement

   ;; Match result (backend-independent)
   #:match-result
   #:match-result-start
   #:match-result-end
   #:match-result-groups
   #:regex-group-parents         ; syntactic nesting of capturing groups
   #:regex-group-names           ; each group's name, 4.0's (?<name>…)
   #:regex-lookahead-groups      ; which groups lie inside a lookahead
   #:match-capture               ; a capture by symbol name, through the capture table

   ;; Native backend type (for direct use / type checking)
   #:compiled-nfa-regex))

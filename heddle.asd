;;;; heddle.asd — a regular-expression engine for Common Lisp.
;;;;
;;;; Four systems, each claiming no more than it needs:
;;;;   heddle         the core — no dependencies at all
;;;;   heddle/xpath   the XPath / XSD regex dialect — cl-unicode
;;;;   heddle/ppcre   the :ppcre backend, the dialect translated for cl-ppcre
;;;;   heddle/tests   the test suite: (asdf:test-system "heddle")

(asdf:defsystem #:heddle
  :description "A regular-expression engine for Common Lisp with no
                dependencies: an AST and capture table, an NFA compiler, a
                backtracker (:native) that hands the runs of a pattern
                needing no backtracking to the linear engine, a state-set
                simulation with a lazy DFA and Pike-VM captures (:thompson),
                an incremental stepper and a lexer door, a front end for
                cl-ppcre parse trees, and captures bound by symbol name."
  :author "David Hart <david@afluentlife.com>"
  :license "MIT"
  :version "0.1.0"
  :serial t
  :depends-on ()
  :components ((:module "src"
                :serial t
                :components
                (;; the host layer: HEDDLE/HOST and this implementation's
                 ;; backend (docs/host-layer.md); before package.lisp, whose
                 ;; HEDDLE calls it by the local nickname HOST
                 (:module "host"
                  :serial t
                  :components ((:file "interface")
                               (:file "sbcl" :if-feature :sbcl)
                               (:file "ccl" :if-feature :ccl)))
                 (:file "package")
                 (:file "ast")
                 ;; character tests as code-point ranges, and a program's
                 ;; alphabet classes; before compiler.lisp, which records them
                 (:file "charset")
                 ;; how a NEON register is loaded: by an sb-simd internal,
                 ;; unchecked, and the guards that stand in for its check;
                 ;; before the three files whose loops load that way
                 (:file "simd-load")
                 ;; finding one character several at a time, with sb-simd on
                 ;; arm64 and x86-64; before prefilter.lisp, which scans with it
                 (:file "simd")
                 ;; the same for the first character of a class, on arm64;
                 ;; before thompson.lisp, whose class runs search with it
                 (:file "simd-class")
                 ;; and the first of a set of literals (Teddy), on arm64;
                 ;; before thompson.lisp, whose literal alternations use it
                 (:file "simd-literals")
                 ;; and the first octet outside a set, on arm64: the octets
                 ;; a search state loops on, passed without stepping; before
                 ;; search-dfa.lisp, whose octet search asks it
                 (:file "simd-skip")
                 ;; and the first character outside one, for a search over a
                 ;; string: the same set, sixteen characters narrowed to
                 ;; octets a step
                 (:file "simd-skip-chars")
                 ;; where a match can begin, from the AST: a literal prefix
                 ;; or first-character set an unanchored search skips to
                 (:file "prefilter")
                 (:file "compiler")
                 (:file "executor")
                 ;; the protocol generics and the :native engine from an AST
                 (:file "api-core")
                 ;; a tagged alternation's plain literals as a trie; before
                 ;; thompson.lisp, which reads *LITERAL-TRIE-ENABLED*
                 (:file "literal-trie")
                 ;; the state-set simulation over the same NFA the compiler
                 ;; builds; after executor.lisp for CHECK-ASSERT
                 (:file "thompson")
                 ;; captures for an anchored match with one live thread: a
                 ;; lazy one-pass DFA beside the Pike VM; after thompson.lisp,
                 ;; whose closure it reuses
                 (:file "onepass")
                 ;; and with several: the Pike VM's steps, each made once and
                 ;; kept, a state a thread list and a transition a map of
                 ;; row cells; after thompson.lisp, whose closure it reuses
                 (:file "tracked")
                 ;; an unanchored search on DFAs: forward for the end of the
                 ;; leftmost-first match, the reversed pattern for its start
                 (:file "search-dfa")
                 ;; backtracking with a visited bit per (state, K, position):
                 ;; captures in polynomial time, :native's own first path
                 (:file "bounded")
                 ;; sub-expression delegation: the backtracker hands the runs
                 ;; needing no backtracking to :thompson (fancy-regex's hybrid)
                 (:file "delegate")
                 ;; the s-expression front end (cl-ppcre parse trees, a subset)
                 (:file "sexp")
                 ;; with-captures / do-captures / lex-case — binding by name
                 (:file "bind")
                 ;; a compiled regex and its DFA graphs print briefly, as
                 ;; #<…>: their states form cycles a default print follows
                 (:file "print"))))
  :in-order-to ((test-op (test-op "heddle/tests"))))

(asdf:defsystem #:heddle/xpath
  :description "The XPath / XSD regular-expression dialect on heddle: its
                parser (with XPath's refusals), the Unicode classes and
                blocks, routing between the engines, the compile cache,
                fn:replace's replacement syntax and fn:tokenize's rule."
  :author "David Hart <david@afluentlife.com>"
  :license "MIT"
  :version "0.1.0"
  :serial t
  :depends-on (#:cl-unicode #:heddle)
  :components ((:module "src"
                :serial t
                :components
                ((:file "unicode")
                 (:file "parser")
                 (:file "api")
                 (:file "thompson-xpath")))))

(asdf:defsystem #:heddle/ppcre
  :description "The :ppcre backend: the XPath dialect translated for cl-ppcre."
  :author "David Hart <david@afluentlife.com>"
  :license "MIT"
  :version "0.1.0"
  :depends-on (#:cl-ppcre #:cl-ppcre-unicode #:heddle/xpath)
  :components ((:module "src" :components ((:file "ppcre-backend")))))

(asdf:defsystem #:heddle/tests
  :description "heddle's test suite."
  :author "David Hart <david@afluentlife.com>"
  :license "MIT"
  :depends-on (#:heddle/xpath)
  :components ((:module "tests" :components ((:file "heddle-tests"))))
  :perform (test-op (o c)
             (unless (uiop:symbol-call '#:heddle-tests '#:run)
               (error "heddle's tests failed"))))

(asdf:defsystem #:heddle/fuzz
  :description "heddle's engines against each other and against cl-ppcre, on
                random patterns and inputs, with failures shrunk."
  :author "David Hart <david@afluentlife.com>"
  :license "MIT"
  :depends-on (#:heddle/ppcre)
  :components ((:module "tests" :components ((:file "fuzz")))))

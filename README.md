# heddle

A regular-expression engine for Common Lisp with no dependencies, and the XPath and XSD dialect on it

A *heddle* is the part of a loom that lifts and orders the warp threads;
heddle is the regular-expression engine of **cl-xml-vocabularies**, the XML
processing stack for SBCL (XPath, XSLT, XQuery and the rest) it was built
for and is tested with: that project is its home, published beside this
repository under the same home, and its gate runs W3C's regular-expression
test sets through heddle. MIT licence ([`LICENSE`](LICENSE)).

- **A core with no dependencies** (`heddle`):
  - an AST and capture table;
  - an NFA compiler;
  - two engines:
    - `:native`, a backtracker;
    - `:thompson`, a state-set simulation with a lazy DFA and Pike-VM captures;
  - an incremental stepper;
  - a lexer entry point (`lex-token`, longest prefix with the first-declared pattern winning ties);
  - tagged alternations (`compile-tagged-alternation`, `match-tagged`) — value-backed enums; one with many plain literals answers them from a trie built at compile time, the rest from a residual machine;
  - a front end for cl-ppcre parse trees;
  - captures bound **by symbol name** (`with-captures`, `do-captures`, `lex-case`), checked at macro expansion.
- **The XPath / XSD dialect** (`heddle/xpath`, needs cl-unicode):
  - XPath 3.1's regular expressions, with their refusals of syntax XPath lacks;
  - XPath 4.0's additions to them ([docs/xpath-dialect.md](docs/xpath-dialect.md)), each refused when the dialect is set to 3.x;
  - the Unicode classes and XSD's block escapes;
  - `\i`/`\c`, character-class subtraction, and the `s m i x q` flags;
  - fn:replace's replacement syntax and fn:tokenize's rule;
  - routing between the engines.
- **A cl-ppcre backend** (`heddle/ppcre`), by name. A counted repetition too large for `:thompson` to unroll goes to `:native`, which counts it: the body is built once between two counter states, and the backtracker keeps its choices on a heap stack, so neither the compile nor the match grows with the bound.


`:auto` routes each pattern to `:thompson` (linear time) whenever it can
express it, and to `:native` otherwise (a back-reference, a look-around, a
capture F&O 3.1 leaves implementation-dependent); `regex-routing-info` says
which and why. How the engines decide, and what each search costs, measured:
[docs/engines.md](docs/engines.md).

## Install

Not in Quicklisp. Clone it into `~/quicklisp/local-projects/`, putting the
address this repository is published under for `REPOSITORY-URL`:

```bash
cd ~/quicklisp/local-projects
git clone REPOSITORY-URL heddle
```

The core needs nothing else; `heddle/xpath` needs Quicklisp's cl-unicode,
`heddle/ppcre` cl-ppcre (cl-xml-vocabularies' README pins the dist). Tested
on SBCL 2.6.9, arm64 and x86-64, using `sb-simd` where it loads.

## Usage

```lisp
(ql:quickload "heddle/xpath")

(heddle:xpath-regex-match-p (heddle:compile-xpath-regex "^\\p{Lu}\\w*$") "Heddle")
;; => T
(heddle:xpath-regex-replace-all (heddle:compile-xpath-regex "(a)(b)") "xaby" "$2$1")
;; => "xbay"

;; the core alone, with names:
(ql:quickload "heddle")
(heddle:with-captures (y m)
    ('(:sequence (:named-register y (:greedy-repetition 4 4 :digit-class)) "-"
                 (:named-register m (:greedy-repetition 2 2 :digit-class)))
     "on 2026-09")
  (list y m))
;; => ("2026" "09")
```

What heddle answers and what a caller of fn:matches, fn:replace,
fn:tokenize and fn:analyze-string adds, XPath 4.0's additions, matching
over octets, and the Unicode version (UCD 13.0.0, cl-unicode's tables):
[docs/xpath-dialect.md](docs/xpath-dialect.md).

## Tests

```lisp
(ql:quickload "heddle/tests")
(asdf:test-system "heddle")
```

On SBCL 2.6.9 (x86-64 Linux, 2026-12-02) it reports `heddle: 801 passed,
0 failed`.

The fuzzer and the checked-loads build: [docs/testing.md](docs/testing.md).
W3C's conformance tests (QT3; XSLT 3.0's `regex`, `regex-syntax` and
`regex-classes` sets) run through cl-xml-vocabularies.

## Contributing

Issues are welcome: a bug report is most useful with a minimal failing
case (what you ran, the input, the expected and the actual output, your SBCL
version and platform). Pull requests are not accepted for now; the reason is
in cl-xml-vocabularies' CONTRIBUTING.md, as is how security problems are
reported (its SECURITY.md).

## License

MIT © 2026 David Hart — see [`LICENSE`](LICENSE).

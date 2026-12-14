# heddle's host layer

heddle is written on SBCL. Its SBCL-specific names — threads, atomics, a
memory barrier, synchronized hash tables, octet decoding, three MOP readers,
an optimisation declaration, and (optional) sb-simd — are reached through ONE
package of heddle's own, `HEDDLE/HOST` (local nickname `host` in `HEDDLE`),
with a backend per implementation chosen by ASDF `:if-feature`:

    src/host/interface.lisp   the package: every name heddle may call, and UNSUPPORTED
    src/host/sbcl.lisp        SBCL (:if-feature :sbcl) — SBCL's own names, unchanged
    src/host/ccl.lisp         Clozure CL (:if-feature :ccl)

heddle depends on no other library for this (decision 2368): the shape follows
cl-xml-vocabularies' plan-1004 layer, nothing of it is used.

Every CCL definition is one of three KINDS, said first in its docstring:

- **EQUAL** — CCL's own name, kept to the contract the SBCL backend gives.
- **PORTABLE** — a portable form; its cost or loss named.
- **REFUSAL** — a call signals `HEDDLE/HOST:UNSUPPORTED`, naming the name.

## Supported

heddle supports **SBCL** (2.5.11 through 2.6.11 measured; developed on
2.6.9) and **Clozure CL 1.14** on arm64 macOS, x86-64 macOS and x86-64 Linux
(decisions 2373, 2379). On each, `heddle`, `heddle/xpath` and
`heddle/tests` load cold with no COMPILE-FAILED-WARNING and the suite passes,
0 failed. To check, from the checkout (`scripts/run-tests.lisp` loads heddle
from the tree it is in, and exits 0 only when every check passed):

    sbcl --noinform --no-userinit --non-interactive --load scripts/run-tests.lisp
    ~/ccl/darm64cl -n -b -l scripts/run-tests.lisp     # arm64 macOS
    ~/ccl/dx86cl64 -n -b -l scripts/run-tests.lisp     # x86-64 macOS
    ~/ccl/lx86cl64 -n -b -l scripts/run-tests.lisp     # x86-64 Linux

Measured at 45c3757 on 2026-12-10, every one 0 failed: CCL 1.14 darwinarm64
851 passed (189 s), darwinx8664 851 (421 s), linuxx8664 851 (204 s); SBCL
2.6.6 and 2.6.11 on arm64 macOS 851 and 868, 2.6.10 on x86-64 macOS 851,
2.5.11, 2.6.9 and 2.6.11 on x86-64 Linux 856 each. The counts differ only
by the SIMD checks, which run where `sb-simd` loads.

The host layer is for what the standard does not name (SIMD, word
operations, threads, an implementation's extensions). Where heddle relied on
SBCL going BEYOND the standard — a type declaration checked as an
assertion; `code-char` answering a character for every code — the fix is
portable code in heddle itself, not a layer entry ("Behaviours, not names",
below).

Other implementations load neither backend, and no promise is made for
them.

## Census

Every SBCL-specific name heddle's sources use (heddle at 7b79707), by concern.
"CCL 1.14" names were each looked up and exercised in a running Clozure CL
1.14 (darwinarm64, `darm64cl -n -b`), 2026-12-09 — never from memory.

### Concurrency and atomics (src/)

| SBCL name | uses (files) | interface name | CCL 1.14 | kind |
|---|---|---|---|---|
| `sb-ext:compare-and-swap` | 13 (bounded, charset, onepass, search-dfa, thompson, tracked) | `host:compare-and-swap` | `ccl::conditional-store` — answers T/NIL, not the old value; verified on a DEFSTRUCT accessor and on SVREF (expands to `ccl::store-gvector-conditional`). The CCL macro loops: read the place, answer it if it is not OLD, else store conditionally and answer OLD — SBCL's contract (the value seen). PLACE's subforms are evaluated more than once. | EQUAL (converted) |
| `sb-thread:barrier (:write)` | 8 (charset, simd-literals, thompson, unicode) | `host:barrier` | `ccl::%store-store-barrier` — disassembled: `dmb ishst`, the store-store barrier SBCL emits for `(:write)` on arm64 | EQUAL |
| `sb-thread:make-mutex` | 3 (charset, unicode) | `host:make-mutex` | `ccl:make-lock` (a RECURSIVE-LOCK) | EQUAL |
| `sb-thread:with-mutex` | 3 (charset, unicode) | `host:with-mutex` | `ccl:with-lock-grabbed` (re-entry verified) | EQUAL |
| `sb-thread:*current-thread*` | 3 (thompson: the stepper's owner) | `host:*current-thread*` (symbol macro) | `ccl:*current-process*` | EQUAL |
| `sb-ext:with-locked-hash-table` | 1 (tracked) | `host:with-locked-hash-table` | none exported: its table locks are internal (`ccl::write-lock-hash-table`, `ccl::unlock-hash-table`) | PORTABLE — one heddle lock (recursive) for every table; contention across tables |
| `make-hash-table :synchronized t` | 6 (api, charset, search-dfa, thompson, tracked, unicode) | `host:make-hash-table*` | `:synchronized` is refused ("Incorrect keyword arguments"); `:shared t` is CCL's | EQUAL (keyword translated) |
| `make-hash-table :weakness :key` | 1 (charset) | `host:make-hash-table*` | `:weakness` is refused; `:weak :key` verified (`hash-table-weak-p` → `:KEY`). Making one turns CCL's ephemeral collector off (`ccl:egc nil`), unless the running kernel carries CCL master's fix (9c461d88), read from `kernel_vc_revision`; `$CCL_KERNEL_WEAK_FIX`=1 or 0 overrides. Such a table such a table races ("A key-weak table and CCL's ephemeral collector", below) | EQUAL (keyword translated); PORTABLE for the collector: every collection is a full one |

### A key-weak table and CCL's ephemeral collector (decision 2476)

On CCL 1.14 x86-64 (dx86cl64), a key-weak EQ table written by one thread
while other threads allocate is corrupted: `Duplicate key' from
`CCL::%LOCK-FREE-REHASH-IN-PLACE`, then memory faults in later lookups.
With CCL's ephemeral collector off, the same program is right.
cl-xml-vocabularies found and measured this (plan-1074, its host-differences
row `ccl-weak-key-table-gc-race`), and its host layer has the same rule.

So on CCL, `host:make-hash-table*` turns the ephemeral collector off
(`%ephemeral-gc-off`: `ccl:egc nil` when `ccl:egc-enabled-p`) before it
makes a key-weak table, unless the running kernel carries CCL master's fix
(9c461d88, issue #708; no release has it yet). The kernel is asked, not the
image: its revision string, the C global `kernel_vc_revision`, is read
(`%kernel-weak-fix-p`), and a revision in `*kernel-weak-fix-revisions*`
(master a150bf4b) or a clean release tag after v1.14 counts as fixed.
`$CCL_KERNEL_WEAK_FIX`=1 or 0 overrides (`*kernel-weak-fix*`). heddle makes
one, `*provided-fold-tables*`, when it loads, so on a CCL without the fix the
collector is off once heddle is loaded. The table stays
key-weak. The cost is that every collection is a full one. SBCL is
unchanged: its `make-hash-table*` is MAKE-HASH-TABLE as written.

On arm64 CCL (master, darm64cl), the repro (one thread writing 2,000,000
fresh conses into such a table beside two threads that only allocate)
answered OK 3 of 3 with the collector on, and so did 6 and 8 allocating
threads with 6,000,000 keys; the race is in the C kernel's ephemeral GC,
and arm64 1.14 races too, so the rule goes by the kernel, not the architecture.

TEST-WEAK-KEY-TABLE-COLLECTOR: on CCL, the collector is off once heddle has
loaded unless the kernel has the fix; turned on again, a strong and a
value-weak table leave it on, and a key-weak table turns it off unless the
kernel has the fix; with `*kernel-weak-fix*` bound to NIL a key-weak table
turns it off, bound to T it leaves it on. On SBCL the expansion is MAKE-HASH-TABLE as
written.

### Strings and octets (src/, tests)

| SBCL name | uses | interface name | CCL 1.14 | kind |
|---|---|---|---|---|
| `sb-ext:octets-to-string` | 0 in src since plan-1011 (heddle decodes UTF-8 itself: "UTF-8" below) | `host:octets-to-string` | `ccl:decode-string-from-octets` (vector &key start end external-format) — answers a second value, dropped | EQUAL for well-formed octets; the hosts differ on ill-formed ones, which heddle no longer asks them |
| `sb-ext:string-to-octets` | 4 src (search-dfa, simd-literals: a pattern's literals, well-formed strings), 5 tests | `host:string-to-octets` | `ccl:encode-string-to-octets` (string &key start end external-format) — answers a second value, dropped | EQUAL |

### UTF-8: one decoder, heddle's own (plan-1011, decisions 2375 and 2377)

Every place heddle reads UTF-8 octets as characters, or steps over a
character's octets, asks one decoder (`%utf8-decode`, src/charset.lisp), on
every implementation and for every backend. It is strict: an ill-formed
sequence is never read as a character. Instead it reads as **one U+FFFD
for each maximal subpart**: the longest run that begins a well-formed
sequence (the Unicode Standard's table 3-7) and cannot be completed, or
else one octet. That is the Unicode Standard's recommended practice ("U+FFFD
Substitution of Maximal Subparts", chapter 3), and the WHATWG Encoding
Standard's UTF-8 decoder requires it. So:

| octets (between `a` and `b`) | read as |
|---|---|
| ED A0 80 (an encoded surrogate) | U+FFFD U+FFFD U+FFFD |
| C0 80, E0 80 80 (overlong) | two, three U+FFFD |
| F4 90 80 80 (past U+10FFFF) | four U+FFFD |
| E2 82, then `A` (truncated) | U+FFFD, then `A` |
| E4 B8 cut off by the range's END | one U+FFFD |
| 80 (a lone continuation), F8 to FF | one U+FFFD each |

It never signals and never reads at or past the range's end. The host's
decoder is not asked: SBCL's signals on ill-formed UTF-8, and CCL's
substitutes U+FFFD by another rule. The callers are:
- the decoders: `%decode-utf8-into`, `%decode-utf8-octets`, `%utf8-char-at`,
  `%utf8-string` (the default range entry, the default
  `xpath-regex-scan-range`);
- places mapped between octets and characters: `%utf8-char-count`,
  `%utf8-octet-after` (the default scan, `%scan-range-decoded`,
  `%char-offset->byte`);
- every octet walk, which steps by the decoder's width, not the lead
  octet's: the forward and anchored DFA walks, the class run, the class
  finder, `%after-empty-match` and the reverse readings' restarts.
  `%utf8-char-before` reads backwards only a well-formed sequence, and
  hands anything else to the forward reading.

The octet searches for a literal need no decoder. A well-formed sequence's
first octet is no continuation octet, so it is never part of an ill-formed
sequence's subpart. A literal's octets are therefore found exactly where the
decoder reads the literal. The one exception is a literal holding U+FFFD,
which ill-formed octets also read as; that literal is not searched as octets
(`%octet-safe-literal-p`). The octet skips pass octets past ASCII only when
every class past ASCII, U+FFFD's included, keeps the state.

TEST-ILL-FORMED-UTF8 asks this of 22 sequences (plan-1010's nine probes,
the maximal-subpart cases, and well-formed edges), each between `a` and
`b` and again cut off by END. It checks `:thompson`, `:native`, `:auto`
and, where loaded, `:ppcre`, with the octet path on and off, cold and
warm, through the range entry, the scan, the map and the range matcher.
One expected answer serves every implementation. **There is no
difference between implementations or between backends.**

### CLOS (src/bind.lisp, at macro-expansion time)

| SBCL name | interface name | CCL 1.14 | kind |
|---|---|---|---|
| `sb-mop:class-finalized-p` | `host:class-finalized-p` | `ccl:class-finalized-p` | EQUAL |
| `sb-mop:finalize-inheritance` | `host:finalize-inheritance` | `ccl:finalize-inheritance` | EQUAL |
| `sb-mop:class-slots` | `host:class-slots` | `ccl:class-slots` | EQUAL |
| `sb-mop:slot-definition-name` | `host:slot-definition-name` | `ccl:slot-definition-name` | EQUAL |

`:slots-of` finalizes a class only when `host:class-finalized-p` says it is
not yet. A structure class is finalized from its definition on both
implementations, and CCL 1.14 has no `finalize-inheritance` method for one
(NO-APPLICABLE-METHOD; SBCL's does nothing), so a structure is never handed
to it. TEST-SLOTS-OF names a structure with an `:include`, a standard class
with no instance, and one of each whose slots are not the pattern's names.

### The compiler (src/thompson.lisp, src/simd-load.lisp)

| SBCL name | interface name | CCL 1.14 | kind |
|---|---|---|---|
| `(declaim (sb-ext:maybe-inline f))` | `host:declaim-maybe-inline` | no such declaration | PORTABLE — nothing declared: CCL calls the function |
| `sb-int:style-warn` | `host:style-warn` | none exported | PORTABLE — WARN of a STYLE-WARNING of heddle's own |
| `sb-int:info :function :info` | `host:compiler-knows-function-p` | none | REFUSAL — asked only when an sb-simd load is expanded, which CCL never does |
| `sb-ext:truly-the` | `host:truly-the` | `the` | PORTABLE — a checked THE where CCL checks |
| `sb-int:index` | `host:index` | `(mod array-dimension-limit)` | EQUAL |
| `sb-kernel:check-bound`, `%data-vector-and-index` | — | — | named in simd-load.lisp's comments only |

### SIMD (sb-simd: src/simd*.lisp)

`sb-simd`, `sb-simd-neon:*` (u8.16 / u16.8 / u32.4 vectors: `-aref`, `-and`,
`-or`, `-shuffle`, `-shiftr`, `=`, `<=`, `-horizontal-max`, the saturating
narrows, `-values`, `-string-ref`), `sb-simd-sse2:*`, `sb-simd-avx:*`,
`sb-simd-avx2:*`, `sb-simd:instruction-set-case`, and the internals
`sb-simd-neon::%u8.16-load`, `%u32.4-load-from-string` (and x86-64's) — about
260 uses. Every form naming them is read only under `#+heddle-simd`, which
simd.lisp pushes only when `(require :sb-simd)` succeeds. No interface name:
the vector operations are sb-simd's own API, an optional contrib, not a host
service. **CCL 1.14**: `(require :sb-simd)` signals (verified), so
`:heddle-simd` is absent and every search takes heddle's scalar path — the
same path an SBCL without sb-simd takes. Kind: REFUSAL by feature (no
call is ever made).

### The tests (tests/heddle-tests.lisp)

| SBCL name | uses | interface name | CCL 1.14 | kind |
|---|---|---|---|---|
| `sb-ext:seed-random-state` | 45 | `host:seed-random-state` | `ccl::initialize-mrg31k3p-state` (six seeds) from the integer | PORTABLE — a different generator: CCL's random inputs are not SBCL's |
| `sb-ext:with-timeout`, `sb-ext:timeout` | 4 + 4 | `host:with-timeout`, `host:timeout` | none; `ccl:process-run-function` + `ccl:process-interrupt` verified present | PORTABLE — a watcher thread interrupts the body |
| `sb-ext:get-bytes-consed` | 6 | `host:get-bytes-consed` | `ccl::total-bytes-allocated` | EQUAL |
| `sb-int:encapsulate`, `sb-int:unencapsulate` | 21 + 21 | `host:encapsulate`, `host:unencapsulate` | `ccl::encapsulate` is internal (another contract); `ccl:advise :around` and `(setf fdefinition)` both verified to reach a caller | PORTABLE — the definition replaced and restored |
| `sb-ext:string-to-octets` | 5 | `host:string-to-octets` | as above | EQUAL |
| sb-simd names | ~15 | — | under `#+heddle-simd` | REFUSAL by feature |

The tests call these by their interface names, `host:seed-random-state` and
the rest (`HEDDLE-TESTS` has `host` as its local nickname for `heddle/host`,
on every implementation; plan-1009). On SBCL each expands to, or calls, the
SBCL name the tests called before.

### Behaviours, not names

| behaviour | SBCL 2.6.9 | CCL 1.14 (verified) | heddle |
|---|---|---|---|
| `(code-char #xD800)` … `#xDFFF` (surrogates) | a character | **NIL** (`#xE000` is a character; `char-code-limit` #x110000 on both) | the four scans of the whole code space ask by code point (cl-unicode's GENERAL-CATEGORY takes one: the same object for all 1,114,112 code points on SBCL, checked) or skip a code point with no character (`charset-by-scan`: in no set; `%fold-table`: folds to itself). On SBCL nothing is skipped. Every other CODE-CHAR site answers a code with no character in standard code (plan-1009, census below): no `host:` name was needed |
| two DEFSTRUCTs with `:conc-name os-` (simd-literals' OCTET-SET, simd-skip's OCTET-SKIP) both define `os-lo`, `os-hi` | a load-time "redefining" WARNING; simd-literals' calls were compiled with its own accessor | a compile-time "Duplicate definitions" WARNING: ASDF's COMPILE-FAILED-WARNING (CCL's failure behaviour is to warn: the load goes on) | fixed in heddle, not the host (plan-1009): OCTET-SKIP's accessors are `osk-`, so each struct owns its own; neither implementation warns |
| a type declaration (`(declare (type fixnum start))`) | checked: a TYPE-ERROR at the call | trusted: not checked, the value used as it is | where heddle's contract is a TYPE-ERROR, it is signalled by standard code: the range entry (`xpath-regex-match-range-p`) asks `%check-range` — a vector, fixnum bounds within it — before it reads (plan-1009) |

### CODE-CHAR in src/ (plan-1009 census)

The standard lets `code-char` answer NIL below `char-code-limit`; CCL 1.14
does for U+D800–U+DFFF. Each site, and why it answers on both:

| site | the code | answer |
|---|---|---|
| charset `charset-by-scan`, `%fold-table` | every code point | a code with no character is in no set / folds to itself (plan-1007) |
| charset `%fold-range-variants` | a fold table's key | the code of a character a fold answered: never a surrogate |
| charset `%decoded-char`, `%first-char-from` | — | the two helpers below |
| charset `%utf8-decode` (every UTF-8 decode, "UTF-8" above) | decoded from 3 or 4 octets that are well-formed | `%decoded-char`. The decoder makes no code that is not a scalar value: an encoded surrogate (ED A0 80) and a code past U+10FFFF (F4 90 80 80) are ill-formed and read as U+FFFD per maximal subpart (plan-1011), so `\p{Cs}` never matches decoded text on either implementation. 1- and 2-octet sequences are below U+0800 |
| search-dfa `%sd-key` | an NFA id | ids from #xD800 are moved up #x800, past the surrogates: one-to-one, a character on both |
| search-dfa `%non-ascii-stays-p` | an alphabet interval's start: U+D800 is one when a class is `\p{Cs}` or ends at U+D7FF | `%first-char-from`: the next character there is (another interval's: asked twice, which changes nothing; text never holds the surrogates' own) |
| search-dfa `%skip-chars-past-page` | a 128-code page about a character of the text | the surrogates are whole pages (#xD800 and #xE000 are multiples of 128), and the page holds a character the text did: never a surrogate page |
| prefilter `%class-first-chars` | a class range of at most 16 codes | a code with no character is not pushed (unreachable on CCL: its ends are characters, the surrogates 2048 wide) |
| unicode `case-fold-char` | a fold provider's answer | a fold to a code with no character leaves the character |
| search-dfa `%sd-key`'s flags, `%octet-skip-for`, `%sd-skip-table`, `%ro-class` rarity, the octet loops' `(code-char b)`; onepass `%context-kinds-ascii`; thompson's literal-set codes; unicode's U+1F600 | below 128, or a character's own code, or a constant | a character on both |

The tests walk the code space three times (TEST-CLASS-TESTS,
NODE-CHARSET-MISMATCHES, TEST-CLASS-TABLE): each skips a code point with no
character. TEST-SURROGATES asks each reachable site above on both, and
expects the same answer from each implementation.

## Measured (plan-1007, 2026-12-09, the Apple M5 Max machine, arm64 macOS)

- **SBCL 2.6.9**: heddle/tests 813 passed, 0 failed at 7b79707 and after
  every step. The layer's macros expand to the forms heddle wrote before;
  a benchmark-sized run (ten patterns × three backends: match, scan-all
  and the octet range over 2.4 MB; median of seven, three cold images)
  879.4 / 873.0 / 866.8 ms before, 862.2 / 863.9 / 855.7 ms after the layer.
- **CCL 1.14** (darm64cl, cold FASL cache): `heddle` loads in 6.8 s,
  `heddle/xpath` in 6.7 s (with cl-unicode). heddle/tests, the 70 test
  functions RUN calls taken one at a time so an error ends only its own:
  762 passed, 1 failed, 3 ended by an error, 1131 s (TEST-COUNTED-REPEATS
  alone 722 s). The three errors (TEST-CLASS-TESTS, TEST-ALPHABET,
  TEST-CLASS-TABLE) are the tests' own walks of every code point through
  CODE-CHAR, NIL at a surrogate on CCL. The failure is TEST-RANGE-MATCHER's
  "bounds outside the buffer, or not fixnums, are the range entry's type
  errors": CCL answers `(:error :error T NIL NIL NIL NIL)` for SBCL's six
  TYPE-ERRORs — a float bound is not refused, an index past the end is
  another error class.

## Measured (plan-1009, 2026-12-10, the Apple M5 Max machine, arm64 macOS)

`scripts/run-tests.lisp`, cold FASL cache, one image each:

- **SBCL 2.6.9**: heddle: 818 passed, 0 failed, 38.6 s (813 before
  plan-1009, and TEST-SURROGATES' 5).
- **CCL 1.14** (darm64cl): heddle: 801 passed, 0 failed, 527.3 s; exit 0.
  The 17 fewer are TEST-NEON-LOAD's, read only under `#+heddle-simd` (no
  sb-simd on CCL). Loading `heddle`, `heddle/xpath` and `heddle/tests`:
  STYLE-WARNINGs only, no COMPILE-FAILED-WARNING.

Most of CCL's time is TEST-COUNTED-REPEATS: the `:thompson` DFA interns its
states in an EQUAL hash table keyed by a bit-vector of NFA ids
(`%dfa-state-key`), and CCL 1.14's SXHASH of a bit-vector reads only its
first bits — 7,600 vectors of 7,600 bits, one bit set each, hash to 9
values on CCL and 1,023 on SBCL; 4,000 inserts take 7.7 s against 0.003.
A pattern unrolled to thousands of states (`^a{3796}$`) so interns in time
quadratic in its states: 4.8 s a match on CCL, 3 ms on SBCL. Answers are
the same; only the time differs. plan-1010 keys the table by a string of
the ids instead, which EQUAL hashes in full on both (below).

## Measured (plan-1010, 2026-12-10, the Apple M5 Max machine, arm64 macOS)

- **The DFA intern key** (decision 2374) is a string of the state's NFA ids
  ascending (`%dfa-state-key`, sharing `%id-char` with `%sd-key`). Chosen
  against a bit-vector with heddle's own hash in a cons: `^a{1500}$`
  compiled and matched afresh, median of seven, CCL 2154 ms (bit-vector) /
  47.9 (cons) / 7.9 (string); SBCL 2.7 / 2.1 / 1.7. TEST-COUNTED-REPEATS on
  CCL: 406.4 s before, 1.7 s after. SBCL's benchmark-sized run (as above):
  844.9 / 855.0 / 855.1 ms before, 847.4 / 852.0 / 851.5 after.
- **An encoded surrogate** (decision 2375) reads as U+FFFD on every
  implementation (census above).
- `scripts/run-tests.lisp`, cold FASL cache: **SBCL 2.6.9** heddle: 824
  passed, 0 failed, 41.4 s (818, TEST-DFA-STATE-KEY's 3 and TEST-SURROGATES'
  3 more); **CCL 1.14** heddle: 807 passed, 0 failed, 145.1 s (527.3 s before
  the key). The 17 fewer on CCL are TEST-NEON-LOAD's.

### SBCL and CCL: what still differs

Every CHECK's actual value was written on both and compared (807 checks run
on both). No answer differs. What does:

- *Inputs, not answers*: the differential tests draw random inputs from
  `host:seed-random-state`, another generator on CCL, so their counts
  ("over 3312 comparisons" against 3354, and ten more such) differ.
- *Allocation*: TEST-ALLOCATION-GUARDS' byte counts (SBCL 127.8 against a
  baseline of 128.4 B; CCL 112 against 512). The check is a bound and passes
  on both.
- *Load*: TEST-NEON-LOAD's 17 checks are read only under `#+heddle-simd`; and
  the checks that report which path ran (TEST-FIND-CHAR, TEST-CLASS-RANGES,
  TEST-LITERAL-SET, TEST-OCTET-SET, TEST-PREFILTER-SCAN, TEST-SKIP-PAGE) report
  the NEON path on SBCL and the scalar one on CCL. The answers they compare
  are the same.

The two questions this section left open, both about ill-formed UTF-8,
are answered by plan-1011:
- The default range entry and `xpath-regex-scan-range` decoded with the
  host's `octets-to-string`. SBCL signalled; CCL read U+FFFD by its own rule.
- heddle's own decoder read past the buffer on F8–FF, with a different
  error on each implementation.
Both now use heddle's one decoder ("UTF-8" above), and every implementation
and backend gives the same answer.

## Measured (plan-1011, 2026-12-10, the Apple M5 Max machine, arm64 macOS)

- `scripts/run-tests.lisp`, cold FASL cache: **SBCL 2.6.9** 868 passed, 0
  failed; **CCL 1.14** 851 passed, 0 failed. Each is 44 more than before:
  TEST-ILL-FORMED-UTF8.
- With heddle/ppcre loaded too, TEST-ILL-FORMED-UTF8 and TEST-SURROGATES
  pass 52 of 52 on both. The decoder's reading of every sequence, and
  `^a.b$` / `^a...b$` over ED A0 80 on each backend, are byte-identical
  on SBCL and CCL.
- SBCL's benchmark-sized run (bench.lisp, median of 7), before (f2d631e)
  and after, alternating cold images: 896.7 / 852.0 and 900.7 / 862.9 ms,
  so after is no slower. I did not measure where the gain comes from. The
  likeliest place is the default range entry (`:native`, `:auto` over 2 MB),
  where `%utf8-string` replaced `sb-ext:octets-to-string`.

### Not in scope

`tests/fuzz.lisp` (heddle/fuzz, which needs cl-ppcre): `sb-ext:run-program`,
`sb-ext:posix-environ`, `sb-ext:seed-random-state`, `sb-ext:with-timeout` —
left SBCL-only.

Implementations other than SBCL and CCL load neither backend: heddle's
reference to a `host:` name is then undefined.

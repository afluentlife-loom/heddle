# heddle

A regular-expression engine for Common Lisp.

A *heddle* is the part of a loom that lifts and orders the warp threads.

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
  - XPath 4.0's additions to them (below), each refused when the dialect is set to 3.x;
  - the Unicode classes and XSD's block escapes;
  - `\i`/`\c`, character-class subtraction, and the `s m i x q` flags;
  - fn:replace's replacement syntax and fn:tokenize's rule;
  - routing between the engines.
- **A cl-ppcre backend** (`heddle/ppcre`), by name. A counted repetition too large for `:thompson` to unroll goes to `:native`, which counts it: the body is built once between two counter states, and the backtracker keeps its choices on a heap stack, so neither the compile nor the match grows with the bound.

## Two engines, one decision

`:auto` routes each pattern:

- **To `:thompson`** (linear time) whenever it can express the pattern.
- **To `:native`** otherwise:
  - a back-reference, which is not a regular language;
  - a look-around assertion (XPath 4.0), which tests a pattern at a position without consuming it, unless it is a positive lookahead that ends the pattern;
  - a capturing group whose capture F&O 3.1 leaves implementation-dependent.

`regex-routing-info` says which engine a pattern gets and why.

**Routing by use.** `:captures nil` (on `compile-xpath-regex` and `regex-routing-info`) promises the caller reads only whether and where a match falls, never what a group captured — `fn:matches`, `fn:tokenize`, an XSD pattern facet. The capture-zone rule then does not apply, and such a pattern stays on `:thompson`. The backtracker is exponential on nested nullable repetition; `^((?:b?|(?:d{0,2}a*)*)+(?:(?:d*|c)*|a?)c*)+b*c` against seven characters took over a minute there for a capture nobody read. A back-reference still goes to `:native`: it reads its capture whatever the caller does.

**Inside `:native`**, a pattern is still split: the runs that need no backtracking go to `:thompson` too. That is [fancy-regex](https://docs.rs/fancy-regex)'s hybrid, back-ported. A catastrophic part of a back-reference pattern therefore stays linear. For example, `^(x)\1(?:a+)+$` over `xx`+`a`×22+`y` takes 0.01 ms rather than 270 ms, and longer inputs stay flat. `*delegate-subexpressions*` turns this off.

**Literal prefilters.** An unanchored search on either engine skips straight to positions where a match can begin. Every match of `needle\d+` starts with "needle", and every match of `cat|dog` starts at a `c` or a `d`. The prefix, or a set of at most 16 first characters, comes from the AST at compile time. It is not used for case-insensitive compiles. `*literal-prefilter-enabled*` turns it off. On about 880 KB of text with no match, `needle\d+` takes 0.7 ms instead of 14 ms on `:thompson`, and instead of 24 ms on `:native`.

A set of two or more first characters is sought with a bit test, and past the next eight characters sixteen at a time, where the set is at most four runs of ASCII codes and NEON is there: `(ERROR|WARN) \d` over a 134 KB log that holds neither word takes 11.5 µs, where asking each character took 271 (2026-10-10). And a search stops asking a prefilter whose places turn out to be close together, under 32 characters apart on average over its first 256 asks: finding each one then costs more than stepping to it. `(fox|dog) \d+ [A-Z]` over prose, with an `f` or a `d` every 25 characters, takes 108 µs so, where it took 312. An ask that finds no place at all is not counted, so many short values with nothing in them do not turn a prefilter off.

**Inner literals.** A prefilter also takes a literal from *inside* the pattern, such as `@example.com` in `\w+@example\.com`. Every match contains it, between min(A) and max(A) characters after its start, where A is the part of the pattern before it. If the rest of the input does not contain it, there is no match, whatever A is. When A's length is bounded, as in `[a-z]{1,8}=`, the search also skips to the next occurrence minus max(A). On 126 KB of text without the literal, `\w+@example\.com` takes 0.1 ms instead of 0.5 ms. On `:native`, `(\w+)\s\1::` takes 0.09 ms instead of 30 ms. Where the literal occurs in nearly every match, the literal search reads ahead of the engine, which costs about 10%. `*inner-literal-prefilter-enabled*` turns it off.

**A test for a match, from any of the pattern's literals.** A search for the leftmost match starts from a literal only where the part before it cannot hold it, and from the pattern's first: that is what makes the first occurrence to yield a match the right one. Whether there is a match at all needs less. Every match holds every literal of the pattern's top-level sequence, with the part before it matching up to it, so at each occurrence that part is read backwards and, where it finds a start, the pattern is run forward from there. `[a-z]+ \d+x` has a space, which is everywhere, and an `x`, which `[a-z]+` can hold; match-p starts from the `x`. The literal taken is the rarest-looking after the first, and it is sought by its own rarest-looking character. The backward reading is counted, and past the input's length the literal is given up and the search steps, so the work stays linear. A probe drops a literal whose occurrences cost more than half of what they let the search pass. Most occurrences are turned away by the one character before them (the `x` of `fox`, after an `o`, where a digit must stand), and that is asked of the reading's first state where the occurrence is found, with no reading begun: 8 ns an occurrence less.

A class serves as a literal does. Every match of `(fox|dog) \d+ [A-Z]` holds a capital with `(fox|dog) \d+ ` matching up to it, and its two spaces are everywhere where a capital is not. So of the classes in the pattern's top-level sequence, alone or repeated once or more, the one whose commonest ASCII member looks rarest is tried before the literals, if that member is no small letter, space or newline: the characters outside it are passed sixteen at a time, and what stands before each occurrence is read backwards. Which class is chosen on the regex's first such test, not when it is compiled, since choosing takes the classes' charsets. The same probe drops a class that comes too often (the digits of `[a-z]+ \d+x`, each of which costs a word read back and the pattern run forward again, which the probe counts too), and the literals are tried after it. A class with members past ASCII cannot pass text that is past ASCII, where every character has to be asked: a search that meets sixty-four such characters is left to the stepping, and after four the class is turned off. `*reverse-class-enabled*` turns it off.

| match-p, a miss (Apple M5, 2026-10-11) | stepping | from the literal or class | Rust `regex` |
|---|---|---|---|
| `[a-z]+ \d+x`, 99 KB of prose | 115 µs | 17 µs | 17 µs |
| the same, as UTF-8 octets | 108 µs | 14 µs | 17 µs |
| `\w+: value \d+ at hostz`, a 134 KB log | 143 µs | 5 µs | |
| `(fox|dog) \d+ [A-Z]`, the prose, which has no capital | 50 µs | 6 µs | 33 µs |
| the same, as UTF-8 octets | 50 µs | 4 µs | 33 µs |
| the same, each sentence begun with a capital | 49 µs | 37 µs | |
| `over the \w+ [A-Z]`, each sentence begun with a capital | 128 µs | 37 µs | |

Over octets the part before the literal is read backwards a sequence at a time: an octet under 128 is its character, and a longer one is found by stepping back over its continuation octets to the lead, whose length must be the distance. There a test needs any start, not the leftmost, so the reading stops at the first it finds. Octets that are not a whole sequence are handed to the forward search, which answers as before.

`*reverse-inner-enabled*` turns it off, with the search from the first literal.

**One-pass captures.** An anchored match on `:thompson` that wants its groups first tries a lazy one-pass DFA. This works when the next character always settles which way the match goes, as in `^(\d{4})-(\d{2})-(\d{2})$`. The match then takes one cached state per character, with no thread list and no capture row copied per thread. heddle's character tests are opaque closures, so it can't prove one-passness ahead of time the way RE2 does. Instead it finds out while matching. When two paths accept the same character, that match is rerun on the Pike VM, and the regex stops trying one-pass. The date pattern above runs in 115 ns instead of 2.5 µs. `*onepass-enabled*` turns it off.

**Nested counted repeats.** The optional copies in `x{n,m}` compile nested, `x(x(x)?)?`, as RE2's simplifier does. The chained form `x?x?x?` would let "skip one copy, take the next" compete with "take one, skip the next". The answers are the same, but the backtracker would try 2^(m−n) paths on a failure instead of m−n+1, and no `{n,m}` pattern could be one-pass. `^a{0,22}b` against 22 `a`s takes under 0.01 ms instead of 113 ms on the backtracker with delegation off, and `[a-z]{2,6}` is now one-pass. `*nest-counted-repeats*` restores the chained form.

**Reverse-DFA search.** An unanchored search on `:thompson` (match-p, scan, scan-all, replace, tokenize) runs on two lazy DFAs, as RE2's does. The forward DFA's states are ordered thread lists. Each step drops lower-priority threads on an accept and stops seeding new starts once a match is in hand, so its last accept is where the Pike VM's leftmost-first match ends. A DFA over the reversed pattern then walks back from that end to the leftmost start. Groups, when wanted, come from a run pinned at that start, which the one-pass engine usually answers. Multiline line anchors and `\b` read the characters on either side of their position, and the DFAs model this, as RE2 does. A state records the kind of the character before it: start of input, newline, carriage return, word character or other. Whether a match ends at a position is decided by the transition that reads the next character. The reversed pattern mirrors the anchors exactly; XPath's `^`, which fails after a final newline, needs its own mirror kind. Over 134 KB of log text, a multiline `^\s*(\w+):` scan takes 3.8 ms instead of 8.4 ms. Only cl-ppcre's `$` that allows a final newline, which looks two characters ahead, keeps the Pike VM, as does a pattern whose DFA keeps overflowing its state budget. On about 99 KB of text, `\w+@\w+` with no match takes 0.36 ms instead of 176 ms, and scan-all of `(\w+) (\d+)` takes 0.66 ms instead of 185 ms. `*search-dfa-enabled*` turns it off.

**Bounded backtracker.** This is a backtracker with one visited bit per (state, loop context, position), as in RE2's BitState and Rust's BoundedBacktracker. It never explores the same place twice, so its work is bounded by states × span, and it is used only when that bitmap fits in 256 KB. With no back-reference, a visit's outcome does not depend on the route that reached it. The empty-iteration rule is the one exception, and the loop context in the key covers it. So the first success it finds is `:native`'s own first path, captures included. It does two jobs:
- **Grouped runs.** A grouped run pinned at a known start tries it after one-pass and the cached thread lists (below), and before the Pike VM. That covers an anchored pattern, or a match whose span the search DFAs found, in which case it reads only that span.
- **Capture zones.** Under `:auto` with the `:native` fallback, a capture-zone pattern goes to `:thompson` with *exact* captures. Its groups come from the bounded backtracker, or from `:native`'s executor when the bitmap would not fit. That keeps the promise of `:native`'s values without `:native`'s exponential time: the nested-nullable pattern under Routing by use now reports its captures in 0.02 ms.

`*bounded-backtracker-enabled*` and `*bounded-capture-zones*` turn these off.

**Cached thread lists.** One-pass serves while one thread is alive at a character. Two are alive more often than a pattern's look suggests. XPath's `\w` takes symbols, `=` among them, so `(\w+)=(\d+)` is ambiguous at every `=`, and `(.+)/([^/]+)` is at every `/`. Such a pattern's groups went to the bounded backtracker, which walks a state at a time: about 500 ns for `key12=36`, where a date's groups cost 50.

The Pike VM answers these in time linear in the match, and what it does at a character depends only on which NFA states are on its thread list and on the character's class, not on what the capture rows hold. So that work is done once and kept. A state is a thread list. A transition is the next list and a map: for each cell of each of the next list's rows, the cell of the current rows it copies, or the position. A step is then one load and the map's moves, made in the rows themselves and ordered so that no cell is written before a later move has read it; a cell that copies itself is not touched. The closure is the Pike VM's own, walked from rows of markers as one-pass walks its one thread's, so the priority order and the empty-iteration rule are not copies. In a loop's run the same transition is taken character after character, and once the cells that settle have, only those that go on changing are written: one or two.

It is tried after one-pass and before the backtracker, for a warm regex with no context assert. A capture zone's groups stay the backtracker's. A regex whose lists pass 1,024 stops using it.

A search that wants its groups can be made by the lists alone. Seeded as the Pike VM seeds a search, a thread from the pattern's start joins the list at every position until a match is in hand, and each thread carries where it began in a cell of its own: one pass gives the leftmost-first match, its start and its groups, where the search DFAs read the match forward, then backward, and the pinned lists a third time. The lists cost about 2.7 ns a character wherever they are read and the DFAs pass what is not a match at 1 ns or less, so this is for matches that come close together. A regex keeps the sums of the characters before its matches and in them, and searches by the lists while the first is no more than the second and sixteen a match. A pass that reads its budget of characters with no match in hand gives up, is counted as a long gap, and the search DFAs answer. The row of a match in hand is kept only where the next list holds no match, not at every character of a `.*` that ends a pattern.

| groups where two threads are alive (Apple M5, 2026-10-11) | backtracker | pinned lists | searched by the lists | Rust `regex` | ICU |
|---|---|---|---|---|---|
| scan-all `(\w+)=(\d+)`, 4,000 pairs | 2.26 ms | 0.64 ms | 0.50 ms | 0.53 ms | 0.51 ms |
| scan-all `(.+)/([^/]+)`, 2,000 paths | 2.63 ms | 0.67 ms | 0.48 ms | 0.71 ms | 0.46 ms |
| `^(.+)/([^/]+)$`, a 31-character path | 1090 ns | 163 ns | | 234 ns | 311 ns |
| scan-all `(\S+)\s*=\s*(.*)`, 2,000 lines | 1.63 ms | 0.56 ms | 0.42 ms | 0.42 ms | 0.25 ms |

`*tracked-enabled*` turns the lists off, and `*tracked-search-enabled*` the search by them.

**Warm-up.** The search DFAs, one-pass states and alphabets cost allocation to build, and a regex used once on a short string never repays it. So a regex counts the characters it has searched. These are built only once it has searched `*dfa-warm-work*` characters (4,096), or at once for a single input of `*dfa-warm-input*` characters (1,024) or more. Until then it runs the Pike VM and the character-keyed anchored DFA. When it becomes warm, the anchored DFA and one-pass tables are cleared once, so they rebuild with the alphabet. On a cold replay of 328 QT3 regex calls, with every pattern compiled and used once, heddle allocates 1.72 MB against 1.65 MB before this work. Building everything eagerly cost 9.4 MB.

**Unicode categories by table.** Outside ASCII, every `\p{…}` category, `\w` and `\d` test used to call cl-unicode's `general-category`, a tree lookup of about 80 ns per character. Now a category is a one-byte ID in a 64 KB table per Unicode plane. Each table is built once per image (about 10 ms) the first time a character of its plane is tested, and a test is a mask of the IDs it accepts, about 4 ns. On 34 KB of Greek, Cyrillic and CJK text, a Pike-VM scan of `(\p{Lu})(\p{Ll}+)` takes 2.4 ms instead of 5.8 ms, and `:native` on `(\p{L}+) \1\d` takes 10.8 ms instead of 17.6 ms. The tables agree with cl-unicode at every code point.

**Character classes as ranges, with alphabet compression.** Every character test also has its *charset*: the exact code points it accepts, as sorted ranges. Literals, classes, case folding, `\p{…}`, blocks, `\w` and `\i` all have one, and the tests check each against its test at every code point. A program's charsets divide the code points into a few *alphabet classes*, sets that every test treats alike, as RE2 and Rust do with bytes. The DFAs and the one-pass engine key their transitions by class, one slot per class for every character. Before, a state had a 128-slot ASCII array plus a list it searched linearly, one entry for each distinct non-ASCII character it had seen. On 100,000 characters of CJK text with 4,000 distinct characters, an unanchored `\p{Lo}+\d` that finds nothing takes 0.9 ms instead of 308 ms. A compile costs about 0.25 ms more, and the first Unicode category used scans the code points once per process (about 130 ms). A pattern from a front end's opaque predicate has no charset and keys by character as before. `*alphabet-compression*` turns it off.

**A step limit on the backtracker.** A pattern with a back-reference stays on `:native`, and a backtracker can take exponential time: `^(a|aa)*\1b` against forty `a`s then `xb` tries every way of splitting the run, 165 million of them. After `*backtrack-step-limit*` steps (10,000,000 by default, PCRE2's match limit) the search signals `regex-backtrack-limit-exceeded`, which names the pattern. On an M5 Max a search stops there after about 0.4–0.5 s, not the 60 ms this README once said: `^(a|a)*\1b` against forty `a`s took 416 ms to stop, and with `xb` after them 459 ms. Both of those now answer before the limit. An anchored pattern's search first checks for a literal every match contains, so the forty `a`s with no `b` are refused in 23 ns. An alternative that repeats an earlier single character is compiled once, so `(a|a)` gives each `a` one way, not two, and the `xb` input is refused in 4 µs. The budget covers one search for one match, as PCRE2's covers one match call, so a long scan with many matches is not penalised for its length. `nil` is no limit. The other engines are linear or bounded and take no step limit.

## Use

```lisp
(asdf:load-system "heddle/xpath")

(heddle:xpath-regex-match-p (heddle:compile-xpath-regex "^\\p{Lu}\\w*$") "Heddle")   ; => T
(heddle:xpath-regex-replace-all (heddle:compile-xpath-regex "(a)(b)") "xaby" "$2$1") ; => "xbay"

;; the core alone, with names:
(asdf:load-system "heddle")
(heddle:with-captures (y m)
    ('(:sequence (:named-register y (:greedy-repetition 4 4 :digit-class)) "-"
                 (:named-register m (:greedy-repetition 2 2 :digit-class)))
     "on 2026-09")
  (list y m))                                                                       ; => ("2026" "09")
```

### What the caller adds to make fn:matches, fn:replace, fn:tokenize and fn:analyze-string

heddle is the regular-expression engine under those functions, not the functions. Four of their rules are the caller's:

- **The flag string.** `compile-xpath-regex` takes the flags as keywords: `:single-line`, `:multiline`, `:case-insensitive`, `:extended`, `:quote` and, under 4.0, `:comments`. Reading `$flags` is the caller's job, and so is raising err:FORX0001 for a character that is not a flag (F&O 3.1 §5.6.2).
- **err:FORX0003.** F&O 3.1 says fn:replace (§5.6.4) and fn:analyze-string (§5.6.6) raise it when the pattern matches the zero-length string. `xpath-regex-replace-all` does not refuse such a pattern, so the caller asks first. The test is `xpath-regex-match-p` of the pattern against `""`. F&O 4.0 §6.3.2 and §6.3.4 drop the refusal.
- **The q flag's replacement.** Under q, fn:replace's replacement is literal: `$` and `\` are not special (F&O 3.1 §5.6.4). `xpath-regex-replace-all` always reads `$N` and `\`, so under q the caller escapes the replacement or splices the matches itself.
- **fn:analyze-string's result.** heddle gives every match with its groups (`xpath-regex-scan-all`) and each group's parent (`regex-group-parents`). Building the `fn:match` and `fn:non-match` elements, with `fn:group` nested as F&O 3.1 §5.6.6 describes, is the caller's job. A group that took no part in a match captured nothing, and gets no `fn:group`.

**`xpath-regex-split` is F&O 3.1 §5.6.5's fn:tokenize.** It signals an error for a pattern that matches the zero-length string, under every dialect, `:maximal` included. That error is 3.1's err:FORX0003, and the caller maps it to that code. F&O 4.0 §6.3.3 instead allows such a pattern and gives the zero-length matches their own rule. A 4.0 caller applies that rule itself, as cl-xml-vocabularies' fn:tokenize does. heddle does not offer it under `:maximal`, so one entry point never has two meanings by dialect.

**A back-reference to a group that captured nothing** matches the zero-length string (F&O 3.1 §5.6.1.4). In Perl and cl-ppcre it fails. A capture from an earlier iteration of a repetition counts as nothing to a back-reference in a later one. So `(a)?\1b` matches `b`, and `^((.)?a\2)+$` matches `babadad`, as QT3's perl-tests p294, p295 and p303 expect. The s-expression front end and the `:ppcre` backend keep cl-ppcre's rule.

**The grammar's digits are 0 to 9.** A back-reference is `\` [1-9][0-9]*, a quantifier's counts are [0-9]+, and in a replacement `$` must be followed by [0-9] (F&O 3.1 §5.6.1, §5.6.4). A decimal digit of another script is never one of them: `(a)\١` and `a{٣}` are refused, `\1٣` is `\1` then `٣`, and the replacement `$٣` is err:FORX0004. heddle reads these digits itself, so every implementation answers the same; SBCL's `digit-char-p` takes every Unicode decimal digit, and CCL's only 0 to 9. `\d` is still `\p{Nd}`.

### XPath 4.0's regular expressions

F&O 4.0 (editor's draft of 15 September 2026, §6.1) adds to the 3.1 syntax, and heddle takes each addition:

| | | where it runs |
|---|---|---|
| `(?<name>…)` | a named group, numbered as any other; a name is a letter then letters and digits, and is used once | every engine |
| `\k<name>` | the back-reference to that group's number | `:native`, as `\1` |
| `\#` | the character `#` | every engine |
| the `c` flag, `:comments t` | a comment runs from a `#` to the next, or to the end; not inside a class, not after a backslash | every engine: the comments are removed before the pattern is read |
| `\b` `\B` | a word boundary, and not one, by XPath's own `\w`: a symbol, a mark and any digit are word characters and `_` is not | every engine |
| `(?=…)` `(?!…)` | lookahead; a group inside a positive one captures, from the first way the assertion matches | `:native`; `:thompson` for a positive one that ends the pattern |
| `(?<=…)` `(?<!…)` | lookbehind: alternatives of single characters and classes, each of a fixed length | `:native` only |

The look-arounds also have their long spellings, `(*positive_lookahead:…)` and the other three. And 4.0 takes one thing away: an assertion (`^`, `$`, `\b`, a look-around) may not be followed by a quantifier, so `alpha$+`, which 3.1 took, is refused.

```lisp
(heddle:regex-group-names "(?<kind>Chapter|Appendix)\\s+(\\d+)")   ; => #(NIL "kind" NIL)
(heddle:compile-xpath-regex "a #the first# b" :comments t :extended t)
```

`regex-group-names` gives each group's name by its number, as `regex-group-parents` gives its nesting: a match's groups are numbered, and a caller that keys them by name (fn:matching-segments, `$<name>` in a replacement) reads the name from there.

**Which dialect.** `*regex-dialect*` is `:maximal` by default, which is 4.0. Bound to `:xpath-3.0` (or `:xpath-2.0`), every row above is refused as it was, and `alpha$+` is taken: QT3 and the XSLT 2.0 and 3.0 test sets expect those errors, so a caller running a 3.x conformance suite binds it. The dialect is part of what a compiled pattern is cached by.

**What a look-around costs.** A pattern with one goes to the backtracker whole, but for the case below: no search DFAs, no skips, no one-pass, and the step limit applies. `:thompson`, named explicitly, refuses it. `\b` stays on the automaton routes, at the price any context assert has there: a pattern with one does not use the cached thread lists for its groups, nor start a test for a match from a literal or class that stands after it.

A lookahead is asked once at a position; what follows it does not backtrack into it, and where what follows fails, what it captured is given back. A group in a negative lookahead is numbered and never captures. A group captured in a lookahead need not lie inside the match.

**A lookahead that ends the pattern.** `X(?=Y)` needs no backtracker. It matches from the same places as `X(Y)`, by the same way through X, and captures the same in Y: a backtracker tries X's ways in order and for each asks Y, which is the order the automaton keeps its threads in. Only the match's end differs. So where a pattern's only look-arounds are positive lookaheads that end it, or end alternatives of it, `:auto` gives it to `:thompson` as `X(Y)` with Y in a hidden group, and a match ends where that group began; the next search of a scan starts there, so the text a lookahead read is there for the next match. Whether it matches at all is asked of `XY` with no group, where a literal or a class in Y stands at the top level for a test to start from.

Not `X(?=Y)$`, where the `$` asks of X's end; not a negative lookahead; not one in a group or a repeat; and not where a group's capture is implementation-dependent and the caller reads it. `*trailing-lookahead-enabled*` turns it off.

| (Apple M5, 2026-10-13) | backtracker | automaton |
|---|---|---|
| match-p `[a-z]+ \d+(?=x)`, a miss over 99 KB | 19.2 ms | 17 µs |
| match-p `fox(?= \d+ [A-Z])`, a miss over 99 KB | 513 µs | 6 µs |
| scan-all `\w+(?==)`, 4,000 matches in 55 KB | 7.9 ms | 0.47 ms |
| scan-all `(Chapter\|Appendix)\s+(?=(\d+))`, 1,000 matches in 61 KB | 357 µs | 174 µs |
| scan-all `.(?=(.))`, a match at each of 20,000 characters | 1.69 ms | 1.77 ms |

The last is the worst case for it, a match and its groups at every character, and is level.

### Octets, and a function made once

A caller that holds text as UTF-8 octets asks `xpath-regex-match-range-p` with the buffer and a start and end. The linear engine reads the octets where they lie and makes no string. `xpath-regex-reads-octets-p` says whether a regex's backend does that or decodes first.

**UTF-8 octets** are read by heddle's own strict decoder, the same on every implementation and every backend, and in place or decoded first. Ill-formed UTF-8 is never read as a character and never signals. It reads as **one U+FFFD for each maximal subpart** of an ill-formed sequence, the Unicode Standard's recommended practice and the WHATWG decoder's rule. So the octets ED A0 80 (an encoded surrogate) are three U+FFFD, the overlong C0 80 is two, a sequence cut short (E2 82, then `A`) is one and then `A`, and F8–FF or a lone continuation octet is one each. Positions handed back (`xpath-regex-scan-range`, `xpath-regex-map-range`, `with-range-captures`) count the octets as the decoder reads them. `docs/host-layer.md` has the table.

A caller that asks one regex of many values, as a schema's pattern facet is asked of every value of its type, can take `xpath-regex-range-matcher`. It returns a function of the buffer, start and end that answers as the range entry does. The function is made once and called with no generic dispatch, and for an anchored pattern it walks a value's ASCII octets itself.

```lisp
(let ((date-p (heddle:xpath-regex-range-matcher
               (heddle:compile-xpath-regex "^\\d{4}-\\d{2}-\\d{2}$" :captures nil))))
  (funcall date-p octets start end))
```

| ten or so octets, per call (Apple M5, 2026-10-10) | range entry | the function |
|---|---|---|
| a date | 16.7 ns | 8.3 ns |
| an integer | 13.5 ns | 5.5 ns |
| an empty value | 9.9 ns | 3.3 ns |
| a Greek word | 20.6 ns | 20.3 ns |

The function holds the regex and none of its caches, so it stays right whatever is cleared or rebuilt beneath it, and may be called from several threads.

### A match's span over octets

```lisp
(xpath-regex-scan-range compiled buffer start end)            ; → match-start, match-end, or NIL
(xpath-regex-scan-range compiled buffer start end :from here) ; the first match at or after HERE
```

`xpath-regex-scan-range` is `xpath-regex-scan` for a caller holding octets: the first match in `buffer[start, end)`, as its start and its end, both indexes into the buffer. The span only, no groups. `:from` is where the search begins while the value stays all of the range, so the next match is asked for from the last one's end, and `^` and a line's start are still read as they stand in the value.

```lisp
(xpath-regex-map-range function compiled buffer start end)    ; → how many matches
```

`xpath-regex-map-range` calls `function` with the start and the end of every match in `buffer[start, end)`, in order, and returns their number: the matches `xpath-regex-scan-all` finds in the string those octets are, with nothing made for them. One call for a range's matches, where asking `xpath-regex-scan-range` for each costs about 13 ns a match before an octet is read.

On `:thompson` the octets are read where they lie. A pattern that is one class repeated (`\d+`, `[a-z]+`, `\p{L}{2,}`) has a loop of its own, as over a string: the octets just after a match are asked one at a time, and past eight of them the ASCII octets outside the class are passed sixteen at a time. Any other pattern, once warm and if not anchored, is searched by its DFAs. The forward search DFA walks on past the first place a match ends to the leftmost-first match's own end; the reversed pattern's, read backwards a sequence at a time, gives its start. A search that begins with nothing under way first passes the octets that would leave it so, sixteen at a time, while that pays. Where the pattern's first literal cannot be held by what stands before it, the search starts from the literal's occurrences instead, as over a string. What cannot be read so (a cold regex, an anchored one, octets that are no whole sequence) is decoded into the regex's scratch string and counted back to octets. Any other backend decodes.

| every match (Apple M5, 2026-10-11) | one call | one after another | the string's spans |
|---|---|---|---|
| `\d+`, 2,000 in 99 KB | 36 µs | 57 µs | 50 µs |
| `[a-z]+`, 18,000 in 99 KB | 169 µs | 405 µs | 228 µs |
| `\p{L}+`, 14,018 in 100,000 CJK characters | 640 µs | 785 µs | 517 µs |
| `fox \d+`, 2,000 in 99 KB | 97 µs | 113 µs | 137 µs |
| `(\w+) (\d+)`, 2,000 in 99 KB | 208 µs | 220 µs | 180 µs |
| `(\w+)@(\w+)`, 200 in 66 KB | 12.0 µs | 14.6 µs | 15.0 µs |
| `\w+: value \d+ at host7`, 308 in a 134 KB log | 169 µs | 175 µs | 315 µs |

The string's spans are the same matches found in a string already decoded, no result made for them.

### A search that idles is not stepped through

A search DFA's step costs about 1.1 ns a character, and most of a search that finds nothing is spent in one state, stepping to itself. Over octets, heddle does not take those steps. Each state has a set of octets that leave it where it is and accept nothing. Where the walk is found looping in a state, a run of that state's octets is passed sixteen at a time, and stepping resumes at the first octet outside the set. Text past ASCII is passed too where every such character leaves the state alone, as it does for a pattern of ASCII characters.

The walk is looked at now and then, not at every step. A skip that passes eight octets or more brings the next look near; one that does not puts it twice as far off, up to a kilobyte. So text that does not pay is looked at ever less.

Two things are kept. Within a search, the state whose skip last paid: a match that begins and fails leaves the walk back in that state, and the next look skips from it at once. And from one search to the next, the DFA keeps how far into a search to look first: sixteen octets, doubled by each skip that does not pay up to 64, and put back by one that does. A scan is many short searches, and a schema's facet many short values; without that, each tried again what the last had found not to pay.

| a miss over about 100 KB, as octets (Apple M5, 2026-10-10) | stepping | with the skip | Rust `regex` |
|---|---|---|---|
| `\p{Lu}\p{Lu}\d`, prose | 107.7 µs | 3.8 µs | 23 µs |
| `(ERROR\|WARN) \d`, a log | 118.1 µs | 4.2 µs | 11 µs |
| `[A-Z]{3}\d`, 100,000 CJK characters | 270.6 µs | 10.2 µs | 63 µs |
| `(fox\|dog) \d+ [A-Z]`, prose | 107.5 µs | 48.9 µs | 33 µs |
| `[a-z]+ \d+x`, prose | 107.7 µs | 108.1 µs | 17 µs |

The last row's state changes at every word, so nothing is passed and nothing is lost. `*octet-skip-enabled*` turns the skip off.

The search over a string does the same. A string holds a character in four bytes, so sixteen characters are four registers; they are narrowed to sixteen octets, an ASCII character to its code and any other to some octet past 127, and the octet search's lookup is asked of those.

| a miss over about 100 KB, as a string (Apple M5, 2026-10-10) | stepping | with the skip | Rust `regex` |
|---|---|---|---|
| `\p{Lu}\p{Lu}\d`, prose | 108.6 µs | 5.8 µs | 23 µs |
| `[A-Z]{3}\d`, 100,000 CJK characters | 178.8 µs | 6.0 µs | 63 µs |
| `(fox\|dog) \d+ [A-Z]`, prose | 109.0 µs | 49.8 µs | 33 µs |
| `[a-z]+ \d+x`, prose | 108.5 µs | 109.0 µs | 17 µs |

It keeps the same two things, and the DFA's distance to a first look is one for both searches. `*string-skip-enabled*` turns the skip off.

A scan's searches each start where the last match ended, with nothing under way. That start has an older skip of its own, a character at a time; a run still going after sixteen characters is now handed to the same lookup.

Text past ASCII is passed where every character past ASCII leaves the state alone, as it does for a pattern of ASCII characters. For a pattern that is not, it does not: `\p{Lu}\p{Lu}\d` idles through small letters and leaves on a capital, in any alphabet. But an alphabet's letters lie together, so over a string a state's set may have a page as well: 128 codes past ASCII, each with its bit. Where the sixteens stop at a character past ASCII that the state would have stayed on, the 128 codes about it are asked of the state once and kept, and from then on the sixteen characters are narrowed twice, as they stand and less the page's first code, and looked up in both tables. One page a state, the first its text shows. It costs about twice the work a sixteen, so half of what it passes is counted when the walk decides how soon to look again. The octet search has no page: there a letter is two octets, and what leaves a state is decided by the pair.

| `\p{Lu}\p{Lu}\d`, a miss over a string (Apple M5, 2026-10-11) | stepping | with a page |
|---|---|---|
| 105,000 characters of Greek, small letters | 122 µs | 11.5 µs |
| 123,000 characters of French, small letters and accents | 135 µs | 13.4 µs |
| 85,000 characters of Greek, a capital every seven or so | 97 µs | 100 µs |
| 99,000 characters of French, a capital every twelve or so | 113 µs | 105 µs |

The last two are not helped: a run of seven characters is not worth a look.

## Tests

```lisp
(asdf:test-system "heddle")
```

The library's own suite covers:

- the core alone;
- the dialect's semantics and refusals;
- routing;
- delegation, differentially against the plain backtracker, including groups named by a back-reference;
- agreement between the engines.

The W3C conformance suites (QT3; XSLT 3.0 `regex`, `regex-syntax`, `regex-classes`) run through cl-xml-vocabularies (as `cl-xml-vocabularies/regex`), where heddle was built. Its design history is there too: `docs/regex-engine-scope.md`, `docs/pike-vm-scope.md` and `docs/lazy-dfa-scope.md`.

### Fuzzing

```lisp
(asdf:load-system "heddle/fuzz")       ; needs cl-ppcre
(heddle-fuzz:run :seed 1 :count 2000)
```

The fuzzer runs heddle's engines (`:native` with and without delegation, `:thompson`, `:auto`) against each other and against cl-ppcre, on random patterns and inputs. It stays within the part of the dialect where XPath and Perl are specified to agree, and `tests/fuzz.lisp` lists each restriction. Each disagreement is shrunk to a minimal pattern, input and flags before it is reported:
- **INTERNAL:** heddle's own engines disagree. That is always a bug.
- **ORACLE:** heddle agrees with itself but not with cl-ppcre. When `perl` is installed, the fuzzer asks it which side it takes.

A run checks first that it can see the known dialect differences, and stops if it can't. One of them is in the findings on purpose: a back-reference to a group that captured nothing is XPath's zero-length match and Perl's failure. Those findings are expected. perl, which is asked only about the first match, sides with cl-ppcre on them, or is undecided when the difference comes later.

### SIMD, and sb-simd's internal loads

Where SBCL's `sb-simd` contrib loads (arm64 and x86-64), literal and class searches compare several characters or octets a register. Without it heddle takes its scalar loops and gives the same answers.

The search loops load each register with an **internal** of `sb-simd` rather than its public accessors, because the public ones bounds-check every load even at `(safety 0)`, and that cost the searches a quarter to a half of their speed:

| | internal | beneath the public |
|---|---|---|
| arm64 | `SB-SIMD-NEON::%U8.16-LOAD` | `U8.16-AREF` |
| arm64 | `SB-SIMD-NEON::%U32.4-LOAD-FROM-STRING` | `U32.4-STRING-REF` |
| x86-64 | `SB-SIMD-SSE2::%U32.4-LOAD-FROM-STRING` | `U32.4-STRING-REF` |
| x86-64 | `SB-SIMD-AVX::%U32.8-LOAD-FROM-STRING` | `U32.8-STRING-REF` |

Those loads are therefore **not bounds-checked by sb-simd**. heddle guards them itself: each routine checks its start and end against the vector once on entry, and each loop stops a full register short of the end.

`src/simd-load.lisp` is the one place the internals are named. Its heading comment and `%SIMD-LOAD`'s docstring set out:

- which internals, and what they compile to;
- how the compiler is asked for them by name, so an SBCL without them falls back to the checked accessors with a style warning;
- every guard, routine by routine (the octet skip's are in its own file's heading, `src/simd-skip.lisp`);
- how to verify the guards.

To verify, push `:heddle-checked-loads` onto `*features*` before loading heddle (into a fresh fasl directory). Every load is then the checked accessor again, and a read past a vector's end is an error where it happens. Run the suite and the fuzzer that way after changing any loop bound or entry check.

## Implementations

heddle supports two Common Lisp implementations:

- **SBCL** (measured on 2.5.11 through 2.6.11; heddle is developed on 2.6.9);
- **Clozure CL 1.14** (on arm64 macOS, x86-64 macOS and x86-64 Linux).

On each, `heddle`, `heddle/xpath` and `heddle/tests` load cold with no compile failure, and the suite passes with none failed. heddle's own host layer (`HEDDLE/HOST`, `src/host/`) gives the few things it needs beyond the standard (CAS, a write barrier, locks, a string's UTF-8 octets, the MOP); `docs/host-layer.md` lists each, and what it is on each implementation. Where heddle had relied on SBCL going beyond the standard, the code is now standard Common Lisp: the range entry checks its bounds itself, and a code point with no character (CCL has none for a surrogate) is answered where heddle makes one. heddle decodes UTF-8 itself, never with the host's decoder, so ill-formed UTF-8 reads the same on every implementation and every backend (see "UTF-8 octets" above).

On CCL there is no `sb-simd`, so every search takes the scalar loops (the same answers, as on an SBCL without the contrib), and the suite takes longer: see `docs/host-layer.md`.

To run the suite from a checkout, cold, on either one — it loads heddle from the checkout it is in, prints `heddle: N passed, M failed`, and exits 0 only when all passed:

```sh
sbcl --noinform --no-userinit --non-interactive --load scripts/run-tests.lisp
ccl -n -b -l scripts/run-tests.lisp      # Clozure CL: darm64cl, dx86cl64, lx86cl64
```

(`heddle/xpath` needs cl-unicode; the script loads Quicklisp's setup when there is one.) Other implementations load neither backend of the host layer, and heddle makes no promise for them.

## Unicode version

The XPath dialect answers its Unicode questions from cl-unicode, whose tables are UCD 13.0.0 (its `build/data` files, `DerivedAge-13.0.0.txt` and `Blocks-13.0.0.txt`). That version decides `\p{…}` and `\P{…}`, `\d`, `\w` and their negations, the word test behind XPath 4.0's `\b` and `\B` (`*xpath-word-test*`), and case folding under the `i` flag. Block escapes come from XSD 1.0's block table, with cl-unicode's blocks behind it. A character assigned after Unicode 13.0 — U+9FFD–U+9FFF, the CJK Extensions H and I, the Vithkuqi letters — is `Cn` here: not a letter, not a word character, and without a case partner.

A caller that needs another Unicode version wraps the doors those answers pass through: the generic functions `char-node-test` and `char-node-charset`, the function `char-property-test`, the word hook `*xpath-word-test*`, and `context-charsets`, which is built from the word hook once per image and keyed by no version.

Case folding is handed in rather than wrapped. `*case-fold-provider*` is NIL for heddle's own fold (cl-unicode's lowercase mapping), or a function of no arguments that answers the run's fold table: a hash table from each code point the fold moves to the code point it folds to. `case-fold-char` asks it at every call, and the preimages a case-insensitive literal or range takes are built from the rows of the table it answers, kept per table, so a caller whose table changes from run to run (a Unicode version, say) is answered from the run's table on every engine, first use and warm.

Under the `i` flag a character range is its characters together with their case-variants, the characters that fold as one of them does (F&O 4.0 §6.2 Flags): `[@-Z]` matches `a` to `z` and the Kelvin sign, and not `_`, which lies between `@` and `z` once folded but is no case-variant of anything in the range.

## Contributing

Issues are welcome: a bug report is most useful with a minimal failing
case (what you ran, the input, the expected and the actual output, your SBCL
version and platform). Pull requests are not accepted for now; the reason is
in cl-xml-vocabularies' CONTRIBUTING.md, as is how security problems are
reported (its SECURITY.md).

## Licence

MIT — see `LICENSE`.

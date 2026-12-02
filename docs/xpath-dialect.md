# The XPath dialect: what heddle answers and what the caller adds

Reference for `heddle/xpath`: the caller's part of fn:matches, fn:replace, fn:tokenize and fn:analyze-string, XPath 4.0's additions, the octet entry points, and the Unicode version. The README is [../README.md](../README.md).

## What the caller adds to make fn:matches, fn:replace, fn:tokenize and fn:analyze-string

heddle is the regular-expression engine under those functions, not the functions. Four of their rules are the caller's:

- **The flag string.** `compile-xpath-regex` takes the flags as keywords: `:single-line`, `:multiline`, `:case-insensitive`, `:extended`, `:quote` and, under 4.0, `:comments`. Reading `$flags` is the caller's job, and so is raising err:FORX0001 for a character that is not a flag (F&O 3.1 §5.6.2).
- **err:FORX0003.** F&O 3.1 says fn:replace (§5.6.4) and fn:analyze-string (§5.6.6) raise it when the pattern matches the zero-length string. `xpath-regex-replace-all` does not refuse such a pattern, so the caller asks first. The test is `xpath-regex-match-p` of the pattern against `""`. F&O 4.0 §6.3.2 and §6.3.4 drop the refusal.
- **The q flag's replacement.** Under q, fn:replace's replacement is literal: `$` and `\` are not special (F&O 3.1 §5.6.4). `xpath-regex-replace-all` always reads `$N` and `\`, so under q the caller escapes the replacement or splices the matches itself.
- **fn:analyze-string's result.** heddle gives every match with its groups (`xpath-regex-scan-all`) and each group's parent (`regex-group-parents`). Building the `fn:match` and `fn:non-match` elements, with `fn:group` nested as F&O 3.1 §5.6.6 describes, is the caller's job. A group that took no part in a match captured nothing, and gets no `fn:group`.

**`xpath-regex-split` is F&O 3.1 §5.6.5's fn:tokenize.** It signals an error for a pattern that matches the zero-length string, under every dialect, `:maximal` included. That error is 3.1's err:FORX0003, and the caller maps it to that code. F&O 4.0 §6.3.3 instead allows such a pattern and gives the zero-length matches their own rule. A 4.0 caller applies that rule itself, as cl-xml-vocabularies' fn:tokenize does. heddle does not offer it under `:maximal`, so one entry point never has two meanings by dialect.

**A back-reference to a group that captured nothing** matches the zero-length string (F&O 3.1 §5.6.1.4). In Perl and cl-ppcre it fails. A capture from an earlier iteration of a repetition counts as nothing to a back-reference in a later one. So `(a)?\1b` matches `b`, and `^((.)?a\2)+$` matches `babadad`, as QT3's perl-tests p294, p295 and p303 expect. The s-expression front end and the `:ppcre` backend keep cl-ppcre's rule.

## XPath 4.0's regular expressions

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

## Octets, and a function made once

A caller that holds text as UTF-8 octets asks `xpath-regex-match-range-p` with the buffer and a start and end. The linear engine reads the octets where they lie and makes no string. `xpath-regex-reads-octets-p` says whether a regex's backend does that or decodes first.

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

## A match's span over octets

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

## A search that idles is not stepped through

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


## Unicode version

The XPath dialect answers its Unicode questions from cl-unicode, whose tables are UCD 13.0.0 (its `build/data` files, `DerivedAge-13.0.0.txt` and `Blocks-13.0.0.txt`). That version decides `\p{…}` and `\P{…}`, `\d`, `\w` and their negations, the word test behind XPath 4.0's `\b` and `\B` (`*xpath-word-test*`), and case folding under the `i` flag. Block escapes come from XSD 1.0's block table, with cl-unicode's blocks behind it. A character assigned after Unicode 13.0 — U+9FFD–U+9FFF, the CJK Extensions H and I, the Vithkuqi letters — is `Cn` here: not a letter, not a word character, and without a case partner.

A caller that needs another Unicode version wraps the doors those answers pass through: the generic functions `char-node-test` and `char-node-charset`, the function `char-property-test`, the word hook `*xpath-word-test*`, and `context-charsets`, which is built from the word hook once per image and keyed by no version.

Case folding is handed in rather than wrapped. `*case-fold-provider*` is NIL for heddle's own fold (cl-unicode's lowercase mapping), or a function of no arguments that answers the run's fold table: a hash table from each code point the fold moves to the code point it folds to. `case-fold-char` asks it at every call, and the preimages a case-insensitive literal or range takes are built from the rows of the table it answers, kept per table, so a caller whose table changes from run to run (a Unicode version, say) is answered from the run's table on every engine, first use and warm.

Under the `i` flag a character range is its characters together with their case-variants, the characters that fold as one of them does (F&O 4.0 §6.2 Flags): `[@-Z]` matches `a` to `z` and the Kelvin sign, and not `_`, which lies between `@` and `z` once folded but is no case-variant of anything in the range.

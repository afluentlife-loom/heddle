# Testing heddle

How heddle is tested beyond its own suite: the fuzzer, and the guards on its SIMD loads. The README is [../README.md](../README.md).

## Fuzzing

```lisp
(asdf:load-system "heddle/fuzz")       ; needs cl-ppcre
(heddle-fuzz:run :seed 1 :count 2000)
```

The fuzzer runs heddle's engines (`:native` with and without delegation, `:thompson`, `:auto`) against each other and against cl-ppcre, on random patterns and inputs. It stays within the part of the dialect where XPath and Perl are specified to agree, and `tests/fuzz.lisp` lists each restriction. Each disagreement is shrunk to a minimal pattern, input and flags before it is reported:
- **INTERNAL:** heddle's own engines disagree. That is always a bug.
- **ORACLE:** heddle agrees with itself but not with cl-ppcre. When `perl` is installed, the fuzzer asks it which side it takes.

A run checks first that it can see the known dialect differences, and stops if it can't. One of them is in the findings on purpose: a back-reference to a group that captured nothing is XPath's zero-length match and Perl's failure. Those findings are expected. perl, which is asked only about the first match, sides with cl-ppcre on them, or is undecided when the difference comes later.

## SIMD, and sb-simd's internal loads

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

Developed and tested on SBCL.

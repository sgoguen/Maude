# Core Maude in Lean 4

An interpreter for the central part of Maude, written in Lean 4 without
Mathlib or other packages.  It loads the original `src/Main/prelude.maude`
and prints what the C++ version prints: the same results, rewrite counts,
state numbers and order of solutions.

## Build and run

    cd lean
    lake build                       # Lean 4.25.0, see lean-toolchain
    .lake/build/bin/maude            # the REPL
    .lake/build/bin/maude file.maude

    Maude> red 2 ^ 100 .
    Maude> search in MY-MODULE : init =>* X:State such that bad(X:State) .
    Maude> show path 12 .

Options are `-no-prelude`, `-no-banner` and `-interactive`.  Library files are
looked for in `$MAUDE_LIB` and in `src/Main` of this repository.

## What is there

* functional and system modules, theories, views (sorts, operators, terms,
  parameters), renaming, summation, instantiation;
* matching modulo associativity, commutativity, identity, idempotence and
  iteration, with extension; memberships, `owise`, conditions with all four
  kinds of fragment, `strat`, `frozen`, `memo`, polymorphic operators;
* `reduce`, `rewrite`, `frewrite`, `search` (with `show path` and
  `show search graph`), `match`, `xmatch`, `parse`, `continue`, `load`,
  `select`, `show`, `set`, tracing;
* built-in `Bool`, `Nat`, `Int`, `Rat`, `Float`, `String`, `Qid`,
  conversions, counters and random numbers;
* the LTL model checker;
* the strategy language: strategy modules, `srewrite`, `dsrewrite`, and
  `search` and `modelCheck` under a strategy.

## What is not

META-LEVEL and LOOP-MODE, unification, narrowing, variants, SMT, sockets, files
and processes, object-oriented modules, the diophantine solver,
`full-matchrew`, the debugger, the profiler, and XML and LaTeX output.
Commands that need these give a warning.  Tracing shows rewrites but not the
steps of solving a condition.  One-sided identities have some differences in
which matches with extension are found.  No properties have been proved: this
is a program in Lean, not a verified one.

## Comparison with the C++ version

    python3 tests/compare.py                 # all files of the subset
    python3 tests/compare.py -v dekker       # one file, with differences

This runs the files in `tests/` and compares each command with the
`.expected` transcript.  Files that use features outside the subset are
skipped (183 of 311, found by their keywords).  In the rest, output of
`show` commands and warnings are not compared.

| commands | same | same result, other count | differ | missing |
|---------:|-----:|-------------------------:|-------:|--------:|
|      627 |  580 |                        1 |     27 |      19 |

Of the 19 missing commands, 17 are in `Transformer`, which needs META-LEVEL,
and 2 need the diophantine solver.  Most of those that differ show the same
result but print something else: warnings about ambiguous terms, graph output,
or condition tracing.

On equational code it is roughly seven times slower than the C++ version
(naive `fib(24)`, 225,073 rewrites: 0.33 s against 0.05 s).

## Layout

| file | contents |
|------|----------|
| `Maude/Term.lean` | sorts, operators, normal forms of terms, term order |
| `Maude/Pattern.lean` | compiled patterns and right sides |
| `Maude/Numeric.lean` | built-in numbers and strings |
| `Maude/Engine.lean` | matching, conditions, reduction, rewriting |
| `Maude/Search.lean` | search and successor states |
| `Maude/Lexer.lean`, `Parser.lean`, `Syntax.lean` | tokens, mixfix grammar, syntax trees |
| `Maude/Build.lean` | operator tables of a flat module |
| `Maude/Module.lean` | modules, views, module expressions |
| `Maude/Print.lean` | printing |
| `Maude/Buchi.lean`, `ModelCheck.lean` | LTL to Büchi automata, model checking |
| `Maude/Strat.lean` | strategy language |
| `Maude/Repl.lean`, `Main.lean` | commands and the loop |
| `Maude/Web.lean`, `Maude/J.lean` | entry points of the browser editor in `../web`, which answer in JSON |
| `WebTest.lean` | runs the browser entry points natively |

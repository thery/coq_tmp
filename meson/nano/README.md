# nano: a non-clausal connection prover in λProlog

A classical first-order prover after Otten's nanoCoP, written in λProlog
and run with the Elpi command line (Elpi 3.7.1, switch `native`). The
matrix is the formula tree itself, as in `MesonNC.v`. It returns a
certificate (the derivation and its connections), our addition for a later
checker: nanoCoP itself only prints a readable proof. Nothing checks it yet.

The design, the key clauses, the certificate format and the results are
described in [doc/nano.typ](doc/nano.typ) (`typst compile doc/nano.typ`).

| file | content |
|---|---|
| [nano.elpi](nano.elpi) | the prover (282 lines) |
| [problems.elpi](problems.elpi) | Pelletier 1-46, 12 invalid formulas |
| [test.elpi](test.elpi), [test.sh](test.sh) | test driver |

## Running

```
./test.sh                 # every problem, 60 s each: name, verdict, seconds
./test.sh p38 x06         # some problems
TIMEOUT=600 ./test.sh p43 # another time limit
./test.sh show p18        # the certificate of p18
```

From Elpi: `accumulate nano.` then `nano F C`. Formulas: `and`, `or`,
`imp`, `iff`, `neg`, `top`, `bot`, `all x\ ..`, `ex x\ ..` over
individuals of type `ind`; an atom is any other term of type `form`.

## λProlog instead of Prolog

| λProlog | Prolog device it replaces |
|---|---|
| binders, copy = application `B X` | `copy_term` on clause copies |
| `pi` for Skolem symbols and copy names | Skolem terms and copy indices built from counters |
| `=>` for the path, the matrix, the copies in use, the bound | path argument, `assert`/`retract` |
| Elpi's unification (with occurs check) | `unify_with_occurs_check` |

## Results

Pelletier 1-17 and 18-46 except 43, 12 invalid formulas rejected, no wrong
answer. Search times (load 10-15): 1-17 in 0.05 s together, 18-46 (28
problems) in 61 s together, of which p38 46 s and p34 15 s; p43 not solved.
Building the certificate costs about 11 % of the search time (see the
document).

# nanoi: nanoCoP-i 2.0 in λProlog

An intuitionistic first-order prover, a faithful port of Otten's
nanoCoP-i 2.0 (same matrix, same steps in the same order, same settings
and strategy schedule, same prefix unification; each rule cites the line
of `nanocopi20_swi.pl` it follows). Propositional certificates are
translated into certificates of the Rocq checker `icheck`
(`MesonIConn.v`, branch meson-sound) and checked by Rocq: that proves the
formula forced in every finite Kripke model (`icheck_sound`), not yet a
Rocq proof of the Prop goal. First-order certificates are not checked.
Design, deviations and measurements: [doc/nanoi.typ](doc/nanoi.typ).

| file | content |
|---|---|
| [nanoi.elpi](nanoi.elpi) | the prover: certificates and the rules that build them |
| [nanoi-core.elpi](nanoi-core.elpi) | what nanoi.elpi and nanoi-search.elpi share: matrix, database, prefix unification, extension clause, deepening |
| [nanoi-search.elpi](nanoi-search.elpi), [testi-search.elpi](testi-search.elpi) | the search alone (proved or not), its test driver (`SEARCH=1 ./testi.sh`) |
| [toicheck.elpi](toicheck.elpi) | certificates → `icheck` certificates, printed as Rocq |
| [problems-i.elpi](problems-i.elpi), [testi.elpi](testi.elpi), [testi.sh](testi.sh) | 46 problems and their driver (`./testi.sh`: all ok) |
| [icheck-test.elpi](icheck-test.elpi) | Rocq file checking the 18 valid propositional problems |
| [tunify-test.elpi](tunify-test.elpi) | T-string unification against Otten's `tunify` (solution counts) |
| [benchi/](benchi) | ILTP runs with Otten's 12-stage schedule (`run.sh`), Rocq checks (`rocq.sh`), search fingerprint (`bench.elpi`, `steps`) |

**Search alone.** [nanoi-search.elpi](nanoi-search.elpi) is nanoi without
the certificate (answer: proved or not); as nanoCoP-i, its prove rules
collect the prefix equations and domains for the final unification. Both
accumulate [nanoi-core.elpi](nanoi-core.elpi). Code lines and non-blank
code characters (comments and blank lines excluded): nanoCoP-i 2.0 180 /
7,609; nanoi 402 / 12,600; nanoi-search 379 / 11,769 (of which 80 lines /
2,713 characters of pred/func signatures). Same outcomes on `testi.sh`
(46) and, with the 12-stage schedule at 10 s, on the 40-problem ILTP
sample (21 proved, same stage, except SYJ204+1.012: stage 1 for
nanoi-search, stage 12 for nanoi, whose stage-1 search takes 1.9 s CPU
of its 2.35 s, loading included). Speed (search CPU, median of 3, the 10
longest proofs, load 9): nanoi-search / nanoi geometric mean 0.99 (0.62
to 1.56, noise on the short ones; sums 5.18 s against 5.00 s): building
the certificate costs nothing measurable.

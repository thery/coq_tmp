# nano: nanoCoP 2.0 in λProlog

A classical first-order prover whose search is Otten's nanoCoP 2.0
(`nanocop20_swi.pl`): same indexed non-clausal matrix, start clauses,
lemmata, regularity, extension clauses and copies, restricted backtracking,
iterative deepening, settings (`cut`, `scut`, `conj`, `reo(N)`, `comp(N)`)
and, in [../nanobench](../nanobench), the strategy schedule of
`nanocop.sh`. Written in λProlog, run with the Elpi command line (Elpi
3.7.1, switch `native`). It returns a certificate (the derivation, the
clauses used and their variables), our addition for a later checker:
nanoCoP itself only prints a proof. Nothing checks it yet.

The design, the Prolog device → λProlog feature table, how the port was
checked against nanoCoP (identical extension traces), the certificate
format and the results are in [doc/nano.typ](doc/nano.typ)
(`typst compile doc/nano.typ`).

| file | content |
|---|---|
| [nano.elpi](nano.elpi) | the prover: rules that build a certificate |
| [nano-core.elpi](nano-core.elpi) | what nano.elpi and nano-search.elpi share: matrix, index, extension clause, deepening |
| [nano-search.elpi](nano-search.elpi), [test-search.elpi](test-search.elpi) | the search alone (proved or not), its test driver (`SEARCH=1 ./test.sh`) |
| [problems.elpi](problems.elpi) | Pelletier 1-46, 12 invalid formulas |
| [test.elpi](test.elpi), [test.sh](test.sh) | test driver |

## Running

```
./test.sh                 # every problem, 60 s each: name, verdict, seconds
./test.sh p38 x06         # some problems
TIMEOUT=600 ./test.sh p43 # another time limit
./test.sh show p18        # the certificate of p18
```

From Elpi: `accumulate nano.` then `nano F C` (nanoCoP's `prove/2`,
settings `[cut, comp 7]`) or `nano-set [reo 22, conj, cut] F C`.
Formulas: `and`, `or`, `imp`, `iff`, `neg`, `top`, `bot`, `all x\ ..`,
`ex x\ ..` over individuals of type `ind`; an atom is any other term of
type `form`.

## λProlog instead of Prolog

| nanoCoP (Prolog) | nano (λProlog) |
|---|---|
| clause variables copied with `copy_term` | a clause binds its variables; a copy is an application |
| `lit/4` facts asserted, copied at each retrieval | `pi`-closed hypothetical clauses, added with `=>`, indexed on polarity and predicate |
| path, lemmata, path indices, current copies: list arguments | hypothetical facts added with `=>` (undone on backtracking) |
| `pathlim` flag (`assert`/`retract`) | a safe (`new_safe`, `stash_in_safe`), survives backtracking |
| `unify_with_occurs_check` | Elpi's unification (occurs check; skipped with `:nooc` only in predicates that build data) |
| deterministic helpers | `func` signatures, checked by Elpi |
| `(member(cut,Set) -> ! ; true)` | a cut (restricted backtracking is a cut) |

## Results

All tests pass within 60 s except Pelletier 38, which nanoCoP 2.0 does not
prove within 60 s either (any of its settings, or its full schedule);
p43, unsolved by the earlier nano, takes 7 ms. TPTP results:
[../nanobench/README.md](../nanobench/README.md).

**Search alone.** [nano-search.elpi](nano-search.elpi) is nano without
the certificate and the step hook (answer: proved or not); both
accumulate [nano-core.elpi](nano-core.elpi). Code lines and non-blank
code characters (comments and blank lines excluded): nanoCoP 2.0 138 /
5,367; nano 273 / 8,251; nano-search 261 / 7,903 (of which 60 lines /
2,005 characters of pred/func signatures). Same outcomes on `test.sh`
(58 problems) and, with nanoCoP's schedule at 10 s, on 60 problems of the
FOF sample: 51 end with the same result at the same entry; the 9 others
differ only by the time budget of an entry (2 to 3 CPU s, loading
included) and, rerun with the setting at 60 s, give the same result in
both. Speed (search CPU, median of 3, the 10 problems of
[../nanobench/results/speed-sample.txt](../nanobench/results/speed-sample.txt)
with the most steps, load 9): nano-search / nano geometric mean 1.03
(0.87 to 1.35, within the noise), nano-search / nanoCoP 0.69: the
certificate costs nothing measurable here.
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
| [../nanobench](../nanobench) | ILTP runs with Otten's 12-stage schedule (`runi.sh`), Rocq checks (`rocqi.sh`), search fingerprint (`benchi.elpi`, `steps`) |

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

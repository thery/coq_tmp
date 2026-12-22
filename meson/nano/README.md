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

# nanobench: earlier results

Moved from README.md: the first results of nano (8c5ef39, before the
faithful port) and the step of the cleaning that replaced nanoi's own
TPTP translator.

## Results (22 December 2026, nano at 8c5ef39, term path, 10 s CPU)

Machine: 14 cores, 30 GB, shared with other jobs, `nice -n 19`. **The FOF
run had load 13 to 18 (4 jobs, next to Rocq workers and another prover
run)**; the 58 problems whose loading took more than 1 s (or never ended)
were rerun after the variable-map fix with 2 jobs, without any change of
outcome. Timing-sensitive comparisons should be redone at lower load.
Raw results: [results/fof64-sample-term.txt](results/fof64-sample-term.txt),
[results/prop-term.txt](results/prop-term.txt); the first run (ef38c01,
file path): [results/fof64-sample.txt](results/fof64-sample.txt),
[results/prop.txt](results/prop.txt).

Propositional (71 problems, 44 s wall with 4 jobs):

| status | attempted | proved | failed | timeout | proof time (sum / max) |
|---|---|---|---|---|---|
| THM | 24 | 23 | 0 | 1 | 0.09 / 0.05 |
| UNS | 37 | 29 | 0 | 8 | 7.36 / 2.81 |
| CSA | 2 | 0 | 2 | 0 | – |
| SAT | 8 | 0 | 5 | 3 | – |

Same proofs as at ef38c01 (52); 4 more SAT problems end with `failed`
instead of a timeout. The file path gives the same outcomes. No unsound
answer. Unproved valid ones: HWV003-3, MSC007-1.008, PUZ015-2.006,
PUZ016-2.005, PUZ030-2, SYN001-1.005, SYN090-1.008, SYN094-1.005 (UNS),
SYN007+1.014 (THM).

First order, fof64-sample (600 problems, 25.5 min wall with 4 jobs):

| status | attempted | proved | failed | timeout | proof time (sum / max) |
|---|---|---|---|---|---|
| THM | 493 | 48 | 0 | 445 | 60.25 / 9.26 |
| UNS | 15 | 2 | 0 | 13 | 1.54 / 1.52 |
| CAX | 15 | 1 | 0 | 14 | 0.00 / 0.00 |
| CSA | 59 | 0 | 6 | 53 | – |
| SAT | 13 | 0 | 0 | 13 | – |
| UNK | 5 | 0 | 0 | 5 | – |

Proved 51 / 600 = 8.5 %, as at ef38c01 but not the same problems:
GEO200+2 is now proved, LCL638+1.001 (proved in 9.0 s before) times out.
No proof of a CSA/SAT problem. NLP114+1 and NLP195+1 (CSA) now end with
`failed`. Problems that never reached the search: 24 at ef38c01 (plus
the 4 CSR…+6 not translated), now 6: CSR037+5, CSR061+5 and the four
CSR…+6 (hundreds of thousands of symbols, see above).

## One translator (23 December 2026)

nanoi had its own
copy of the translator (meson-nanoi, nano/benchi/tptp2elpi.ml); it is
replaced by this one with `-i`. On the 274 propositional ILTP problems the
two give byte-identical files. On the 2670 first-order ones: 857
identical files; 1095 with the same formulas and the type declarations
in another order (no Elpi code of nano or nanoi depends on that order:
no cmp_term, no sorting); 718, all with includes, with another formula:
the old copy joined the included axioms one by one into the nest of
premises, while this translator puts each included file as one
conjunct, as Otten's fof2cop does (nanocop_tptp2.pl: `F=(Fml1,F1)` with
Fml1 the whole included file). results/nanoi-fo-sample.txt was made with
this translator (`make tptp-nanoi`): on the 200-problem sample nanoi
proves 153 of the 171 Theorems (18 timeouts) and none of the 29
Non-Theorems (23 `failed`, 6 timeouts), at 10 s with the 12-stage
schedule. nanoCoP-i was not run on this sample.

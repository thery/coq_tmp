# nanobench: TPTP and ILTP runs of nano

A benchmark harness for the λProlog connection prover [../nano](../nano)
(after Otten's nanoCoP). The libraries are not in the repository.

| file | lines | content |
|---|---|---|
| [tptp2elpi.ml](tptp2elpi.ml) | 425 | translator TPTP/ILTP fof+cnf → λProlog problem (OCaml) |
| [bench.elpi](bench.elpi) | 16 | driver: runs `nano` on the translated problem |
| [select.sh](select.sh) | 55 | builds the problem lists of [lists/](lists) |
| [run.sh](run.sh) | 49 | runs a list, one line per problem |
| [summary.sh](summary.sh) | 17 | results table of a run |
| [results/](results) | | raw results (`path status result prover-s wall-s`) |

## Fetch

```
mkdir -p ~/claudeExp/tptp/{tptp-v10.0.1,iltp-fo,iltp-prop}
cd ~/claudeExp/tptp/tptp-v10.0.1 && curl -LO https://tptp.org/TPTP/Distribution/TPTP-v10.0.1.tgz && tar xzf TPTP-v10.0.1.tgz
cd ../iltp-fo   && curl -LO https://www.iltp.de/download/ILTP-v1.1.2-firstorder.tar.gz   && tar xzf ILTP-v1.1.2-firstorder.tar.gz
cd ../iltp-prop && curl -LO https://www.iltp.de/download/ILTP-v1.1.2-propositional.tar.gz && tar xzf ILTP-v1.1.2-propositional.tar.gz
```

TPTP v10.0.1 is 870 MB compressed, 9.5 GB unpacked. Nothing from the
libraries is ever run: the scripts only `grep` them and the translator
reads them.

## Translate

`tptp2elpi [-root DIR] [-noeq] FILE.p > FILE.elpi` (run.sh compiles it into
`$WORK`, by default `~/claudeExp/tptp/work`):

- `fof` and `cnf` statements and `include` (with selections); `tff`/`thf`
  are refused;
- quantifiers become HOAS binders, `![X,Y]: p(X,Y)` is
  `(all x1\ (all x2\ (t-p x1 x2)))`; cnf clauses (and the few open fof
  formulas of ILTP, GEJ056/057) are closed universally;
- the problem is `premises ⇒ conjectures`, or `¬ premises` without a
  conjecture (cnf, `negated_conjecture`); conjunctions are balanced;
- `=` is the plain predicate `tptp-eq`; when it occurs the equality axioms
  (reflexivity, symmetry, transitivity, substitutivity for each function
  and predicate) are added, as leanCoP/nanoCoP do (`-noeq`: not added);
- symbols are prefixed (`t-f`), with the arity added when a name has two
  signatures.

Example output (SYN054+1 of ILTP):

```
accumulate bench.
type t-big_p ind -> form.
...
bench-problem "SYN054+1"
  (imp (and (and (neg (ex x1\ (and (t-big_s x1) (t-big_q x1)))) ...
```

## Problem selection

`./select.sh TPTP_ROOT ILTP_FO_ROOT ILTP_PROP_ROOT` writes:

| list | problems | how |
|---|---|---|
| prop-valid | 61 (24 THM, 37 UNS) | SPC `FOF_THM_PRP`, `CNF_UNS_PRP` of TPTP v10.0.1 |
| prop-invalid | 10 (2 CSA, 8 SAT) | SPC `FOF_CSA_PRP`, `CNF_SAT_PRP` (expected: no proof) |
| fof64 | 7608 | FOF problems of TPTP v10.0.1 present in v6.4.0 (Otten's set, below) |
| fof64-sample | 600 | first 600 of fof64 by md5 of the path (fixed sample) |
| iltp-fo | 2670 | ILTP v1.1.2 first order, with intuitionistic status |
| iltp-prop | 274 | ILTP v1.1.2 propositional, with intuitionistic status |

TPTP v10.0.1 has only 71 propositional problems (SPC `_PRP`): the large
propositional families were removed from TPTP long ago.

**Otten's setup** (J. Otten, "The nanoCoP 2.0 connection provers for
classical, intuitionistic and modal logics", TABLEAUX 2021, Sect. 4): all
8044 FOF problems of TPTP v6.4.0, CPU limit 100 s (Table 2) and 10 s
(Table 3), 2.3 GHz Xeon, 32 GB, ECLiPSe Prolog 5.10. Where we differ:

- TPTP v6.4.0 is no longer distributed (tptp.org keeps only the current
  release). fof64 takes the FOF problems of v10.0.1 whose rating history
  (`% Rating` line) goes back to v6.4.0 or earlier: 7608 problems, against
  8044 (the rest were removed or renamed since); statuses are the current
  ones. Problems may also have been corrected since v6.4.0.
- A full run at 10 s is about 21 CPU hours; we run a fixed sample of 600
  (7.9 %).
- ILTP v1.1.2 first order has 2670 problem files here, Otten counts 2550
  (not checked why).

## Run

```
./run.sh LIBRARY_ROOT LIST OUT     # TIMEOUT=10 JOBS=4 by default
./summary.sh OUT
```

Each problem: translation (≤ 120 s, 8 GB), then
`nice -n 19`, `ulimit -v 8000000`, `ulimit -t TIMEOUT` (CPU seconds,
including Elpi's parsing and type checking). Result: `proved`, `failed`
(no proof up to nano's path-length limit 20; not a proof of
non-theoremhood), `timeout`, `memout`, `error`, `transl` (translation
failed). "proof time" is the prover time measured by `std.time` around
`nano`, "wall" the wall time of the whole run of the problem.

## Results (22 December 2026, nano at ef38c01, 10 s CPU)

Machine: 14 cores, 30 GB, shared with other jobs (load 6 to 12), 4 to 6
problems in parallel, `nice -n 19`.

Propositional (71 problems, 55 s wall with 4 jobs):

| status | attempted | proved | failed | timeout | proof time (sum / max) |
|---|---|---|---|---|---|
| THM | 24 | 23 | 0 | 1 | 0.05 / 0.03 |
| UNS | 37 | 29 | 0 | 8 | 12.36 / 5.34 |
| CSA | 2 | 0 | 2 | 0 | – |
| SAT | 8 | 0 | 1 | 7 | – |

No unsound answer (no proof of a CSA/SAT problem). Unproved valid ones:
HWV003-3, MSC007-1.008, PUZ015-2.006, PUZ016-2.005, PUZ030-2, SYN001-1.005,
SYN090-1.008, SYN094-1.005 (UNS), SYN007+1.014 (THM).

First order, fof64-sample (600 problems, 18.5 min wall with 6 jobs):

| status | attempted | proved | failed | timeout | transl | proof time (sum / max) |
|---|---|---|---|---|---|---|
| THM | 493 | 48 | 0 | 445 | 0 | 69.10 / 8.67 |
| UNS | 15 | 2 | 0 | 13 | 0 | 2.36 / 2.34 |
| CAX | 15 | 1 | 0 | 10 | 4 | 0.00 / 0.00 |
| CSA | 59 | 0 | 4 | 55 | 0 | – |
| SAT | 13 | 0 | 0 | 13 | 0 | – |
| UNK | 5 | 0 | 0 | 5 | 0 | – |

Proved 51 / 600 = 8.5 % (CAX = contradictory axioms, so a proof is
correct). No proof of a CSA/SAT problem. The 4 `transl` are CSR…+6, whose
axiom file (CSR002+5.ax) is 477 MB. Of the 541 timeouts, 517 are in the
search, 24 still loading the problem in Elpi. Proved by domain: SYN 17,
GEO 9, SET 6, KRS 4, and 1 or 2 each in CSR, KLE, LCL, NLP, NUM, PUZ, SEU,
SWB, SWV.

## Comparison with nanoCoP (Otten 2021, TPTP v6.4.0 FOF, 8044 problems)

| prover | limit | proved | proportion |
|---|---|---|---|
| nanoCoP 2.0, "basic" (no regularity, no lemmata) | 10 s | 1465 | 18.2 % |
| nanoCoP 2.0, strategy [] (regularity + lemmata) | 10 s | 1516 | 18.8 % |
| nanoCoP 2.0, full (strategy scheduling) | 10 s | 2079 | 25.8 % |
| nanoCoP 2.0 | 100 s | 2500 (+133 refuted) | 31.1 % |
| nanoCoP 1.0 | 100 s | 2055 (+133 refuted) | 25.5 % |
| **nano (ef38c01), sample of 600** | 10 s | 51 | **8.5 %** (± about 2.2 % at 95 %) |

nano has regularity but no lemmata, no restricted backtracking and no
strategies, so the closest column is nanoCoP's "basic"/[] at 10 s: nano
proves about half as many problems. Not comparable as measured: different
TPTP release (7608 of the 8044 problems, maybe corrected since), a sample
instead of the whole set, a shared machine with `nice -n 19` and several
jobs in parallel against a dedicated 2.3 GHz Xeon, Elpi against ECLiPSe
Prolog 5.10, and our time limit includes Elpi's loading of the problem.
Running nanoCoP itself on the same sample and machine would remove all of
these differences; not done here.

## ILTP (for intuitionistic runs later)

lists/iltp-fo.list and lists/iltp-prop.list give each problem with its
intuitionistic status (Theorem, Non-Theorem, Open, Unsolved, `-negated`
when ILTP states it for the negated problem). All 2670 + 274 files
translate. Otten 2021 (Table 4): nanoCoP-i 2.0 proves 839 of the 2550
first-order problems at 100 s, ileanCoP 1.2 782.

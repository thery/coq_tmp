# nanobench: TPTP and ILTP runs of nano and nanoi

A benchmark harness for the λProlog connection provers of [../nano](../nano):
nano (Otten's nanoCoP 2.0 in λProlog), with nanoCoP's strategy schedule,
and nanoi (nanoCoP-i 2.0), with nanoCoP-i's 12-stage schedule. The
libraries are not in the repository.

| file | lines | content |
|---|---|---|
| [tptp.ml](tptp.ml) | 434 | TPTP/ILTP fof+cnf parser, nanoCoP's formula and equality axioms (OCaml) |
| [nanorun.ml](nanorun.ml) | 113 | runs `nano` with one setting on a problem given to Elpi as a term (OCaml, Elpi API) |
| [tptp2elpi.ml](tptp2elpi.ml) | 84 | translator TPTP/ILTP → λProlog problem file (OCaml); `-i`: input of nanoCoP-i, for nanoi |
| [bench.elpi](bench.elpi), [bench-search.elpi](bench-search.elpi), [bench-driver.elpi](bench-driver.elpi) | 16, 7, 15 | drivers of nano and nano-search (`nanorun -search`): run with a setting on the problem; what they share |
| [select.sh](select.sh) | 55 | builds the problem lists of [lists/](lists) |
| [run.sh](run.sh) | 129 | runs a list with nanoCoP's strategy schedule (or one setting), one line per problem |
| [summary.sh](summary.sh) | 17 | results table of a run |
| [lib.sh](lib.sh) | 28 | what the scripts share (sourced): the opam switch, the translator built in WORK, a problem translated for a driver, time and memory of a run, Print Assumptions read from a Rocq log |
| [benchi.elpi](benchi.elpi), [benchi-search.elpi](benchi-search.elpi), [benchi-driver.elpi](benchi-driver.elpi) | 29, 8, 41 | drivers of nanoi and nanoi-search: a stage of the schedule (shared), `steps` fingerprint, `rocq` certificate (nanoi only) |
| [runi.sh](runi.sh) | 63 | runs nanoi on a list with nanoCoP-i's 12-stage schedule (same columns as run.sh, last: the stage) |
| [rocqi.sh](rocqi.sh) | 33 | proves with Rocq (icheckp + fmp_complete, lemma by `nanoi_propp_sound`, no axiom) the propositional problems proved in a runi.sh result file, from their certificates; last column: `closed` or `axioms:NAMES` (Print Assumptions of the lemma) |
| [rocqfo.sh](rocqfo.sh), [rocqfo.elpi](rocqfo.elpi) | 42, 114 | states each problem proved in a runi.sh result file as a Rocq lemma (one type `T`, the symbols as section variables) and proves it with the tactic `nanoi stage "S"`, S its stage (first order: proof term rebuilt, no axiom), or with `TACTIC=nanoi_kripke` the tactic `nanoi_kripke stage "S"` (../MesonNanoIKripke.v: certificate checked by `ficheck`, axiom `classic`; `make tptp-kripke`); one line `path ok|FAIL|none secs MB closed|axioms:NAMES cause` (Print Assumptions of the lemma) |
| [rocqfi.sh](rocqfi.sh), [benchfi.elpi](benchfi.elpi) | 35, 18 | checks with Rocq (`ficheck`, ../MesonFICheck.v, sound with the axiom `classic`) the first-order certificates of the problems proved in a runi.sh result file, translated by ../nano/toficheck.elpi; one line `path ok|FAIL|none|nocert conversion secs MB rocq secs MB` |
| [tracei.sh](tracei.sh), [tracei.elpi](tracei.elpi) | 51, 29 | compares nanoi and nanoCoP-i line by line on one stage of a problem (traced nanoCoP-i: [results/nanocopi-trace.diff](results/nanocopi-trace.diff), on the step-limited copy) |
| [tracei-tests.sh](tracei-tests.sh), [trace-tests/](trace-tests) | 19 | tracei.sh on 8 random propositional problems where nanoCoP-i reads its `_:_` MI entry (generator trace-tests/genp.pl, reporting copy: [results/nanocopi-junk.diff](results/nanocopi-junk.diff)) |
| [with-tptp.sh](with-tptp.sh) | 41 | runs a command on problems extracted from a TPTP/ILTP archive (make tptp-check, tptp-nanoi) |
| [results/](results) | | raw results (`path status result prover-s wall-s [entry steps]`; steps-*, speed-*: comparison with nanoCoP) |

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

The library need not stay unpacked: [with-tptp.sh](with-tptp.sh) `ARCHIVE
LIST TMPBASE PROGRAM ARGS...` extracts from the archive only the problems
of LIST (first column) and the axiom files they include (read from the
extracted files, until no new one appears), into a temporary directory
(`mktemp -d` under TMPBASE), runs `PROGRAM ROOT ARGS...` with ROOT that
library root, and removes the directory at the end, also on failure or
interruption. Two targets of [../Makefile](../Makefile) use it (temporary
directory under `meson/_tptp/`):

- `make tptp-check`: Rocq (fcheck) checks the certificates of the
  problems nano proves in `FCHECK_RESULTS` (default
  results/fof64-sample-sched.txt: the 140 of ../FO-CHECK.md), with
  ../nanocheck/rocq.sh; archive `TPTP_TGZ` (default
  `~/claudeExp/tptp/tptp-v10.0.1/TPTP-v10.0.1.tgz`); one line per problem
  in `FCHECK_OUT` (default ../nanocheck/tptp-check.txt).
- `make tptp-nanoi`: nanoi with runi.sh on `NANOI_LIST` (default
  lists/iltp-fo-sample.list), archive `ILTP_FO_TGZ` (default
  `~/claudeExp/tptp/iltp-fo/ILTP-v1.1.2-firstorder.tar.gz`); results in
  `NANOI_OUT` (default results/nanoi-fo-sample.txt).
- `make tptp-ficheck`: Rocq (ficheck, ../MesonFICheck.v) checks the
  first-order certificates of the problems nanoi proves in `NANOI_OUT`,
  with rocqfi.sh (driver benchfi.elpi, translation
  ../nano/toficheck.elpi); one line per problem in `FICHECK_OUT`
  (default results/nanoi-fo-ficheck.txt).

## From TPTP to nano

tptp.ml reads a problem (both paths below share it):

- `fof` and `cnf` statements and `include` (with selections); `tff`/`thf`
  are refused;
- quantifiers become HOAS binders, `![X,Y]: p(X,Y)` is
  `(all x1\ (all x2\ (t-p x1 x2)))`; cnf clauses (and the few open fof
  formulas of ILTP, GEJ056/057) are closed universally;
- the problem is the formula nanoCoP 2.0 proves (`nanocop_tptp2.pl`,
  `nanocop_main.pl`): `premises ⇒ first conjecture`, or `¬ premises`
  without a conjecture (cnf, `negated_conjecture`); premises in file
  order, an included file as one premise, `&` and `|` nested to the right
  as Prolog's `xfy` operators;
- `=` is the plain predicate `tptp-eq`; when it occurs nanoCoP's equality
  axioms (`leancop_equal`: reflexivity, symmetry, transitivity, then the
  substitution axioms of the predicates and of the functions, in its
  order and shape) are added as `(axioms ∧ premises) ⇒ conjecture`
  (`-noeq`: not added);
- symbols are prefixed (`t-f`), with the arity added when a name has two
  signatures.

**As a term** (default): `nanorun [-root DIR] [-noeq] [-set SETTINGS] [-search] -I . FILE.p` prints the `RESULT` line of bench.elpi for one
setting (Elpi syntax, default `"cut, comp 7"`). Elpi parses, compiles and type
checks only bench.elpi and the nano files it accumulates; the problem never goes through
Elpi's parser or compiler. nanorun declares each symbol of the problem as
a global constant (`RawData.Constants.declare_global_symbol`, before
`Setup.init`) and registers a builtin `tptp-problem o:string, o:form`; the
query is `tptp-problem Name F, run-problem Name [SETTINGS] F`. The builtin builds
`F` with the raw-term API: the connectives are the program's constants
(`RawQuery.global_name_to_constant`), `all`/`ex` are applied to `mkLam`,
and a bound variable is `mkBound d`, d its de Bruijn *level* (the number
of binders above it). The term is not type checked.
`-max-steps N` bounds the search in extension steps: at step N + 1 it
stops and prints `BUDGET N` (a bound that does not depend on the machine,
unlike a time limit).

**As a file** (the first version): `tptp2elpi [-root DIR] [-noeq] FILE.p >
FILE.elpi`, then `elpi -I . -exec run FILE.elpi` (settings
`[cut, comp 7]`). Example
output (SYN054+1 of ILTP):

```
accumulate bench.
symb t-big_p : ind -> form.
...
bench-problem "SYN054+1"
  (imp (and (and (neg (ex x1\ (and (t-big_s x1) (t-big_q x1)))) ...
```

Both paths gave the same outcome on the 71 propositional problems and on
75 FOF problems of the sample (all those proved or failed before, 20
timeouts), at 8c5ef39.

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
./run.sh LIBRARY_ROOT LIST OUT     # MODE=term TIMEOUT=10 JOBS=4 by default
./summary.sh OUT
```

`MODE=term` (default) runs **nanoCoP's strategy schedule**
(`nanocop.sh`): 20 settings one after the other, each in its own
nanorun process with `ulimit -t` = share × TIMEOUT / 111 + 1 CPU seconds
(loading included, as nanoCoP reloads the problem for each setting); a
proof ends the run, so does a failure of a complete setting (`cut,comp
7` and the final `[]`); the whole run is cut at TIMEOUT + 15 s wall, as
by our runner of nanoCoP (~/claudeExp/nanocop-run). `SET="noeq,scut"`
runs one setting for TIMEOUT CPU seconds instead. `MODE=file` runs
tptp2elpi (≤ 120 s, 8 GB) then elpi with `[cut, comp 7]`. Each process:
`nice -n 19`, `ulimit -v MEM`. Result: `proved`, `failed` (a
complete search ended without proof: nanoCoP's "Non-Theorem"),
`timeout`, `memout`, `error`, `transl` (translation failed, file mode);
then the schedule entry that ended the run and its number of extension
steps (nanorun counts the calls of nano's `extended` hook; it also prints the CPU time of the search). `MEM`
sets the memory limit in KB (default 8000000). "proof time"
is the prover time of the setting that proved it (`std.time` around
`nano-set`), "wall" the wall time of the whole run of the problem.

## Loading time: file against term

Time to the start of the search, wall seconds, one problem at a time,
`nice -n 19`, load 4 to 5 on 14 cores (rows marked * at load 13 to 18,
before the lexer and variable-map fixes for the term path). File: tptp2elpi
then Elpi (parse, compile, type check); term: nanorun (TPTP parsing, then
building the term). Memory: maximum resident size of the Elpi process
(file) or of nanorun (term).

| problem | λProlog file | file: tptp2elpi + elpi | file: elpi memory | term | term memory |
|---|---|---|---|---|---|
| LAT285+4 | 13 MB | 3.5 + 16.1 = 19.6 | 849 MB | 4.1 | 136 MB |
| SEU420+4 | 37 MB | 9.5 + 33.0 = 42.5 | 2.1 GB | 7.3 | 353 MB |
| CAT032+4 * | 12 MB | 4.6 + 17.0 = 21.6 | 762 MB | 3.6 | 135 MB |
| GRP648+4 * | 16 MB | 4.3 + 18.5 = 22.8 | 982 MB | 4.7 | 172 MB |
| TOP023+4 * | 15 MB | 4.8 + 18.3 = 23.1 | 913 MB | 4.5 | 148 MB |
| HWV124+1 * | 29 MB | 9.2 + 54.9 = 64.1 | 2.2 GB | 9.6 | 531 MB |
| CSR037+5 * | 90 MB | 26.8 + 136.8 = 163.6 | 4.3 GB | 29.5 | 1.3 GB |

The term path is 4 to 6 times faster and takes 3 to 6 times less memory.
What is left is OCaml's reading of the TPTP files (2 to 13 s) and, for
problems with very many symbols, their declaration as Elpi constants:
CSR037+5 has 358,719 symbols, `declare_global_symbol` takes about 10 s
for them. SEU420+4 is large for a plain reason: 901 included axiom files
(33 MB, 71,062 formulas, none included twice) and 13,354 symbols, whose
equality axioms add 2.7 MB; the translator does not duplicate anything.
The translator was quadratic in the number of variables bound together
(HWV066+1 binds 2,843 variables in one formula: 8.5 s to load, now 0.4 s);
fixed with maps, same output.

On these problems nano's own preprocessing (`deltas`, the matrix, the
literal index) then takes several seconds: on GRP648+4 `deltas` alone
takes 7.3 s in both paths. So most stay timeouts at 10 s.

## The faithful port against nanoCoP 2.0 (22-23 December 2026, 7f44dcc)

nano now runs nanoCoP 2.0's search and strategy schedule
(../nano/doc/nano.typ). Runs with the schedule, TIMEOUT=10, one job,
`MEM=4000000`, `nice -n 19`, machine shared (load 3 to 7 on 14 cores;
the last 106 problems of the list, first run under a load of 11 to 19,
were rerun at load 3.5 to 8 with the same settings at 1b3d4fc: same
outcomes, entries and step counts, the 33 proofs in 3.2 s of prover
time instead of 6.4 s);
nanoCoP 2.0 full mode at 10 s from ~/claudeExp/nanocop-run (same
problems, same limit; its wall times include 1 s of polling).

| set | nanoCoP 2.0 | nano | both | only nanoCoP | only nano |
|---|---|---|---|---|---|
| FOF sample (600) | 135 | 140 | 134 | 1 (KLE148+1) | 6 |
| propositional valid (61) | 57 | 58 | 57 | 0 | 1 (PUZ016-2.005) |

nano only, FOF: CSR050+2, CSR056+2, KRS155+1, SCT171+6, SEU224+1,
SEU292+1. Earlier nano (8c5ef39) proved 51 of the 600 and 52 of the 61.
Of the 84 problems nanoCoP proved and nano at 8c5ef39 did not
([lists/nanocop-only.list](lists/nanocop-only.list)), nano now proves
82; COM007+1 and KLE148+1 time out (in the 600 run COM007+1 is proved:
its proving entry has 2 CPU seconds and needs about that). One problem,
SEU448+4, was cut by a suspension of the machine's session and rerun
(timeout both times). Raw results:
[results/fof64-sample-sched.txt](results/fof64-sample-sched.txt),
[results/nanocop-only-sched.txt](results/nanocop-only-sched.txt),
[results/prop-sched.txt](results/prop-sched.txt) (last column: the
extension steps of the proving entry).

*Extension steps.* nanorun counts nano's extensions; an instrumented copy
of nanoCoP 2.0 (not committed, ~/claudeExp/nanocop-run/steps) counts its
`prove_ec` successes and the CPU time of `prove2`. Each of the 134
problems both prove in the 600 sample was run by both with the setting
of nano's proving entry (60 s CPU, one job, load 6 to 10): **all 134
give the same count** (from 1 to 37,247 steps; 104 with entry 1, the
others with entries 2 to 12). Raw:
[results/steps-fof64-sample.txt](results/steps-fof64-sample.txt). An
earlier partial run had found one difference, GRP644+1 (entry 1, nanoCoP
1,776, nano 1,772): a detail of nanoCoP's extension clause that nano now
copies (../nano/doc/nano.typ, "How the port was checked"). The 600 run
itself was run before that change; its step column differs from
nanoCoP's on two problems, GRP644+1 and SEU341+1 (1,661 against
1,663), both fixed by it.

*Speed.* The 20 of these problems with the most steps (5,106 to 37,247),
same setting, CPU time of the search only (nanoCoP: `prove2`, i.e.
matrix, `assert` of the literals and search, SWI-Prolog 9.2.9; nano:
from the problem handed to Elpi to the proof, i.e. matrix, index and
search), median of 3 runs, `nice -n 19`, load 8 to 10: nano / nanoCoP
has median 0.74 and geometric mean 0.76 (from 0.34 to 1.54); sums of
the medians 17.1 s (nano) and 22.9 s (nanoCoP). So nano's search is
about as fast as nanoCoP's under SWI-Prolog, somewhat faster on these.
The loading (TPTP reading, equality axioms) is not counted on either
side. Raw: [results/speed-sample.txt](results/speed-sample.txt).

The schedule runs used 7f44dcc (the last 106 FOF problems: 1b3d4fc,
which only makes the bound check cheaper: same steps). The step and
speed comparison used the version with the change above.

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

## Comparison with nanoCoP

**Same sample, same machine** (nanoCoP 2.0 with ECLiPSe, full mode =
Otten's strategy schedule, 10 s; runs in ~/claudeExp/nanocop-run, same
load conditions):

| | nano (8c5ef39) | nanoCoP 2.0 full |
|---|---|---|
| FOF sample, proved | 51 (48 THM, 2 UNS, 1 CAX) | 135 (129 THM, 3 UNS, 3 CAX) |
| FOF sample, `failed` | 6 CSA | 7 CSA, 4 SAT, 1 THM (SYO561+1) |
| propositional, proved (of 61 valid) | 52 | 57 (23 THM, 34 UNS) |
| propositional, plain mode | | 54 (23 THM, 31 UNS) |

Every problem nano proves in the FOF sample, nanoCoP proves too: nano
proves 38 % of nanoCoP's count. nanoCoP's `failed` means "Non-Theorem"
(its complete search ended); on SYO561+1, a THM, this was not looked
into. nanoCoP's plain mode was not run on the FOF sample.

**Otten 2021** (TPTP v6.4.0 FOF, 8044 problems):

| prover | limit | proved | proportion |
|---|---|---|---|
| nanoCoP 2.0, "basic" (no regularity, no lemmata) | 10 s | 1465 | 18.2 % |
| nanoCoP 2.0, strategy [] (regularity + lemmata) | 10 s | 1516 | 18.8 % |
| nanoCoP 2.0, full (strategy scheduling) | 10 s | 2079 | 25.8 % |
| nanoCoP 2.0 | 100 s | 2500 (+133 refuted) | 31.1 % |
| nanoCoP 1.0 | 100 s | 2055 (+133 refuted) | 25.5 % |
| nano (8c5ef39), sample of 600 | 10 s | 51 | 8.5 % (± about 2.2 % at 95 %) |
| **nano (faithful port), sample of 600** | 10 s | 140 | **23.3 %** (± about 3.4 % at 95 %) |

nano at 8c5ef39 had regularity but no lemmata, no restricted
backtracking and no strategies; the faithful port has all of them and
nanoCoP's schedule, so its row compares with nanoCoP's "full" row. Not
comparable as measured: different
TPTP release (7608 of the 8044 problems, maybe corrected since), a sample
instead of the whole set, a shared machine with `nice -n 19` and several
jobs in parallel against a dedicated 2.3 GHz Xeon, Elpi against ECLiPSe
Prolog 5.10, and our time limit includes the loading of the problem. The
same-sample runs remove these differences: on the 600, nanoCoP 2.0
(full) proves 135 (22.5 %; 25.8 % of the whole set in Otten's Table 3),
the faithful nano 140 and nano at 8c5ef39 51.

## ILTP (nanoi)

lists/iltp-fo.list and lists/iltp-prop.list give each problem with its
intuitionistic status (Theorem, Non-Theorem, Open, Unsolved, `-negated`
when ILTP states it for the negated problem). All 2670 + 274 files
translate. Otten 2021 (Table 4): nanoCoP-i 2.0 proves 839 of the 2550
first-order problems at 100 s, ileanCoP 1.2 782.

nanoi runs: `runi.sh` (results: results/nanoi-*.txt; lists/iltp-fo-sample.list,
the 200-problem sample; results/nanoi-prop.txt, 42 of the 128
propositional Theorems, is from the first version of nanoi, before the
faithful port, and was not redone); the design and results are in
[../nano/doc/nanoi.typ](../nano/doc/nanoi.typ).

**One translator** (step 2 of the cleaning, 23 December 2026). nanoi had its own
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

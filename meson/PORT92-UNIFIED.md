# The unified meson line on Rocq 9.2 and Elpi 4 (branch meson92-unified)

Branch `meson92-unified`, from `meson-elpiclean` (7b07827c: the merged
line of UNIFY.md with the Elpi cleaning of nano/CLEAN.md). Target: switch
`rocq92-tofix` (OPAMROOT `~/opam-rocq.9.1.0`): Rocq 9.2.1 with the
evarconv timeout fix, rocq-elpi 3.7.0 on Elpi 4.1.1, mathcomp 2.6, stdlib
9.2. Baseline: switch `native`, Rocq 9.1.1, rocq-elpi 3.4.0 on Elpi 3.7.1,
mathcomp 2.5 (the numbers of UNIFY.md and CLEAN.md, and runs of
`meson-elpiclean` itself, exported with `git archive` and built on
`native`).

After this branch the line needs Elpi 4 (Elpi 3.7.1, hence Rocq 9.1.1 with
rocq-elpi 3.4.0, does not read `data`/`symb`).

## 1. Rocq 9.2 / mathcomp 2.6

Both `meson/` (38 files) and `epistemic-logic/` (16 files) build with
`make`; no `Admitted`. One file needed changes, MesonFCheck.v, two proofs
whose `rewrite` side goals come in another order with 9.2 / mathcomp 2.6
("Cannot apply lemma leq_addl", line 371, then a second one in
`onF_ext`). Both proofs no longer depend on that order:

- `geval_local`: the two closing `exact: leq_addl` / `exact: leq_addr`
  became `?leq_addr ?leq_addl` in the final `rewrite`;
- `onF_ext`: the side condition of `IH` is proved first (`have Hx`), then
  one `rewrite IH // ...` closes the goal.

Warnings only otherwise (deprecated `Notation` for abbreviations in 9.2,
`all_boot` renamed `boot` in mathcomp 2.6, `big_AC_mk_monoid` deprecated,
the Elpi flexible-clause and linear-variable warnings already there on
9.1.1).

## 2. Elpi 4 syntax

All the Elpi code of meson/ (epistemic-logic/ has none): nano/, nanobench/,
nanocheck/ (24 `.elpi` files), the Rocq-Elpi programs of MesonReify.v,
Meson.v, MesonFO.v, MesonNano.v, IMeson.v, IMesonConn.v, tests/NonClausal.v,
bench/MesonInfo.v, MesonFOInfo.v, MesonWhy.v, TermSize.v, Level2Inst.v,
and the scan scripts bench/BootScan.v, bench/boot/{BootCov,Pass2,Shape}.v,
bench/steps/Classify.v (not in _RocqProject); also the Elpi text inside
nanobench/nanorun.ml and nanobench/tptp2elpi.ml. Rules: those of
~/claudeExp/harrison-elpi-clean/ELPI4.md.

| change | count |
|---|---|
| `kind t type` → `data t` (`data t A` for a parameter) | 82 |
| `type c T` → `symb c : T` | 225 declarations (+ the generated `symb` of tptp2elpi) |
| signatures without `i:`/`o:` (`pred p A -> B`) | 352 predicates |
| of which, an output before an input: arguments reordered, heads and calls too | 13 |
| `prop` → `(pred)` in declarations (68), and `(A -> prop)` → `(pred A)` with the modes of its use (8) | 76 |
| `=>` → `==>` (R1: the implication is the last goal or in parentheses) | 23 (+1 in nanorun.ml) |
| `(A :- !) => G` → `A =!=> G` (R2) | 2 (MesonFO.v `def-close`, `split-replace`) |

The 13 reordered predicates (outputs moved after the inputs, the order of
the outputs kept): `with-tags Args P Rest` (MesonReify.v, its 6 callers),
`reify B T A0 F A` (MesonReify.v; also BootScan.v's own `reify`),
IMesonConn.v's `member L X`, `prove`, `prove-k`, `prove-lit`
(`... Q0 C Q`), `prove-all` (`... Es Q0 Cs Q`), `isibs` (`... Y Q0 Es Q`),
`cover` (`G Gs I Es1 Q0 Es Q`), MesonNano.v's `rf A S0 F S`, `rts`, `rt`.
Modes are unchanged, so is the clause order; the first argument (Elpi's
default index) changes only for `member`, whose two clauses it does not
tell apart either way.

The two workarounds of CLEAN.md for Elpi 3.7.1:

- nanoi `search`: back to `path-limit {nat N} ==> G` (the spilled `nat`
  inside the hypothesis), same results (below).
- benchi `steps`: kept as a chain `H1 ==> H2 ==> G`. The list form
  `[(pi .. close .. :- ..), (pi .. within .. :- ..)] ==> G` is refused by
  Elpi 4.1.1's determinacy check: "DetCheck: Invalid determinacy of output
  term pi B: nat \ ...". A comment in benchi.elpi says so.

elpi-erase (branch elpi-erase, 4bdde794, binary built there, copied, not
rebuilt) reads the new syntax: `data cert.`, `typeabbrev stat (pred).` and
`symb extended : stat.` mark the erasable types as before, and `make
search` regenerates nano/nano-search.elpi (only a comment changed: the
`=>` of nano.elpi's header is `==>` now). nanoi is still refused, for the
reason of CLEAN.md.

nanobench/nanorun.ml (the OCaml driver of `run.sh`, term mode) did not
compile against Elpi 4.1.1's API: the parser and the compiler now return
their errors, and `Conversion.t` has a field `constants`. Ported (the
errors are printed and the run stops). The test scripts (nano/test.sh,
testi.sh, nanobench/run.sh, runi.sh, rocqi.sh, nanocheck/test.sh, rocq.sh)
take the switch `SWITCH`, default `rocq92-tofix`.

## 2b. Self-contained Elpi files

Each standalone `.elpi` file now accumulates what it uses, so `elpi
FILE.elpi` loads it alone (and the LSP server can open it): checked for
all 24 files (each loads with no error from another directory).
Accumulations across directories use a relative path, resolved from the
accumulating file (`accumulate "../nano/nano".` in nanobench/bench.elpi,
bench-search, benchi (`../nano/toicheck`), benchi-search, nanocheck/
tofcheck, pelletier, test); nano/problems.elpi accumulates nano-core and
problems-i.elpi nanoi-core (they declare formulas of those types). A file
accumulated twice is loaded once (checked). So:

- nanobench/run.sh, runi.sh, rocqi.sh and the term-mode driver nanorun
  pass only `-I .` (for the generated problem files, which accumulate
  `bench` or `benchi`), no longer `-I ../nano`;
- nanocheck/test.sh and rocq.sh no longer take `NANO` nor pass `-I`
  (`elpi -exec rocq-goals pelletier.elpi` alone writes
  tests/NanoPelletier.v).

The Rocq-Elpi side is unchanged: MesonNano.v loads nano with `From Meson
Extra Dependency "nanocheck/nano-rocq.elpi"` and `Elpi Accumulate File`,
one file that the Makefile concatenates from nano-core, nano and tofcheck
without their `accumulate` lines (rocq-elpi does not follow `accumulate`
inside an accumulated file). The other Rocq-Elpi programs are inline
(`lp:{{ }}`) and share code through `Elpi Db`, as before.

Outputs after this step: the same as before it (table below, rows nano,
nanoi, nanocheck, Pelletier, samples).

## 3. TPTP and ILTP checks from the archives

`nanobench/with-tptp.sh ARCHIVE LIST TMPBASE PROGRAM ARGS` extracts only
the problems of LIST and the axiom files they include (read from the
extracted files until no new one appears) into `mktemp -d` under TMPBASE,
runs `PROGRAM ROOT ARGS`, and removes the directory at the end, also on
failure or interruption (checked: a run stopped by a signal left nothing).
Make targets: `make tptp-check` (the 140 fcheck proofs of FO-CHECK.md, from
TPTP-v10.0.1.tgz) and `make tptp-nanoi` (nanoi on the 200-problem
first-order ILTP sample, from ILTP-v1.1.2-firstorder.tar.gz); documented
in nanobench/README.md. Extraction of 600 problems and their includes
from the 870 MB TPTP archive: about 3 min (two passes over the archive).
nanocheck/rocq.sh now builds the translator at every run: it used to keep
a binary found in WORK, which could be one of an older translator.

## 4. Tests: 9.1.1 / Elpi 3.7.1 against 9.2 / Elpi 4.1.1

Every run: `nice -n 19`, `ulimit -v 4000000`, pinned; cores 0-3 until a
metis benchmark took them (from about 18:05), then cores 4-7 (timing
comparisons only between runs on the same cores). Load 3 to 8.

"9.1.1" is the number of UNIFY.md / CLEAN.md, or (marked *) a run of
`meson-elpiclean` on the switch `native` in this session on the same
cores. "9.2" is this branch on `rocq92-tofix`.

| check | 9.1.1 | 9.2 / Elpi 4 | |
|---|---|---|---|
| build meson/, epistemic-logic/ | exit 0 | exit 0 (2 proofs changed, §1) | |
| tests/Step0, Int, NonClausal, IConn, IntConn, IConnProp, FCheck, Nano, NanoPelletier | outputs* | identical outputs (times aside) | |
| `Print Assumptions` of the 12 main theorems | 9 closed, 3 `classic`* | identical | |
| epistemic-logic, `Print Assumptions` of its 525 lemmas | all closed | all closed | |
| `Admitted` | none | none | |
| BENCH level 1 (`TACTICS=meson RUNS=3`) | 82/82* | 82/82; same certificate and term sizes, same axioms (29 none, 53 `classic`) per problem | |
| BENCH2 (`JOBS=1 RUNS=1 FIRSTORDER=0`, 392, 5 s) | 258 (UNIFY: val1 counted, as in its line) | 259: the 258 + fingraph.root_connect (3.58 s) | near the limit: rerun alone, 3 times each on cores 4-7: 2 of 3 succeed on both 9.1.1* (4.05, 4.06 s) and 9.2 (4.37, 4.44 s); not a real gain |
| BENCH2 Qed replays | (36 fintype lost to a replay timeout in UNIFY's run) | all 258 named problems replayed with `Qed` | |
| boot sample (`rerun.sh`, 164, 5 s) | 164/164 | 164/164, same status per lemma (41 alone, 5 l1, 118 lemmas); axioms 96 none, 68 `classic` | |
| ILTP imeson (274, `T=3 JOBS=1`) | 72 ok, 77 budget, 78 timeout, 47 fail* (UNIFY: 72, 76, 79, 47) | 72 ok, 79 budget, 76 timeout, 47 fail | the same 72 ok and 47 fail; 2 problems budget/timeout at 2.9-3.0 s: rerun alone twice, budget on both versions (one 9.1.1 run: timeout at 3.0 s) |
| ILTP imeson_conn (274) | 31 ok, 6 budget, 228 timeout, 9 fail* (UNIFY: 32, 9, 224, 9) | 31 ok, 5 budget, 229 timeout, 9 fail | same ok and fail; 1 budget/timeout at 2.95-3.08 s, budget twice on both when rerun alone |
| nano, 58 problems (test.sh) | 57 ok, p38 timeout* | identical verdicts; certificates identical (md5 of the 45 printed) | * here: the code of meson-elpiclean run by Elpi 4.1.1 (CLEAN.md: the same outputs as with 3.7.1) |
| nano-search (SEARCH=1) | 57 ok, p38 timeout* | identical | |
| nanoi, 46 (testi.sh), nanoi-search | 46 ok* | identical, certificates identical | |
| tunify-test | 10 ok* | identical | |
| icheck-test (Rocq file, 18) | text* | identical text | |
| nanocheck/test.sh (45 fcheck examples) | text*, all accepted | identical text, Rocq 9.2: all accepted | |
| pelletier.elpi (tests/NanoPelletier.v text) | text* | identical | |
| Elpi warnings of the top files | 7 kinds as CLEAN.md* | the same warnings | |
| sample ILTP FO, nano `SET="cut,comp 7"`, 10 s, first 30 Theorems | 28 proved, 39,038 extension steps; 28 fcheck accepted | 28 proved, 39,038 steps; 28 accepted (Rocq 9.2) | from the ILTP archive (with-tptp.sh) |
| sample ILTP prop, nanoi `runi.sh`, 21 problems | 21 proved (SYJ204+1.012 at stage 12); 21/21 icheck | the same; 21/21 accepted | from the archive |
| TPTP fcheck, 140 proofs of FO-CHECK.md (`make tptp-check`) | 140/140 | 140/140 (nanocheck/tptp-check.txt) | TPTP v10.0.1 archive, extraction removed at the end |
| nanoi FO sample, 200 (`make tptp-nanoi`) | 108 proved (results file of meson-nanoi: older translator and nanoi) | 149 proved, 23 failed, 28 timeout | see below |

nanoi's 200-problem sample: the 50 problems whose status differs from
the old results file were rerun alone (JOBS=1, cores 8-11) with
`meson-elpiclean` on Elpi 3.7.1* and with this branch on Elpi 4.1.1, both
with the shared translator: the same status for all 50 (44 proved, 3
failed, 3 timeouts; times within 2 %). So the difference from 108 comes
from what changed before this branch (the shared translator, which reads
includes as Otten does, and the nanoi changes since meson-nanoi), not
from Rocq 9.2 or Elpi 4; which of the two it is was not separated. 3
problems proved in the old file time out now (AGT002+2, ALG199+1,
ALG200+1, all with includes).

*Correction and fix (branch nanoi-regress).* Only AGT002+2 has includes;
ALG199+1 and ALG200+1 have none. The old file was made at 3afe5ae6 by the
first nanoi (eager prefix equations, one 10 s run), not by the faithful
port of nanoCoP-i. Neither the translator nor the port is the cause: the old
nanoi proves all three with the new translator (5.5 s each), the new
nanoi times out with the old one; the loss appears at d26c4a55 (the
faithful rewrite). Cause: `with-index` called `std.findall (leaf-of Cs _ _)`,
which copies the whole matrix `Cs` once per literal (24 s on ALG200+1,
1428 literals), so the 1-2 s stages never reached the search. Fixed
(b0f2a28e): same steps (equal to nanoCoP-i's counts where measured), same
certificates on the 46 tests. Rerun of the 200 (`runi.sh`, 2 jobs on cores
12-13, load 5-9): 153 proved (was 149): AGT002+2 and ALG200+1 back, plus
AGT004+2, AGT015+1, AGT017+1, NUM297+1, NUM299+1, NUM315+1; 4 lost
(GEJ010+1, GEJ019+2, SET008+3, SET629+3), which need 0.9-2.3 s of CPU at a
stage of 1-2 s with the same steps and times before and after the fix
(load noise). ALG199+1 still times out: its stages 2-4 need 1.07-1.46 s
for a 1 s limit (nanoCoP-i: 0.37-0.44 s, same steps).

Times: BENCH level 1 run on cores 0-3 just after each other gave 9.70 s
(9.1.1) and 5.48 s (9.2) for the attempts in all, the reverse of
RESULTS92.md's 1.24 times slower on 9.2; the load moved between 3 and 8
during these runs and a metis benchmark took cores 0-3 from 18:05, so no
speed comparison is claimed here.

## What Rocq checks, what it does not

Rocq checks: the soundness theorems (`meson_dec`, `meson_sound`,
`imeson_sound`, `nmeson_sound_dec`, `nmeson_dec`, `icheck_sound`,
`prv_sound`, `fmp_complete`, `icheck_fsem`, `iconn_sound`, `fcheck_sound`,
`nanof_sound`) and the epistemic-logic development, on 9.2; every proof a
tactic produced in the tests and benches above (the certificate is checked
by `vm_compute`, and again by the kernel at `Qed` for the replayed ones);
the fcheck files of nano's certificates and the icheck files of nanoi's
propositional certificates. nanoi's first-order certificates are not
checked (no checker).

Rocq does not check: the Elpi searches (meson.db, imeson, imeson_conn,
nano, nanoi, the translations tofcheck.elpi and toicheck.elpi): a wrong
search only fails or gives a certificate that Rocq rejects. Nor does it
check that the formula the TPTP translator (nanobench/tptp.ml) gives is
the TPTP problem: on TPTP, Rocq checks a proof of that formula. That the
Elpi 4 conversion changed nothing is shown by tests, not proved: identical
verdicts, certificates, Rocq files and per-problem bench results on the
problems above. Bench counts near a time limit depend on the load.

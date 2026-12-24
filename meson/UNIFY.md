# One meson line (branch meson-unified)

Step 1 of the cleaning: the meson-family branches merged into one line,
so that the core files (MesonCore.v, MesonReify.v, Meson.v, MesonFO.v)
exist once, with every fix. Base: meson-boostfix (3ba43a78). Each
branch is merged with `git merge` (no rebase); this file records, per
merge, the conflicts, how they were resolved, and the checks.

Checks: Rocq 9.1.1, rocq-elpi 3.4.0, mathcomp 2.5.0 (native switch);
every build and run under `nice -n 19`, `ulimit -v 4000000`, `taskset -c
0-3`, one job at a time, load average under 10 at the start. A reference
result of a branch is either the number committed in the branch or a run
of the branch itself (exported with `git archive` into a scratch
directory, built and run under the same conditions).

## 1. meson-steps (scan of the steps of long boot proofs)

No conflict (the branch adds files under `bench/steps/`, `bench/boot/`
and `bench/STEPS.md` only; its ~12 MB of generated logs are kept as
they are). The core files are those of meson-boostfix.

- Build from scratch (`make clean; make`): 2 min 03 s, exit 0.
- BENCH level 1 (`TACTICS=meson RUNS=1 sh bench/run.sh`): 82/82 solved,
  29 with no axiom, 53 with `classic` (reference for the next merges).
- The steps run itself (`bench/steps/run.sh`, hours, fcc + goaldump) was
  not rerun: it measures meson at the branch's own base, and the branch
  changes no core file.

## 2. meson-int (decidable atoms, imeson, no Classical_Prop in the core)

meson-int was made on the meson of 158dddd9, before the boostfix line
rewrote Meson.v (one engine `meson.db` for both levels, tags instead of
global options). Conflicts: Meson.v, MesonCore.v, README.md, _RocqProject.
Both sides kept:

- MesonCore.v: the comments of boostfix; from meson-int, no
  `Classical_Prop` import, `meson_bool` replaced by `meson_dec` (decided
  propositions given by witnesses, `all_dec`), `meson_sound` moved to
  MesonClassic.v (with boostfix's comment).
- The fix of meson-int "imeson does not load Classical_Prop" needs the
  reification outside Meson.v (which loads it for `meson_split`). Done
  with boostfix's single database: `meson.db` moved, unchanged, from
  Meson.v to MesonReify.v (MesonReify.v of meson-int held the old
  options and reification, both replaced in boostfix by `meson.db`),
  with meson-int's `rocq-seq`, `dec-witness`, `dec-atoms`, `all-dec`, and
  `reify-goal` written on boostfix's reification (`prop-hyps`, `reify ff`).
- Meson.v: boostfix's tactic, with meson-int's choice of the theorem:
  `meson_dec` with the `MesonDec` witnesses when every atom in Prop is
  decidable, `meson_sound` otherwise (`sound-theorem`).
- IMeson.v ported to `meson.db` and the tags (there is no option
  `Meson Budget` any more): `imeson` takes the tags of `meson`
  (`imeson budget N`, `time N`, ...), budget and time limit as in meson.
- bench/MesonInfo.v, MesonFOInfo.v: `Db meson.reify` -> `Db meson.db`.
- README: boostfix's text, with `MesonReify.v` and `meson_dec`; imeson's
  budget is a tag. bench/iltp.sh: the example `Set Meson Budget` removed.

Checks:

- Build (incremental): exit 0, no new warning.
- tests/Step0.v and tests/Int.v: output identical to a run of meson-int
  itself (all `Print Assumptions`: the decidable cases closed under the
  global context, `peirce_prop` and `meson_sound` with `classic` only;
  `imeson_sound`: none).
- BENCH level 1 (`TACTICS=meson RUNS=1`): 82/82, same status and same
  axioms per problem as before the merge (29 none, 53 `classic`, the 29
  of BENCH-INT.md); proof terms of the 29 axiom-free problems 4 nodes
  larger (`meson_dec` and its witness instead of `meson_bool`).
- ILTP v1.1.2 propositional, `imeson` (`T=3 JOBS=1 TACTICS=imeson sh
  bench/iltp.sh`, 274 problems): Theorem 72 ok, 22 budget, 34 timeout;
  Non-Theorem 42 budget, 47 fail, 20 timeout; Unsolved 12 budget, 25
  timeout. In all 72 solved, 76 budget, 79 timeout, 47 fail: the numbers
  of meson-int (BENCH-INT.md, 2 jobs), none proved wrongly.

## 3. meson-wire (imeson_conn, connection checkers, finite-model completeness)

meson-wire contains meson-int and meson-sound's phase A and B1
(MesonNC.v, MesonIConn.v), IPCFmp.v (constructive completeness of IPC
for finite Kripke models) and IMesonConn.v. No textual conflict. Ported
to `meson.db` and the tags, as imeson above:

- IMesonConn.v: `Db meson.db`; `imeson_conn tags` (budget and time
  limit as in meson); its Elpi names that `meson.db` also declares were
  renamed (`inst` -> `iinst`, `sub` -> `isub`, `search` -> `isearch`,
  `deepen` -> `ideepen`): one name, two meanings, is avoided.
- tests/NonClausal.v: `nmeson` on `reify-goal` of `meson.db`.
- README: the budget of imeson_conn is the tag `budget N`.

Checks:

- Build (incremental, 1 min 42 s): exit 0, the same 4 Elpi warnings
  (flexible clauses of MesonFO.v) as before.
- tests/Step0.v, Int.v, NonClausal.v, IConn.v, IntConn.v: output
  identical to a run of meson-wire itself (with every `Print
  Assumptions`: `iconn_sound` closed under the global context, `Fail
  Check Classical_Prop.classic` passes after `imeson_conn`).
- ILTP v1.1.2 propositional, `imeson_conn` (`TACTICS=imeson_conn
  OUT=bench/_iltp_conn`, `T=3 JOBS=1`): 32 ok, 9 budget, 224 timeout, 9
  fail. The branch's own logs (its run of 249cc78, 2 jobs, loaded
  machine): 31 ok, 4 budget, 230 timeout, 9 fail. The 10 problems that
  differ all end between 1.8 and 3.0 s (timeout against budget, and
  SYJ206+1.003 solved in 2.0 s). Rerun alone, pinned, with meson-wire
  itself and with this tree: the same status for each of the 10 (9
  budget, 1 ok), times within 2 %: the difference comes from the load of
  the branch's run, not from the merge.

## 4. meson-nanofaith (nano: nanoCoP 2.0's search in λProlog; contains meson-nano, meson-nanobench)

No conflict: the branch adds `nano/` and `nanobench/` (standalone Elpi
and OCaml, they use no Rocq file) on top of meson-int; both directories
are byte-identical to the branch's.

- nano/test.sh (Elpi only): 57 ok, p38 TIMEOUT (60 s): the 58 outcomes
  of the branch's README (run after the meson-sound merge below).
- Not rerun: the nanobench runs (FOF sample and propositional problems,
  both from TPTP v10.0.1): the unpacked TPTP problems were deleted (cleaning of
  2026-12-23); the branch's result files are kept as they are.

## 5. meson-sound (first-order checker fcheck, tactic nano, lemma rule in icheck)

meson-sound contains phase A (already in meson-wire) and adds
MesonIConn.v's lemma rule, MesonFTerm.v, MesonFCheck.v, MesonNano.v,
nanocheck/, FO-CHECK.md and tests. Conflicts: .gitignore and
_RocqProject (both sides kept), SOUNDNESS-PLAN.md status line (both
facts: B2-A no-go, B2 done in IPCFmp.v). IPCFmp.v and IMesonConn.v,
written on meson-wire's MesonIConn.v, compile unchanged with the lemma
rule (`icheck_sound` keeps its statement).

- `nano` sources now in this tree: Makefile `NANO ?= nano` (was the
  meson-nanofaith worktree), nanocheck/test.sh and rocq.sh default
  `NANO=../nano`; README updated.
- nanocheck/test.sh: its default output file `/tmp/fcheck-test.v` is not
  a Rocq module name (`rocq compile` stops: invalid character '-'); now
  `/tmp/fcheck_test.v`.

Checks:

- Build (incremental): exit 0; `nanocheck/nano-rocq.elpi` made from
  `nano/` is byte-identical to the one the branch makes from the
  meson-nanofaith worktree.
- tests/NonClausal.v, IConn.v, IConnProp.v, FCheck.v, Nano.v,
  NanoPelletier.v: output identical to a run of meson-sound itself;
  NanoPelletier.v: the 45 Pelletier problems that nano proves (p38: no
  proof, as in the branch). tests/Step0.v, Int.v: the outputs of
  meson-wire (meson-sound has the older test files, without the `Print
  Assumptions` that meson-int added). tests/IConn.v, IntConn.v: identical
  to meson-wire's.
- nanocheck/test.sh: 45 of 46 translated, Rocq: all accepted, p38
  timeout (FO-CHECK.md: the same).
- Not rerun: the 140-problem TPTP sample of FO-CHECK.md (`rocq.sh`): the
  unpacked TPTP v10.0.1 problems are no longer on disk (rerun later from
  the archive, 140/140: PORT92-UNIFIED.md, section 4).

`Print Assumptions` of the main theorems after this merge: `meson_dec`,
`imeson_sound`, `nmeson_sound_dec`, `nmeson_dec`, `icheck_sound`,
`prv_sound`, `fmp_complete`, `icheck_fsem`, `iconn_sound`: closed under
the global context; `meson_sound`, `fcheck_sound`, `nanof_sound`:
`Classical_Prop.classic` only. No `Admitted` in any `.v` file of the
tree (nor in the merged branches).

## 6. iel-induct, up to f5aded87 (epistemic logic, with meson-iel and the IEL cleaning)

Merged: commit f5aded87 of iel-induct (`git merge f5aded87`), the last
commit of its IEL line before it merges the metis line (52688ba5, merge
of 48513fd, metis). It brings `epistemic-logic/` (the mathcomp-style
transcription of Hagemeier and Kirst's IEL meta-theory, own
_RocqProject and Makefile, logical name EpistemicLogic), with meson-iel,
meson-iel-clean and meson-fmp (already in meson-wire). No conflict; the
directory is byte-identical to f5aded87's.

Not merged (left for step 4, with metis): the rest of iel-induct, that
is the merge of the metis line and the `epistemic-logic/bench/induct`
harness (f098f508, ef4e6f55, 516fa60d) whose attempts use metis, and
iel-induct-clean's commits on top of it (23a6660a induct.ml cleaning,
f56e29af and its revert ceb6475b).

Checks:

- `make` in epistemic-logic (from scratch): 1 min 05 s, exit 0, no
  warning.
- `Print Assumptions` on every `Lemma`, `Theorem`, `Corollary` of the
  directory found by `Locate` (525 constants): all closed under the
  global context (COMPARISON.md: no axiom). No `Admitted`.

## Checks of meson-boostfix's benches, before meson-inst

After merges 1-6 (meson-boostfix's meson with meson-int's `meson_dec`),
the benches by which meson-boostfix was checked:

- BENCH2 (`JOBS=1 RUNS=1 FIRSTORDER=0 sh bench/run2.sh`, the 392,
  5 s): 257 solved (256 + monoid.val1, whose two goals of that name give
  one success and one failure, as before), exactly the 257 of
  meson-boostfix's per-problem results (`bench/boostfix/results/
  repair-bench2.txt`): none gained, none lost. Axioms of the 257 proofs:
  134 none, 123 `Classical_Prop.classic` (meson-int's `meson_dec` at
  level 2: meson-int measured 124 of its 239).
- Solved sample of the boot scan (`JOBS=1 ULIM=4000000 sh
  bench/boostfix/rerun.sh TAG bench/boostfix/list-solved-sample.txt`,
  5 s): 164 of 164, the same status per lemma (41 alone, 5 l1, 118
  lemmas) as `results/clean-solved-sample.res`. Axioms: 96 none, 68
  `classic`; against boostfix's `results/repair-solved-sample.ax`, 80
  proofs went from `classic` to none, none the other way.
  `rerun.sh` now reads the scan in `bench/boot` of this tree (merged from
  meson-steps; its `results.txt` and `C_*.v` are byte-identical to the
  meson-steps worktree's).

## 7. meson-inst (bench generator: head variables given instantiated; Metis' first-order problems)

meson-inst changes only bench files (generator `bench/level2bench.ml`
phase `insts`, `bench/Level2Inst.v`, `bench/MetisFO.v`,
`bench/metis2rocq.ml`, setting `METIS` of `bench/run2.sh`, MesonFOInfo.v
reading through existential eliminations). Conflicts:

- bench/run2.sh: meson-inst's `insts` phase and `METIS` mode kept,
  with boostfix's `MESON_TAGS` (boostfix had replaced `MESON_OPTS`, Rocq
  options that no longer exist, by tags; `MESON_TAGS` also applies to
  the METIS files, whose attempts are `meson []`).
- bench/MesonFOInfo.v: boostfix/meson-int's version (certificate size
  from the shared `meson.cert` and `meson.nodes` databases), with
  meson-inst's fixes: `has-sound` and `insts` through `match` and
  `let`, `branch`, `beta-args`, the fallback `main` clause; meson-inst's
  `cert (match ..)` clause added to `meson.cert` (MesonInfo.v) instead of
  a second copy of `cert`.
- README, BENCH2.md, _RocqProject: both sides kept (README: the Metis
  numbers of meson-inst and the setting `METIS` in the Level 2 paragraph).

Checks:

- Build (incremental): exit 0. The only warning, `nanocheck/nano-rocq.elpi
  ... has not been found in the loadpath` from `rocq dep`, is also in
  meson-sound's own build.
- BENCH2 (same command as above): 258 solved = the 257 above +
  prime.primes_uniq (0.70 s), the gain meson-inst reported (244 -> 245
  on its own meson); none lost. Only L2_prime.v (primes_uniq) and
  L2_ssrnat.v (20 lemmas instantiated, still failing) differ from the
  files generated before the merge, as in meson-inst's BENCH2.md.
  Replay of the proofs: fintype.subset_all, solved by the search in
  4.49 s, went over the 5 s `timeout` of the replay this time (4.68 s in
  the search before the merge, replay in time then), and the error
  stopped the replay file P2_fintype.v, so the Qed/size/axiom columns of
  36 fintype problems are empty in this run; the solved counts come from
  the attempts and are not affected. This is a harness limit (the replay
  reuses the 5 s timeout of the attempt), not a change of meson.
- Metis' first-order problems, class a (`METIS=problems.sml RUNS=1
  JOBS=1 sh bench/run2.sh`, problems.sml of Metis as used by meson-inst):
  meson 30 of 100 (meson-inst: 29), firstorder 15 (same). The same 29 as
  in meson-inst's run (its logs, bench/_mfo/out_a2 in its worktree) plus
  nonequality.TOBIAS_NIPKOW (0.79 s; 0.50 s failure in meson-inst's
  run), a gain of meson-boostfix's meson; none lost. Axioms of the 30:
  `Classical_Prop.classic` (one sort `U : Type`, atoms in Prop with no
  `MesonDec` instance).

## Final state (after merge 7)

- Build from scratch: meson/ 100 s (38 files), epistemic-logic/ 114 s
  (load 6-7), exit 0. Warnings: the same as in the merged branches
  (Elpi flexible-clause and linear-variable warnings of MesonFO.v,
  MesonNano.v and nano-rocq.elpi, two redundant canonical projections in
  MesonFTerm.v, `rocq dep` not finding the generated nano-rocq.elpi).
- tests/*.v (Step0, Int, NonClausal, IConn, IntConn, IConnProp, FCheck,
  Nano, NanoPelletier): the outputs recorded above, unchanged.
- BENCH level 1: 82/82, same status, certificate sizes and axioms per
  problem as after merge 2. Times are not compared across these runs:
  pinned to cores 0-3, the Pelletier total was 2.35 s before the merges,
  1.09 s after merge 2 and 2.36 s at the end, with the load of the
  machine going from 3 to 7.
- `Print Assumptions` of the main theorems: as after merge 5. No
  `Admitted` anywhere.

What Rocq checks: the soundness theorems (`meson_dec`, `meson_sound`,
`imeson_sound`, `nmeson_dec`, `icheck_sound`, `iconn_sound`,
`fmp_complete`, `icheck_fsem`, `fcheck_sound`, `nanof_sound`) and every
proof that a tactic produces (the certificate checked by `vm_compute`
when the tactic runs and again by the kernel at `Qed`), and the
epistemic-logic development. What it does not check: the Elpi searches
(meson.db, imeson, imeson_conn, nano, the translation tofcheck.elpi):
a wrong search only fails; the bench numbers are counts of attempts that
succeeded under a time limit, which depend on the load near the limit.

Left for later steps: metis, metis92, metis-bench* and the part of
iel-induct that needs metis (step 4); meson-nanoi (step 2); meson92
(step 3); meson-fo1/fo2 (dropped in step 3).

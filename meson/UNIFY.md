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

## 4. meson-nanofaith (nano: nanoCoP 2.0's search in λProlog; contains meson-nano, meson-nanobench)

No conflict: the branch adds `nano/` and `nanobench/` (standalone Elpi
and OCaml, they use no Rocq file) on top of meson-int; both directories
are byte-identical to the branch's.

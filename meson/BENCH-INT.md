# Bench of the intuitionistic work (meson-int), 22 December 2026

Machine shared (load average about 5 during the runs). One run each.

## Step 0: decidable atoms through the classical checker

`meson_dec` replaces `meson_bool`: no axiom when every atom in `Prop` has a
`MesonDec` instance (booleans as before).

- Level 1 (`TACTICS=meson RUNS=1 sh bench/run.sh`, 82 problems): 82 solved,
  29 with no axiom, the same 29 as before (BENCH.md): the other 53 have
  atoms in `Prop` with no instance (Pelletier's `P Q : Prop`, `m3`, `m6`,
  `m8`, `m10`, the Metis problems).
- Level 2 (`JOBS=1 RUNS=1 FIRSTORDER=0 sh bench/run2.sh`, the 392): 239
  solved (244 in BENCH2.md with 3 runs and JOBS=4; not investigated), 124 of
  them with no axiom (before: every level-2 proof used `classic`,
  BENCH2.md). The 333 were not rerun (about 25 min with one job).

## Level 1-int: imeson on ILTP v1.1.2 propositional

`ILTP=.../Problems T=3 JOBS=2 sh bench/iltp.sh` (bench/iltp2rocq.ml
translates each problem; every tactic after `intros`, 3 s timeout).
274 problems: 128 Theorem, 109 Non-Theorem, 37 Unsolved (intuitionistic
status of ILTP). `imeson` is the temporary G4ip search (IMeson.v), default
`Meson Budget` 5000.

| tactic | Theorem solved | Non-Theorem solved | Unsolved solved | budget | timeout | fail | median / max time of the solved |
|---|---|---|---|---|---|---|---|
| imeson | 72 | 0 | 0 | 76 | 79 | 47 | 0.157 / 1.61 s |
| tauto | 73 | 0 | 0 | - | 136 | 65 | 0.047 / 2.36 s |
| intuition | 73 | 0 | 0 | - | 158 | 43 | 0.041 / 2.44 s |
| rtauto | 79 | 0 | 0 | - | 97 | 68 | 0.000 / 2.23 s |

- rtauto: 30 more attempts (SYJ202 and SYJ208, sizes 6 to 20) end with
  `Stack overflow` (no line in the output; counted neither as solved nor as
  failed above).
- No tactic proves a Non-Theorem (classically valid only problems fail).
  Note: `tauto` and `intuition` are classical once `Classical_Prop` is
  loaded (they then prove LCL181+1, a Non-Theorem); imeson does not load it.
- imeson's time includes about 0.05 s on the first call of a file (loading
  the Elpi program, measured: first `Elpi Query` 0.048 s, the next ones
  0.002-0.004 s, a trivial imeson call 0.003 s after the first).
- Problems proved by some tactic and not by imeson: SYJ201+1.003/.004,
  SYJ202+1.004/.005, SYJ205+1.005, SYJ206+1.005/.006/.007 (rtauto; tauto and
  intuition also SYJ206+1.005). None proved by imeson only.
- Budget: the 93 Theorem or Unsolved problems with budget or timeout rerun
  with `Meson Budget 1000000`: 1 more solved (SYJ201+1.003 in 2.7 s), the
  others time out. The search, not the budget, is the limit.
- Sequent proofs of the 72 solved (`INFO=1`, bench/IMesonInfo.v): 1 to 1458
  `lj` nodes, median 67, total 12185; `Qed` median 0.003 s, max 0.078 s.

## imeson_conn: the connection checker (branch meson-wire)

Same command with `TACTICS="imeson imeson_conn"` (first run, `imeson`
numbers below) and `TACTICS=imeson_conn OUT=bench/_iltp_conn` (search
with restricted backtracking, commit 249cc78), 3 s timeout, 2 jobs, one
run each, machine shared.

| tactic | Theorem solved | Non-Theorem solved | Unsolved solved | budget | timeout | fail | median / max time of the solved |
|---|---|---|---|---|---|---|---|
| imeson (G4ip, ljcheck) | 73 | 0 | 0 | 76 | 78 | 47 | 0.221 / 2.81 s |
| imeson_conn (Elpi nanoCoP-i, icheck) | 31 | 0 | 0 | 4 | 230 | 9 | 0.209 / 2.39 s |

- Every problem solved by `imeson_conn` is also solved by `imeson`; on
  these 31, `imeson_conn` is slower (sums 10.2 s against 4.1 s, medians
  0.209 s against 0.102 s).
- No Non-Theorem is proved (the checker would reject a wrong
  certificate anyway). The 9 `fail` are clean failures ("no
  intuitionistic connection proof found": the search space is finite).
- The search is the limit, not the checker: the time goes into the
  enumeration of the solutions of prefix unification (several per
  connection) and into iterative deepening. Before restricted
  backtracking: 28 Theorems.

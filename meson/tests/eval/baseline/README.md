# Baseline of the prep-tool migration, and the check of each step

Baseline: head 8163150e (branch prep-tool, before M1), built tree copied
to ~/claudeExp/prep-tool-work/base/meson (with the runners of 677d5497:
tests/eval/run.sh and tests/dev/run.sh, which only add the stop mode,
name lists and per-lemma CPU).  Budget 20000 steps, one process per
lemma, `taskset -c 4` (a CPU used by this work only), nice 19, `ulimit -v
4000000`, 26 December 2026, load 6 to 8 on the machine.  Columns of the
open set: name, result, steps, atoms of the formula, nodes of the proof
term, CPU seconds.

**Stop mode** (`EVAL_STOP=1`): the lemma stops right after the prover
reports its proof (steps and sizes printed), before the proof term is
checked; result `searched`.  It is used for nanoi, whose time is spent
in the check of its rebuilt proofs at Qed (the slow Qed of the sort
table, being fixed on another branch), not in the preprocessor or the
search; the dev set of nano is run both ways.  Steps and sizes are
deterministic, so the stop mode decides "same problem, same proof found".
It does not check that the proof term is accepted.

| set, tactic | file | result | wall |
|---|---|---|---|
| open set (48), nano | nano.txt | 22 proved, 16 failed, 10 errors | 163 s |
| open set, nanoi_kripke | nanoi_kripke.txt | 14, 24, 10 | 127 s |
| open set, nanoi (stop) | nanoi-stop.txt | 14 searched, 24 failed, 10 errors | 186 s |
| dev set PrepDev.v (35), nano (stop) | dev-nano-stop.txt | 34 searched, 1 not | 64 s |
| dev set, nano (full) | dev-nano-full.txt | 34 proved, 1 not | 105 s |
| dev set, nanoi_kripke | dev-nanoi_kripke.txt | 7 proved, 28 not | 119 s |
| dev set, nanoi (stop) | dev-nanoi-stop.txt | 7 searched, 28 not | 213 s |
| NanoDev.v (42), compiled | nanodev.txt | compiles | 77 s CPU |

A first full dev run of nano (old runner, no per-lemma time) took 72 min
wall, 16:21 to 17:33; run again with per-lemma CPU it takes 105 s wall
(no lemma over 6.2 s CPU, same results), as the Qed investigation found
(88 s).  The 72 min were not computation; their cause is not measured
(the old runner recorded no CPU time).  nanoi is not run in full (its
rebuilt proofs are slow at Qed); nanoi-sample-cpu5.txt is a timing of four lemmas (CPU 5,
shared with another job): rotr_cycle 514 s CPU, ltn_pmod 71 s, mul1m 8
s, size_merge 7 s.

cpu5/: the first runs of nano and nanoi_kripke on the open set, on CPU
5, which another job was also using; same result, steps and sizes per
lemma as on CPU 4; their times are not comparable.

Not run: rocqfo 153 (ILTP) with nanoi (dominated by the rebuild) and with
nanoi_kripke (to do, if each run is under 15 min).

## M1 (d35933e3): files moved to prep/

Built tree of d35933e3 copied to ~/claudeExp/prep-tool-work/m1, same
protocol; results in m1/.  `make` in meson/ passes; with the rocq-mcp
server (load path `Prep` bound to prep/, `prep/elpi`, `prep/theories`),
tests/NanoPrep.v, NanoHO.v, NanoMono.v, NanoTypes.v run to the end and
tests/dev/PrepDev.v stops at the one lemma nano does not prove
(mem_belast, as in the baseline).

- Same result, steps, atoms and nodes for every lemma of every set above
  (open set: nano, nanoi_kripke, nanoi stop; dev set: nano stop,
  nanoi_kripke, nanoi stop); NanoDev.v compiles.
- CPU: no lemma over 1 s is more than 15% slower.  Totals (base / M1):
  open set nano 175.4 / 175.2 s, nanoi_kripke 148.6 / 150.8 s, nanoi
  stop 204.3 / 202.5 s; dev set nano stop 62.4 / 65.4 s, nanoi stop
  209.8 / 208.4 s, nanoi_kripke 119 / 116 s wall; NanoDev.v 77.3 / 78.6 s.

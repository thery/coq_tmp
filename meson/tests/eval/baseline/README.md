# Baseline of the prep-tool migration (open set, before M1)

Head 8163150e (branch prep-tool), built tree copied to
~/claudeExp/prep-tool-work/base/meson.  `sh tests/eval/run.sh TACTIC 20000
WORKDIR`, one process per lemma, `taskset -c 5`, nice 19, `ulimit -v
4000000`, 26 December 2026, load 4 to 6.  Columns: name, result, steps,
atoms of the formula, nodes of the proof term, CPU seconds.

| tactic | proved | failed | errors | wall |
|---|---|---|---|---|
| nano | 22 | 16 | 10 | 157 s |
| nanoi_kripke | 14 | 24 | 10 | 126 s |
| nanoi | not run (stopped after the first lemma, handover) | | | |

Compared with RESULTS.md (code of e8661a1f): the internal errors on the
monoid laws are gone (mul1m, mulm1, mul0m, mulm0, mulmDl proved by nano
and nanoi_kripke); nano 16 -> 22, nanoi_kripke 8 -> 14.

Not yet measured: nanoi on this set, NanoDev.v, PrepDev.v (three
tactics), rocqfo 153 (nanoi, nanoi_kripke).

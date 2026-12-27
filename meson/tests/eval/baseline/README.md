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

## M2: hooks, driver, mathcomp profile, Prep Show

Built tree copied to ~/claudeExp/prep-tool-work/m2, same protocol;
results in m2/.  `make` in meson/ passes (with the new test
tests/PrepShow.v); with the server, tests/PrepShow.v prints the problem
after each step (`Prep Show`), and its toy profile is needed: nano fails
on `toy_no_profile` without the `prep-helper` clause and proves
`toy_profile` with it.  For `x == y -> y = x` the helper facts printed are
`is_true true`, `eqP` at nat, the extensionality of the booleans, in the
order of the old hand-written lists.

- Same result, steps, atoms and nodes for every lemma of every set
  (open set: nano, nanoi_kripke, nanoi stop; dev set: nano stop and
  full, nanoi_kripke, nanoi stop); NanoDev.v compiles.
- CPU totals (base / M2): open set nano 175.4 / 180.1 s, nanoi_kripke
  148.6 / 154.9 s, nanoi stop 204.3 / 201.3 s; dev set nano stop 62.4 /
  67.0 s, nano full 102.4 / 102.7 s, nanoi stop 209.8 / 208.6 s,
  nanoi_kripke 119 / 117 s wall; NanoDev.v 77.3 / 77.9 s.
- In the dev set with nano in stop mode, five lemmas came out 15 to 23%
  slower (all_pred0, count_filter, size_filter_gt0, has_rev, has_filter,
  1.5 s base); the full run of the same lemmas showed no difference.
  Repeated three times each, interleaved (m2/dev-nano-stop-repeat.txt):
  M2 is 1 to 9% slower on them (mean +0.01 to +0.16 s on 1.6 to 2.0 s),
  under the 15% threshold.

## M3: one symbol walk

Before the old walks were removed, a check build computed both the old
lists (mono-types, ho-syms, ho-subterms) and the new one (prep-symbols)
at every use (ground symbols and patterns of the monomorphisation,
symbols of the equations, helper facts) and stopped with an error if
they differed: no lemma of the open set (three tactics) or of the dev
set (three tactics) stopped, and the results were the same.  Then, with
the old walks removed (results in m3/):

- Same result, steps, atoms and nodes for every lemma of every set;
  NanoDev.v compiles.
- CPU totals (base / M3): open set nano 175.4 / 177.9 s, nanoi_kripke
  148.6 / 153.6 s, nanoi stop 204.3 / 207.8 s; dev set nano stop 62.4 /
  66.0 s, nano full 102.4 / 106.8 s, nanoi stop 209.8 / 211.0 s,
  nanoi_kripke 119 / 119 s wall; NanoDev.v 77.3 / 77.8 s.  The dev
  lemmas flagged over 15% in stop mode are four of the five measured
  again for M2 (1 to 9% there).
- ILTP AGT002+2 with nanoi_kripke (rocqfo.sh, CPU 4): base 33.76 s,
  1355 MB; M3 33.63 s, 1318 MB (agt002-nanoi_kripke.txt).  (nanoi is not
  run: its rebuild dominates.)

## M5: one element finder

main (e7d587fd) was merged first (416fe153); the reference "mb" is the
merged tree without M5.  Before the switch, a check build ran the old
finders (nano's `element`, `rq-ctx-element`, `ts-sort-element`, the old
`ts-sorted-element`) and the new ones (`prep-element`,
`prep-ctx-element`) at every call and stopped on any difference: no
difference on the open set (nano, nanoi, nanoi_kripke, stop mode) or the
dev set (the same three), counts as the baseline.  Then (results in
m5/, mb-* and m5-*, CPU 4):

- Same result, steps, atoms and nodes for every lemma: open set nano
  and nanoi_kripke (stop mode), dev set nano and nanoi_kripke (stop
  mode); NanoDev.v compiles.
- CPU totals (mb / M5): open nano 173.5 / 173.6 s, open nanoi_kripke
  150.6 / 151.4 s, dev nano 67.4 / 67.2 s, dev nanoi_kripke 115.4 /
  115.2 s, NanoDev.v 79.4 / 79.9 s.

## With and without the preprocessor (after M5, 5be166d4)

Full runs (Qed included), step budget 20000 (meson: its own budget, 5000
inference steps), one process per lemma, CPU 4; "without" is
`EVAL_NOPREP=1`: the setting `prep-steps []` for nano, nanoi and
nanoi_kripke (the reading in the sorts stays: it is their reader), the
tag `noprep` for meson.  Results in withwithout/.

| set | tactic | with prep | without | gained | lost |
|---|---|---|---|---|---|
| open (48) | nano | 22 | 6 | 16 | 0 |
| open (48) | nanoi | 14 | 6 | 8 | 0 |
| open (48) | nanoi_kripke | 14 | 6 | 8 | 0 |
| open (48) | meson | 31 | 31 | 0 | 0 |
| dev (35) | nano | 34 | 19 | 15 | 0 |
| dev (35) | nanoi | 7 | 6 | 1 | 0 |
| dev (35) | nanoi_kripke | 7 | 6 | 1 | 0 |
| dev (35) | meson | 23 | 23 | 0 | 0 |

Gained on the open set: nano divnAC, dvdn_gcdl, eqn_modDr, gcdnDr,
gcdn_modl, gcdnMr, modnDmr, modnDr, modnMmr, modnMr, mul0m, mul1m,
mulm0, mulm1, mulmDl, rotr_cycle; nanoi and nanoi_kripke dvdn_gcdl,
gcdn_modl, mul0m, mul1m, mulm0, mulm1, mulmDl, rotr_cycle.  meson calls
the preprocessor only when the problem as given fails (default `prep
last`): on its 17 open-set failures the slices run (about twice the
CPU) and prove none.  Open set, proved by at least one tactic with prep:
34 of 48; by none: 14.  nanoi's full open-set run: 324 s CPU (rotr_cycle
52 s, 514 s before the sharing of main).

## The step match (instances by Rocq's unification)

The step `match` (prep/elpi/ho.elpi, part 6): the instances that
ssreflect's `exact` and `rewrite` find, up to conversion and canonical
structures (prep/README.md, step 2).  Same protocol as the previous
section; "before" is the "with prep" column there.  Results in match/.

| set | tactic | before | with match | gained | lost |
|---|---|---|---|---|---|
| open (48) | nano | 22 | 32 | 10 | 0 |
| open (48) | nanoi | 14 | 23 | 9 | 0 |
| open (48) | nanoi_kripke | 14 | 23 | 9 | 0 |
| open (48) | meson | 31 | 33 | 2 | 0 |
| dev (35) | nano | 34 | 34 | 0 | 0 |
| dev (35) | nanoi | 7 | 9 | 2 | 0 |
| dev (35) | nanoi_kripke | 7 | 9 | 2 | 0 |
| dev (35) | meson | 23 | 23 | 0 | 0 |

Gained on the open set: nano add0m, addm0, addmA, addmAC, addmC, addmCA,
card1, enum0, enumT, rot_cycle; nanoi and nanoi_kripke the same but
card1; meson card1, rot_cycle.  On the dev set: nanoi and nanoi_kripke
has_predT, mem_seq1.  CPU, before / with match: open nano 165 / 149 s,
nanoi_kripke 131 / 131 s, meson 251 / 261 s, nanoi 300 / 509 s; dev nano
109 / 116 s, nanoi 352 / 453 s.  nanoi's extra time is in the lemmas it
now proves: rot_cycle 179 s, has_predT 63 s, mem_seq1 52 s (nanoi_kripke:
4, 3, 3 s).  Lemmas proved before and over 1 s that are more than 15%
slower: nano all_pred0 (dev, 2.6 / 3.0 s), nanoi cardT (6.9 / 7.9 s),
rotr_cycle (52 / 62 s).

## The hypotheses of the context as facts (prep-ctx-facts)

nano, nanoi and nanoi_kripke give the preprocessor the hypotheses of the
context whose type is a proposition, with the facts of the user.  Same
protocol; "before" is the previous section.  Results in ctx/.  No change
in the counts (open: nano 32, nanoi 23, nanoi_kripke 23; dev: 34, 9, 9),
none lost; CPU before / after: open nano 149 / 148 s, nanoi 509 / 499 s,
nanoi_kripke 131 / 125 s; dev nano 116 / 107 s, nanoi 453 / 459 s,
nanoi_kripke 122 / 118 s.  next_rotr and prev_rotr, which need the
hypothesis `Up`, still fail (FAILURES.md); the tests prep_ctx_next and
prep_ctx_next_i (tests/NanoPrep.v) are proved only with it.

## The step lift (lambda-lifting)

The step `lift` (prep/elpi/ho.elpi, part 7) and the reader's `rq-app`
(meson/nanocheck/rocq-terms.elpi: a lifted head is applied without
beta-reduction).  Same protocol; "before" is the previous section (meson:
"The step match").  Results in lift/.

| set | tactic | before | with lift | gained | lost |
|---|---|---|---|---|---|
| open (48) | nano | 32 | 35 | 3 | 0 |
| open (48) | nanoi | 23 | 24 | 1 | 0 |
| open (48) | nanoi_kripke | 23 | 24 | 1 | 0 |
| open (48) | meson | 33 | 33 | 0 | 0 |
| dev (35) | all four | 34, 9, 9, 23 | same | 0 | 0 |

Gained: nano card2, gtn_sorted_uniq_geq, max_card; nanoi and
nanoi_kripke max_card.  cardC1 now fails in the search (it was an
error), and card2 and gtn_sorted_uniq_geq do for nanoi and
nanoi_kripke.  CPU before / after, open set: nano 148 / 162 s,
nanoi_kripke 125 / 138 s, meson 261 / 264 s, nanoi 499 / 725 s (max_card
204 s; nanoi_kripke 4.7 s); dev unchanged.

## The match step on ILTP problems (AGT002+2)

An ILTP problem is one goal (its axioms are premises, 92 KB for
AGT002+2), no fact.  The terms of the step match were collected by
type checking every application with a global head, the connectives
too: each `/\` of the 40 nested ones type checked its whole subformula.
The connectives are now walked without type checking (`ma-connective`).
AGT002+2 with nanoi_kripke (agt.sh, CPU 4): 29.3 s before the step,
40.3 s with it (merge 2c7003bc), 29.1 s with the fix.  Same pool of
terms: the 14 lemmas that the steps match and lift gained are proved by
nano in the same number of steps.

## Baseline on main c3391bd0 (with nanoi's joined premises and Qed fix)

main c3391bd0: the steps match and lift, the context facts, and nanoi's
joined premises (e58f9f01) and sort-variable Qed fix (82f3746c).  Same
protocol; results in main3/; "before" is the merge 2c7003bc (section
"The step lift" plus the merge).

| set | tactic | before | c3391bd0 | gained | lost |
|---|---|---|---|---|---|
| open (48) | nano | 35 | 35 | 0 | 0 |
| open (48) | nanoi | 24 | 34 | 10 | 0 |
| open (48) | nanoi_kripke | 24 | 34 | 10 | 0 |
| open (48) | meson | 33 | 33 | 0 | 0 |
| dev (35) | nano | 34 | 34 | 0 | 0 |
| dev (35) | nanoi | 9 | 24 | 15 | 0 |
| dev (35) | nanoi_kripke | 9 | 24 | 15 | 0 |
| dev (35) | meson | 23 | 23 | 0 | 0 |

Gained on the open set by nanoi and nanoi_kripke: card1, card2, divnAC,
gcdnDr, gcdnMr, gtn_sorted_uniq_geq, modnDmr, modnDr, modnMmr, modnMr.
CPU before / after: open nanoi 757 / 195 s, nanoi_kripke 137 / 140 s,
nano 161 / 159 s, meson 257 / 267 s; dev nanoi 471 / 170 s,
nanoi_kripke 115 / 112 s.

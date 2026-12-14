# meson benchmark

Measured on 2026-12-14 with `sh bench/run.sh` (from `meson/`), Rocq 9.1.1,
rocq-elpi 3.4.0, mathcomp 2.5.0, on an Intel Core Ultra 7 165U laptop
(14 threads) that was running other jobs at the same time (load average
10 to 21 during these runs). Times are in seconds; each one is the median
of 3 runs of the whole benchmark. They are noisy: only the order of
magnitude is meaningful.

Two versions of `meson` are compared, with the same clausal form (negation
normal form and distribution):

- `meson v1` (commit ed82ce4, restored in 56b0f69): the first search.
  Measured by the same script on that version, in the same session.
- `meson v3` (current): the search of v1 with the refinements of
  HOL Light's `meson.ml` listed in the summary, and lemmas (the checker
  adds the complement of each refuted literal of a clause to the path of
  the next ones).

A definitional clausal form (`meson v2`, commit f56795b) was tried and
reverted: fewer clauses (p12: 37 instead of 441) but longer certificates
(p12: 74 nodes instead of 33) and a slower search (p12: about 10.7 s,
p17: 0.42 s; see BENCH.md in commit 4e66b7e).

Columns:

  `Classical_Prop`. They are then intuitionistic. `tauto` decides
  intuitionistic propositional logic, so the problems where it fails are
  the classical ones: p1, p2, p4-p8, p12, p14-p17, m2, m6, m9, m10.
- `tauto+classic`: `tauto` in a file that loads `Classical_Prop` (as
  `meson` does). Rocq's `tauto` then reasons classically and solves all
  the problems.
- `meson`: the time includes the search in Elpi and the check by
  `vm_compute`.

**Attempts.** `intros`, then the tactic under `timeout 10`. `ok`/`FAIL`
is followed by the time of the attempt (a failure is reported as soon as
the tactic gives up, or at the 10 s timeout: `FAIL 10.`).

**Qed.** Every problem a tactic solved is proved again in a lemma and
`Time Qed` gives the time the kernel takes to check the proof term (for
`meson`, the lemmas of `bench/MesonProofs.v`, without timeout).

**Proof term size.** The number of nodes of the body of the lemma after
`Qed`, counted by `bench/TermSize.v` without unfolding any constant: each
application (plus its head and its arguments), `fun`, `forall`, `let`,
`fix`, `match` (plus its scrutinee, return type and branches), constant,
inductive type, constructor, sort, bound variable and primitive value
counts 1; casts are not counted (Elpi does not represent them). The term
of `meson` is small because the work is done by computation in the
kernel: the term is `meson_sound env f k ts` applied to a proof of
`mcheck f k ts = true` by reflexivity, that is the atoms, the formula and
the certificate; the clauses and the check are computed at `Qed`, whose
time is in the previous table.

**meson.** `clauses`: the number of clauses given to the checker
(`cnf false f`, the same for v1 and v3); `cert size`: the number of nodes
(reductions and extensions) of the certificate; `axioms`: the output of
`Print Assumptions` (the same for v1).



## Attempts (status, median time)

| problem | tauto | intuition | firstorder | tauto+classic | meson v1 | meson v3 |
|---|---|---|---|---|---|---|
| p1 | FAIL 0.005 | FAIL 0.002 | FAIL 0. | ok 0.016 | ok 0.017 | ok 0.018 |
| p2 | FAIL 0.003 | FAIL 0.002 | FAIL 0. | ok 0.013 | ok 0.014 | ok 0.015 |
| p3 | ok 0.002 | ok 0.001 | ok 0. | ok 0.002 | ok 0.015 | ok 0.013 |
| p4 | FAIL 0.004 | FAIL 0.003 | FAIL 0.001 | ok 0.075 | ok 0.013 | ok 0.011 |
| p5 | FAIL 0.006 | FAIL 0.003 | FAIL 0. | ok 0.007 | ok 0.012 | ok 0.011 |
| p6 | FAIL 0.001 | FAIL 0.001 | FAIL 0. | ok 0.001 | ok 0.009 | ok 0.009 |
| p7 | FAIL 0.002 | FAIL 0.003 | FAIL 0.001 | ok 0.002 | ok 0.009 | ok 0.01 |
| p8 | FAIL 0.002 | FAIL 0.001 | FAIL 0. | ok 0.002 | ok 0.009 | ok 0.036 |
| p9 | ok 0.037 | ok 0.013 | ok 0.002 | ok 0.013 | ok 0.013 | ok 0.012 |
| p10 | ok 0.012 | ok 0.007 | ok 0. | ok 0.004 | ok 0.018 | ok 0.014 |
| p11 | ok 0.001 | ok 0. | ok 0. | ok 0. | ok 0.011 | ok 0.01 |
| p12 | FAIL 0.049 | FAIL 0.026 | FAIL 0.005 | ok 0.162 | ok 2.654 | ok 0.177 |
| p13 | ok 0.006 | ok 0.006 | ok 0.001 | ok 0.009 | ok 0.014 | ok 0.013 |
| p14 | FAIL 0.005 | FAIL 0.01 | FAIL 0.003 | ok 0.191 | ok 0.016 | ok 0.014 |
| p15 | FAIL 0.001 | FAIL 0.003 | FAIL 0.001 | ok 0.016 | ok 0.011 | ok 0.011 |
| p16 | FAIL 0. | FAIL 0.001 | FAIL 0. | ok 0.005 | ok 0.01 | ok 0.01 |
| p17 | FAIL 0.01 | FAIL 0.02 | FAIL 0.005 | ok 1.38 | ok 0.024 | ok 0.021 |
| m1 | ok 0. | ok 0.001 | ok 0. | ok 0.001 | ok 0.011 | ok 0.011 |
| m2 | FAIL 0. | FAIL 0.005 | FAIL 0.002 | ok 0.002 | ok 0.009 | ok 0.011 |
| m3 | ok 0.001 | ok 0.001 | ok 0. | ok 0.002 | ok 0.01 | ok 0.011 |
| m4 | ok 0. | ok 0. | ok 0. | ok 0.001 | ok 0.011 | ok 0.012 |
| m5 | ok 0.001 | ok 0.001 | ok 0. | ok 0.003 | ok 0.011 | ok 0.012 |
| m6 | FAIL 0.001 | FAIL 0.003 | FAIL 0.001 | ok 0.007 | ok 0.01 | ok 0.011 |
| m7 | ok 0.001 | ok 0.001 | ok 0. | ok 0.001 | ok 0.01 | ok 0.012 |
| m8 | ok 0.006 | ok 0.001 | ok 0. | ok 0.003 | ok 0.011 | ok 0.014 |
| m9 | FAIL 0.001 | FAIL 0.009 | FAIL 0.007 | ok 0.005 | ok 0.01 | ok 0.013 |
| m10 | FAIL 0.006 | FAIL 0.008 | FAIL 0.002 | ok 0.041 | ok 0.011 | ok 0.022 |
| m11 | ok 0.004 | ok 0.005 | ok 0.003 | ok 0.008 | ok 0.013 | ok 0.014 |

## Qed (median time)

| problem | tauto | intuition | firstorder | tauto+classic | meson v1 | meson v3 |
|---|---|---|---|---|---|---|
| p1 | - | - | - | 0.001 | 0.001 | 0.001 |
| p2 | - | - | - | 0.001 | 0. | 0. |
| p3 | 0. | 0. | 0. | 0. | 0. | 0. |
| p4 | - | - | - | 0.001 | 0. | 0.001 |
| p5 | - | - | - | 0. | 0. | 0. |
| p6 | - | - | - | 0. | 0. | 0. |
| p7 | - | - | - | 0. | 0. | 0. |
| p8 | - | - | - | 0. | 0. | 0. |
| p9 | 0.001 | 0. | 0. | 0.001 | 0. | 0.001 |
| p10 | 0. | 0. | 0. | 0. | 0. | 0.001 |
| p11 | 0. | 0. | 0. | 0. | 0. | 0. |
| p12 | - | - | - | 0.007 | 0.014 | 0.014 |
| p13 | 0.001 | 0. | 0. | 0. | 0.001 | 0.001 |
| p14 | - | - | - | 0.01 | 0.001 | 0.001 |
| p15 | - | - | - | 0.001 | 0. | 0. |
| p16 | - | - | - | 0. | 0. | 0. |
| p17 | - | - | - | 0.052 | 0.001 | 0.001 |
| m1 | 0. | 0. | 0. | 0. | 0. | 0. |
| m2 | - | - | - | 0. | 0. | 0. |
| m3 | 0. | 0. | 0. | 0. | 0. | 0. |
| m4 | 0. | 0. | 0. | 0. | 0. | 0. |
| m5 | 0. | 0. | 0. | 0. | 0. | 0. |
| m6 | - | - | - | 0. | 0. | 0. |
| m7 | 0. | 0. | 0. | 0. | 0. | 0. |
| m8 | 0. | 0. | 0. | 0. | 0. | 0. |
| m9 | - | - | - | 0. | 0. | 0. |
| m10 | - | - | - | 0.001 | 0. | 0. |
| m11 | 0.001 | 0.001 | 0. | 0.001 | 0.001 | 0.001 |

## Proof term size (nodes)

| problem | tauto | intuition | firstorder | tauto+classic | meson v1 | meson v3 |
|---|---|---|---|---|---|---|
| p1 | - | - | - | 348 | 224 | 224 |
| p2 | - | - | - | 320 | 114 | 114 |
| p3 | 55 | 55 | 47 | 55 | 120 | 120 |
| p4 | - | - | - | 619 | 224 | 224 |
| p5 | - | - | - | 213 | 219 | 219 |
| p6 | - | - | - | 77 | 68 | 68 |
| p7 | - | - | - | 141 | 80 | 80 |
| p8 | - | - | - | 72 | 103 | 103 |
| p9 | 511 | 511 | 443 | 511 | 264 | 264 |
| p10 | 148 | 148 | 105 | 148 | 397 | 397 |
| p11 | 19 | 19 | 19 | 19 | 90 | 90 |
| p12 | - | - | - | 4314 | 9038 | 6448 |
| p13 | 263 | 263 | 273 | 263 | 420 | 420 |
| p14 | - | - | - | 5927 | 636 | 520 |
| p15 | - | - | - | 617 | 212 | 212 |
| p16 | - | - | - | 160 | 104 | 104 |
| p17 | - | - | - | 45750 | 934 | 880 |
| m1 | 126 | 126 | 125 | 126 | 214 | 214 |
| m2 | - | - | - | 177 | 77 | 77 |
| m3 | 58 | 58 | 57 | 58 | 156 | 156 |
| m4 | 136 | 136 | 138 | 136 | 315 | 315 |
| m5 | 149 | 149 | 83 | 149 | 282 | 262 |
| m6 | - | - | - | 119 | 179 | 179 |
| m7 | 168 | 168 | 169 | 168 | 209 | 209 |
| m8 | 96 | 96 | 98 | 96 | 258 | 258 |
| m9 | - | - | - | 267 | 165 | 165 |
| m10 | - | - | - | 1236 | 248 | 248 |
| m11 | 655 | 655 | 603 | 655 | 492 | 464 |

## meson: clauses and certificates

| problem | clauses | cert size v1 | cert size v3 | axioms (v3) |
|---|---|---|---|---|
| p1 | 9 | 2 | 2 | Classical_Prop.classic |
| p2 | 4 | 1 | 1 | Classical_Prop.classic |
| p3 | 4 | 1 | 1 | Classical_Prop.classic |
| p4 | 9 | 2 | 2 | Classical_Prop.classic |
| p5 | 5 | 3 | 3 | Classical_Prop.classic |
| p6 | 2 | 1 | 1 | Classical_Prop.classic |
| p7 | 2 | 1 | 1 | Classical_Prop.classic |
| p8 | 3 | 1 | 1 | Classical_Prop.classic |
| p9 | 4 | 6 | 6 | Classical_Prop.classic |
| p10 | 8 | 9 | 9 | Classical_Prop.classic |
| p11 | 4 | 1 | 1 | Classical_Prop.classic |
| p12 | 441 | 33 | 23 | Classical_Prop.classic |
| p13 | 24 | 4 | 4 | Classical_Prop.classic |
| p14 | 36 | 6 | 5 | Classical_Prop.classic |
| p15 | 9 | 2 | 2 | Classical_Prop.classic |
| p16 | 4 | 1 | 1 | Classical_Prop.classic |
| p17 | 55 | 6 | 6 | Classical_Prop.classic |
| m1 | 3 | 2 | 2 | Classical_Prop.classic |
| m2 | 2 | 1 | 1 | Classical_Prop.classic |
| m3 | 3 | 2 | 2 | Classical_Prop.classic |
| m4 | 4 | 3 | 3 | Classical_Prop.classic |
| m5 | 6 | 6 | 5 | Classical_Prop.classic |
| m6 | 3 | 3 | 3 | Classical_Prop.classic |
| m7 | 3 | 2 | 2 | Classical_Prop.classic |
| m8 | 4 | 4 | 4 | Classical_Prop.classic |
| m9 | 3 | 1 | 1 | Classical_Prop.classic |
| m10 | 9 | 2 | 2 | Classical_Prop.classic |
| m11 | 8 | 8 | 7 | Classical_Prop.classic |





## Summary

- Both versions solve the 28 problems; each proof has
  `Classical_Prop.classic` as only axiom. The certificates have the same
  sizes in v1 and v3 except where lemmas shorten them (p12 33 to 23 nodes,
  p14 6 to 5, m5 6 to 5, m11 8 to 7); the `Qed` times differ only by
  noise.
- p12 goes from 2.65 s (v1) to 0.18 s (v3), one step at a time (medians
  of 3; the number of rule tries was counted with an instrumented copy
  of the tactic):
  1. repetition check when a contrapositive is chosen (HOL Light's
     `checkan`): 15097 to 14201 rule tries, 2.65 s to 2.36 s;
  2. continuation caching (HOL Light's `cacheconts`): a new solution of
     a list of goals is kept only if it leaves more budget than the
     previous ones: 14201 to 3977 rule tries, 2.36 s to 1.06 s (p10: 75
     to 68);
  3. tautologies removed before the subsumption test, as in Harrison's
     `simpcnf` (not the search: the cleaning of the 441 clauses went from
     about 0.5 s to 0.03 s): 1.06 s to 0.51 s;
  4. lemmas: 3977 to 437 rule tries, 0.51 s to 0.18 s (also fewer rule
     tries on p14, p17, m5, m11, the same elsewhere).
- The other problems need at most 68 rule tries; their times (0.01 to
  0.03 s) are the fixed cost of the tactic and change only with the load.
- Tried and not kept (no gain on rule tries or time): skewed split of the
  budget (one third, HOL Light's `meson_skew`; p12 3977 to 4345 rule
  tries); clauses sorted by length (HOL Light's `optimize_rules`: same
  counts everywhere); reduction for positive goals only (Plaisted's
  positive refinement, HOL Light's `meson_prefine`: p12 3977 to 4078);
  caching of failed goals at a given budget (p12 3977 to 2697 rule tries,
  but the search took 0.9-1.1 s instead of 0.4-0.5 s with a list as
  cache).

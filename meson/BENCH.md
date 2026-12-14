# meson benchmark

Measured on 2026-12-14 with `sh bench/run.sh` (from `meson/`), Rocq 9.1.1,
rocq-elpi 3.4.0, mathcomp 2.5.0, on an Intel Core Ultra 7 165U laptop
(14 threads) that was running other jobs at the same time (load average
2.7 to 4.0). Times are in seconds; each one is the median of 3 runs of
the whole benchmark. They are noisy: only the order of magnitude is
meaningful.

Two versions of `meson` are compared, with the same search (Elpi) and the
same certificate checker:

- `meson v1` (commit ed82ce4): clauses computed by negation normal form
  and distribution. Its numbers were measured by the same script, run on
  a copy of the v1 sources, right after the v2 runs.
- `meson v2` (commit f56795b, reverted since): definitional clausal form.

Columns:

- `tauto`, `intuition`, `firstorder`: run in a file that does not load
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

**meson.** `clauses`: the number of clauses given to the checker (for v1
`cnf false f`, for v2 `clauses f`); `cert size`: the number of nodes
(reductions and extensions) of the certificate; `axioms`: the output of
`Print Assumptions` (the same for v1).


## Attempts (status, median time)

| problem | tauto | intuition | firstorder | tauto+classic | meson v1 | meson v2 |
|---|---|---|---|---|---|---|
| p1 | FAIL 0.007 | FAIL 0.002 | FAIL 0. | ok 0.016 | ok 0.012 | ok 0.019 |
| p2 | FAIL 0.003 | FAIL 0.002 | FAIL 0. | ok 0.012 | ok 0.009 | ok 0.012 |
| p3 | ok 0.003 | ok 0.001 | ok 0. | ok 0.002 | ok 0.011 | ok 0.013 |
| p4 | FAIL 0.004 | FAIL 0.003 | FAIL 0.001 | ok 0.076 | ok 0.011 | ok 0.02 |
| p5 | FAIL 0.007 | FAIL 0.003 | FAIL 0. | ok 0.007 | ok 0.011 | ok 0.014 |
| p6 | FAIL 0.001 | FAIL 0.001 | FAIL 0. | ok 0.001 | ok 0.009 | ok 0.013 |
| p7 | FAIL 0.003 | FAIL 0.003 | FAIL 0.002 | ok 0.002 | ok 0.009 | ok 0.014 |
| p8 | FAIL 0.002 | FAIL 0.001 | FAIL 0. | ok 0.002 | ok 0.01 | ok 0.014 |
| p9 | ok 0.043 | ok 0.013 | ok 0.004 | ok 0.013 | ok 0.012 | ok 0.014 |
| p10 | ok 0.011 | ok 0.008 | ok 0.001 | ok 0.004 | ok 0.014 | ok 0.025 |
| p11 | ok 0.001 | ok 0. | ok 0. | ok 0. | ok 0.01 | ok 0.015 |
| p12 | FAIL 0.05 | FAIL 0.029 | FAIL 0.007 | ok 0.176 | ok 2.541 | FAIL 10. |
| p13 | ok 0.008 | ok 0.006 | ok 0.001 | ok 0.006 | ok 0.014 | ok 0.101 |
| p14 | FAIL 0.009 | FAIL 0.011 | FAIL 0.003 | ok 0.204 | ok 0.018 | ok 0.078 |
| p15 | FAIL 0.002 | FAIL 0.003 | FAIL 0.001 | ok 0.013 | ok 0.013 | ok 0.014 |
| p16 | FAIL 0.001 | FAIL 0.001 | FAIL 0. | ok 0.003 | ok 0.011 | ok 0.01 |
| p17 | FAIL 0.014 | FAIL 0.021 | FAIL 0.005 | ok 1.193 | ok 0.024 | ok 0.416 |
| m1 | ok 0.001 | ok 0.001 | ok 0. | ok 0.001 | ok 0.011 | ok 0.014 |
| m2 | FAIL 0. | FAIL 0.005 | FAIL 0.002 | ok 0.002 | ok 0.01 | ok 0.01 |
| m3 | ok 0.001 | ok 0.001 | ok 0. | ok 0.001 | ok 0.01 | ok 0.01 |
| m4 | ok 0.001 | ok 0. | ok 0. | ok 0.001 | ok 0.016 | ok 0.013 |
| m5 | ok 0.002 | ok 0.001 | ok 0. | ok 0.003 | ok 0.014 | ok 0.013 |
| m6 | FAIL 0.002 | FAIL 0.005 | FAIL 0.001 | ok 0.005 | ok 0.011 | ok 0.011 |
| m7 | ok 0.001 | ok 0.001 | ok 0. | ok 0.001 | ok 0.011 | ok 0.011 |
| m8 | ok 0.007 | ok 0.001 | ok 0. | ok 0.001 | ok 0.011 | ok 0.011 |
| m9 | FAIL 0.001 | FAIL 0.01 | FAIL 0.007 | ok 0.003 | ok 0.01 | ok 0.011 |
| m10 | FAIL 0.006 | FAIL 0.008 | FAIL 0.002 | ok 0.033 | ok 0.011 | ok 0.015 |
| m11 | ok 0.004 | ok 0.005 | ok 0.005 | ok 0.005 | ok 0.015 | ok 0.016 |

## Qed (median time)

| problem | tauto | intuition | firstorder | tauto+classic | meson v1 | meson v2 |
|---|---|---|---|---|---|---|
| p1 | - | - | - | 0.001 | 0.001 | 0.001 |
| p2 | - | - | - | 0.001 | 0. | 0. |
| p3 | 0. | 0. | 0. | 0. | 0. | 0. |
| p4 | - | - | - | 0.001 | 0. | 0. |
| p5 | - | - | - | 0. | 0. | 0. |
| p6 | - | - | - | 0. | 0. | 0. |
| p7 | - | - | - | 0. | 0. | 0. |
| p8 | - | - | - | 0. | 0. | 0. |
| p9 | 0.001 | 0.001 | 0.001 | 0.001 | 0. | 0.001 |
| p10 | 0. | 0. | 0. | 0. | 0. | 0.001 |
| p11 | 0. | 0. | 0. | 0. | 0. | 0. |
| p12 | - | - | - | 0.006 | 0.014 | 0.003 |
| p13 | 0.001 | 0. | 0. | 0. | 0.001 | 0.001 |
| p14 | - | - | - | 0.009 | 0.001 | 0.001 |
| p15 | - | - | - | 0.001 | 0. | 0.001 |
| p16 | - | - | - | 0. | 0. | 0. |
| p17 | - | - | - | 0.037 | 0.001 | 0.001 |
| m1 | 0. | 0. | 0. | 0. | 0. | 0. |
| m2 | - | - | - | 0. | 0. | 0. |
| m3 | 0. | 0. | 0. | 0. | 0. | 0. |
| m4 | 0. | 0. | 0. | 0. | 0.001 | 0. |
| m5 | 0. | 0. | 0. | 0. | 0. | 0. |
| m6 | - | - | - | 0. | 0.001 | 0. |
| m7 | 0. | 0. | 0. | 0. | 0. | 0. |
| m8 | 0. | 0. | 0. | 0. | 0. | 0. |
| m9 | - | - | - | 0. | 0. | 0. |
| m10 | - | - | - | 0.002 | 0. | 0. |
| m11 | 0.001 | 0.001 | 0.001 | 0.001 | 0.001 | 0.001 |

## Proof term size (nodes)

| problem | tauto | intuition | firstorder | tauto+classic | meson v1 | meson v2 |
|---|---|---|---|---|---|---|
| p1 | - | - | - | 348 | 224 | 372 |
| p2 | - | - | - | 320 | 114 | 222 |
| p3 | 55 | 55 | 47 | 55 | 120 | 140 |
| p4 | - | - | - | 619 | 224 | 416 |
| p5 | - | - | - | 213 | 219 | 235 |
| p6 | - | - | - | 77 | 68 | 68 |
| p7 | - | - | - | 141 | 80 | 100 |
| p8 | - | - | - | 72 | 103 | 125 |
| p9 | 511 | 511 | 443 | 511 | 264 | 264 |
| p10 | 148 | 148 | 105 | 148 | 397 | 545 |
| p11 | 19 | 19 | 19 | 19 | 90 | 150 |
| p12 | - | - | - | 4314 | 9038 | 4034 |
| p13 | 263 | 263 | 273 | 263 | 420 | 750 |
| p14 | - | - | - | 5927 | 636 | 884 |
| p15 | - | - | - | 617 | 212 | 320 |
| p16 | - | - | - | 160 | 104 | 104 |
| p17 | - | - | - | 45750 | 934 | 1220 |
| m1 | 126 | 126 | 125 | 126 | 214 | 214 |
| m2 | - | - | - | 177 | 77 | 77 |
| m3 | 58 | 58 | 57 | 58 | 156 | 156 |
| m4 | 136 | 136 | 138 | 136 | 315 | 315 |
| m5 | 149 | 149 | 83 | 149 | 282 | 350 |
| m6 | - | - | - | 119 | 179 | 203 |
| m7 | 168 | 168 | 169 | 168 | 209 | 209 |
| m8 | 96 | 96 | 98 | 96 | 258 | 258 |
| m9 | - | - | - | 267 | 165 | 187 |
| m10 | - | - | - | 1236 | 248 | 356 |
| m11 | 655 | 655 | 603 | 655 | 492 | 576 |

## meson: clauses and certificates

| problem | clauses v1 | clauses v2 | cert size v1 | cert size v2 | axioms (v2) |
|---|---|---|---|---|---|
| p1 | 9 | 8 | 2 | 11 | Classical_Prop.classic |
| p2 | 4 | 6 | 1 | 7 | Classical_Prop.classic |
| p3 | 4 | 5 | 1 | 2 | Classical_Prop.classic |
| p4 | 9 | 9 | 2 | 12 | Classical_Prop.classic |
| p5 | 5 | 6 | 3 | 4 | Classical_Prop.classic |
| p6 | 2 | 2 | 1 | 1 | Classical_Prop.classic |
| p7 | 2 | 3 | 1 | 2 | Classical_Prop.classic |
| p8 | 3 | 4 | 1 | 3 | Classical_Prop.classic |
| p9 | 4 | 4 | 6 | 6 | Classical_Prop.classic |
| p10 | 8 | 10 | 9 | 13 | Classical_Prop.classic |
| p11 | 4 | 5 | 1 | 6 | Classical_Prop.classic |
| p12 | 441 | 37 | 33 | 74 | Classical_Prop.classic |
| p13 | 24 | 13 | 4 | 21 | Classical_Prop.classic |
| p14 | 36 | 15 | 6 | 22 | Classical_Prop.classic |
| p15 | 9 | 7 | 2 | 10 | Classical_Prop.classic |
| p16 | 4 | 4 | 1 | 1 | Classical_Prop.classic |
| p17 | 55 | 16 | 6 | 29 | Classical_Prop.classic |
| m1 | 3 | 3 | 2 | 2 | Classical_Prop.classic |
| m2 | 2 | 2 | 1 | 1 | Classical_Prop.classic |
| m3 | 3 | 3 | 2 | 2 | Classical_Prop.classic |
| m4 | 4 | 4 | 3 | 3 | Classical_Prop.classic |
| m5 | 6 | 7 | 6 | 8 | Classical_Prop.classic |
| m6 | 3 | 4 | 3 | 4 | Classical_Prop.classic |
| m7 | 3 | 3 | 2 | 2 | Classical_Prop.classic |
| m8 | 4 | 4 | 4 | 4 | Classical_Prop.classic |
| m9 | 3 | 4 | 1 | 3 | Classical_Prop.classic |
| m10 | 9 | 7 | 2 | 10 | Classical_Prop.classic |
| m11 | 8 | 9 | 8 | 10 | Classical_Prop.classic |

## Summary

- Both versions solve all 28 problems except p12 for v2 within the 10 s
  timeout of the attempts: v2 proves p12 in `bench/MesonProofs.v`, where
  there is no timeout, in about 10.7 s (v1: 2.5 s, `tauto+classic`:
  0.18 s). Each proof has `Classical_Prop.classic` as only axiom.
- The definitional form has fewer clauses where distribution blows up
  (p12: 441 to 37, p17: 55 to 16, p14: 36 to 15) and about as many
  elsewhere, but the proofs are longer: each new atom costs an extension
  step, so the certificates grow (p12: 33 to 74 nodes, p17: 6 to 29,
  p13: 4 to 21) and the iterative deepening has to go deeper. v2 is
  slower than v1 on p12 (2.5 s to more than 10 s), p13 (0.014 to 0.10),
  p14 (0.018 to 0.078) and p17 (0.024 to 0.42), and within 0.01 s of v1
  elsewhere.
- What p12 costs in v1 was measured by timing the two stages of the tactic
  in Elpi: removing the useless clauses (441 to 8) takes 0.27 s, the
  search on the 8 remaining clauses 2.48 s. The cost of v1 on p12 is the
  search, not the number of clauses; with v2 the search on 29 clauses
  takes 10.8 s.
- `Qed` of `meson` takes at most 0.014 s; `tauto+classic` builds large
  terms on the classical problems (p17: 45750 nodes, Qed 0.037 s).

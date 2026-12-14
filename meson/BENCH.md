# meson benchmark

Measured on 2026-12-14 with `sh bench/run.sh` (from `meson/`), Rocq 9.1.1,
rocq-elpi 3.4.0, mathcomp 2.5.0, on an Intel Core Ultra 7 165U laptop
(14 threads) that was running other jobs at the same time (load average
about 4 to 7). Times are in seconds, from the `time` tactic, one run each;
they are noisy and only the order of magnitude is meaningful.

Each attempt is `intros` followed by the tactic under `timeout 10`.
`ok`/`FAIL` is followed by the time of the attempt (a failure is reported
as soon as the tactic gives up; no attempt hit the 10 s timeout).

- `tauto`, `intuition`, `firstorder`: run in a file that does not load
  `Classical_Prop`. They are then intuitionistic. `tauto` decides
  intuitionistic propositional logic, so the problems where it fails are
  the classical ones: p1, p2, p4-p8, p12, p14-p17, m2, m6, m9, m10.
- `tauto+classic`: `tauto` in a file that loads `Classical_Prop` (as
  `meson` does). Rocq's `tauto` then reasons classically and solves all
  the problems.
- `meson`: our tactic; the time includes the search in Elpi and the check
  by `vm_compute`. `meson Qed` is the time of `Qed` (kernel check) in
  `bench/MesonProofs.v`, `cert size` the number of nodes (reductions and
  extensions) of the certificate, `axioms` the output of
  `Print Assumptions` on the lemma.

| problem | tauto | intuition | firstorder | tauto+classic | meson | meson Qed | cert size | axioms |
|---|---|---|---|---|---|---|---|---|
| p1 | FAIL 0.008 | FAIL 0.002 | FAIL 0.001 | ok 0.02 | ok 0.011 | 0.001 | 2 | Classical_Prop.classic |
| p2 | FAIL 0.005 | FAIL 0.001 | FAIL 0.001 | ok 0.015 | ok 0.009 | 0.001 | 1 | Classical_Prop.classic |
| p3 | ok 0.005 | ok 0.001 | ok 0. | ok 0.004 | ok 0.01 | 0. | 1 | Classical_Prop.classic |
| p4 | FAIL 0.006 | FAIL 0.003 | FAIL 0.002 | ok 0.081 | ok 0.011 | 0. | 2 | Classical_Prop.classic |
| p5 | FAIL 0.011 | FAIL 0.003 | FAIL 0.001 | ok 0.008 | ok 0.01 | 0. | 3 | Classical_Prop.classic |
| p6 | FAIL 0.003 | FAIL 0.001 | FAIL 0.001 | ok 0.001 | ok 0.009 | 0. | 1 | Classical_Prop.classic |
| p7 | FAIL 0.004 | FAIL 0.004 | FAIL 0.003 | ok 0.002 | ok 0.009 | 0. | 1 | Classical_Prop.classic |
| p8 | FAIL 0.003 | FAIL 0.001 | FAIL 0. | ok 0.002 | ok 0.01 | 0. | 1 | Classical_Prop.classic |
| p9 | ok 0.06 | ok 0.015 | ok 0.004 | ok 0.013 | ok 0.019 | 0. | 6 | Classical_Prop.classic |
| p10 | ok 0.021 | ok 0.012 | ok 0. | ok 0.004 | ok 0.017 | 0.001 | 9 | Classical_Prop.classic |
| p11 | ok 0.001 | ok 0. | ok 0. | ok 0. | ok 0.009 | 0. | 1 | Classical_Prop.classic |
| p12 | FAIL 0.083 | FAIL 0.048 | FAIL 0.006 | ok 0.16 | ok 2.591 | 0.014 | 33 | Classical_Prop.classic |
| p13 | ok 0.009 | ok 0.012 | ok 0.002 | ok 0.005 | ok 0.014 | 0. | 4 | Classical_Prop.classic |
| p14 | FAIL 0.007 | FAIL 0.019 | FAIL 0.003 | ok 0.205 | ok 0.015 | 0.001 | 6 | Classical_Prop.classic |
| p15 | FAIL 0.002 | FAIL 0.005 | FAIL 0.001 | ok 0.013 | ok 0.01 | 0. | 2 | Classical_Prop.classic |
| p16 | FAIL 0.001 | FAIL 0.002 | FAIL 0. | ok 0.003 | ok 0.009 | 0. | 1 | Classical_Prop.classic |
| p17 | FAIL 0.018 | FAIL 0.029 | FAIL 0.004 | ok 1.284 | ok 0.023 | 0.001 | 6 | Classical_Prop.classic |
| m1 | ok 0.001 | ok 0.001 | ok 0. | ok 0.001 | ok 0.011 | 0. | 2 | Classical_Prop.classic |
| m2 | FAIL 0. | FAIL 0.007 | FAIL 0.002 | ok 0.001 | ok 0.015 | 0. | 1 | Classical_Prop.classic |
| m3 | ok 0.001 | ok 0.001 | ok 0. | ok 0.001 | ok 0.016 | 0. | 2 | Classical_Prop.classic |
| m4 | ok 0. | ok 0.001 | ok 0. | ok 0.001 | ok 0.015 | 0. | 3 | Classical_Prop.classic |
| m5 | ok 0.001 | ok 0.001 | ok 0. | ok 0.001 | ok 0.015 | 0. | 6 | Classical_Prop.classic |
| m6 | FAIL 0.001 | FAIL 0.004 | FAIL 0.003 | ok 0.004 | ok 0.011 | 0. | 3 | Classical_Prop.classic |
| m7 | ok 0.001 | ok 0.002 | ok 0.001 | ok 0.001 | ok 0.011 | 0. | 2 | Classical_Prop.classic |
| m8 | ok 0.007 | ok 0.004 | ok 0.001 | ok 0.003 | ok 0.011 | 0. | 4 | Classical_Prop.classic |
| m9 | FAIL 0.001 | FAIL 0.013 | FAIL 0.01 | ok 0.009 | ok 0.01 | 0. | 1 | Classical_Prop.classic |
| m10 | FAIL 0.009 | FAIL 0.013 | FAIL 0.003 | ok 0.031 | ok 0.011 | 0. | 2 | Classical_Prop.classic |
| m11 | ok 0.004 | ok 0.007 | ok 0.005 | ok 0.004 | ok 0.014 | 0.001 | 8 | Classical_Prop.classic |

Summary: `meson` solves all 28 problems, each with `Classical_Prop.classic`
as only axiom. Without the classical axiom, `tauto`, `intuition` and
`firstorder` fail on the 15 classical problems. With it, `tauto` solves all
of them too, and is faster than `meson` on p12 (0.16 s against 2.6 s),
slower on p17 (1.3 s against 0.02 s). p12 is the hardest problem for
`meson`: its clausal form has 8 useful clauses (out of 441 computed by
distribution) and the certificate needs 33 nodes, found by iterative
deepening.

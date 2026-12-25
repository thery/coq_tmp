# meson benchmark

Measured on 2026-12-14 with `sh bench/run.sh` (from `meson/`), Rocq 9.1.1,
rocq-elpi 3.4.0, mathcomp 2.5.0, on an Intel Core Ultra 7 165U laptop
(14 threads) that was running other jobs at the same time (load average
5 to 6 for the tables below). Times are in seconds; each one is the
median of 3 runs of the whole benchmark. They are noisy: only the order
of magnitude is meaningful. The number of rule tries (extensions tried
by the search), counted with an instrumented copy of the tactic, does not
depend on the load.

## Problems

82 propositional problems, in five families:

- **Pelletier** (`bench/Problems.v`, p1-p17): Pelletier's propositional
  problems 1-17.
- **mathcomp** (`bench/Problems.v`, m1-m11): propositional goals whose
  atoms are mathcomp-style propositions and booleans.
- **Metis** (`bench/Metis.v`, 25 problems): all the propositional problems
  of the 179 of Metis' `src/problems.sml` (J. Hurd, see LITERATURE.md),
  translated by `bench/metis2rocq.ml` (names and comments kept). PROP_1-17
  are Pelletier's 1-17 again (PROP_9 and PROP_10 as Metis writes them).
  The 154 others are first order and listed at the end, for level 2.
- **boot** (`bench/Boot.v`, boot_*, 2 problems): the lemmas of mathcomp
  boot that are propositional tautologies, found by `bench/BootScan.v`
  (below).
- **bool** (`bench/Boot.v`, bool_*, 27 problems): the lemmas of mathcomp
  boot that become propositional tautologies when the boolean connectives
  inside `is_true` are read, found by `bench/BootScan.v` too.

## Summary

Each cell: solved / problems, total time of the attempts (with failures,
up to the 10 s timeout), median time of the solved ones.

| family | tauto | intuition | firstorder | tauto+classic | btauto | meson |
|---|---|---|---|---|---|---|
| Pelletier | 5/17, 0.06 s, 0.004 | 5/17, 0.27 s, 0.004 | 5/17, 0.04 s, 0.001 | 17/17, 1.82 s, 0.006 | 0/17, 0.00 s, - | 17/17, 0.42 s, 0.012 |
| mathcomp | 7/11, 0.03 s, 0.001 | 7/11, 0.15 s, 0.001 | 7/11, 0.04 s, 0. | 11/11, 0.07 s, 0.001 | 0/11, 0.00 s, - | 11/11, 0.16 s, 0.014 |
| Metis | 9/25, 11.79 s, 0.003 | 9/25, 11.77 s, 0.005 | 10/25, 1.89 s, 0. | 24/25, 13.56 s, 0.009 | 0/25, 0.00 s, - | 25/25, 0.80 s, 0.013 |
| boot | 2/2, 0.00 s, 0. | 2/2, 0.00 s, 0. | 2/2, 0.00 s, 0. | 2/2, 0.00 s, 0.001 | 0/2, 0.00 s, - | 2/2, 0.02 s, 0.011 |
| bool | 0/27, 0.00 s, - | 9/27, 0.14 s, 0. | 6/27, 0.02 s, 0. | 0/27, 0.01 s, - | 4/27, 0.00 s, 0. | 27/27, 0.31 s, 0.01 |

- `meson` solves the 82 problems. Axioms of its proofs, per family:
  Pelletier 17 `classic`; mathcomp 7 none (m1, m2, m4, m5, m7, m9, m11,
  whose atoms are all booleans), 4 `classic`; Metis 24 `classic`, 1 none
  (TRUE, no atom); boot 2 `classic`; bool 21 none, 6 `classic` (contraNnot,
  contra_notN, contra_notT, contraPN, contraPT, contraTnot: they have an
  atom in `Prop` besides the booleans). `classic` is the only axiom ever
  used.
- `tauto+classic` solves 54 of the 55 non-bool problems (it times out on
  metis_ALL_3_CLAUSES, which firstorder solves in 1.7 s and meson in
  0.04 s) and none of the bool ones (it does not read `&&`, `~~`, ...).
  The intuitionistic `tauto`, `intuition` and `firstorder` fail on the
  classical problems; `intuition` solves 9 bool lemmas, `firstorder` 6.
- `btauto` (after `unfold is_true`) proves boolean equalities with no
  hypothesis: 4 of the bool lemmas (isT, is_true_true, orbT, orTb); it
  does not support `==>` (implybb, implybT, implyFb fail) nor hypotheses.
- Compared with the version before the boolean connectives (meson_split
  table below, load 2.5 to 4): Pelletier 0.38 to 0.42 s, mathcomp 0.12 to
  0.16 s, Metis 0.97 to 0.80 s; differences of this size are noise here.
- The same problem can differ by 0.1 s from one run to the other (p12
  and metis_PROP_12 are the same formula): differences under that are
  noise.

## meson_split

`meson_split n` (README) splits disjunctive hypotheses by ordinary case
analysis before calling `meson` on each case (the checker is unchanged).
Measured with `TACTICS="meson split1 split2 split8" sh bench/run.sh`
(load average 2.5 to 4, lower than for the tables below), medians of 3;
rule tries counted with an instrumented copy (sum over the cases); every
proof has `Classical_Prop.classic` as only axiom.

| family | | meson | meson_split 1 | meson_split 2 | meson_split 8 |
|---|---|---|---|---|---|
| Pelletier (17) | time | 0.38 s | 0.32 s | 0.33 s | 1.23 s |
| | rule tries | 576 | 1003 | 229 | 268 |
| | term size | 10487 | 13213 | 17219 | 61063 |
| mathcomp (11) | time | 0.12 s | 0.19 s | 0.21 s | 0.39 s |
| | rule tries | 78 | 37 | 41 | 69 |
| | term size | 2547 | 8493 | 10882 | 20518 |
| Metis (25) | time | 0.97 s | 0.78 s | 0.65 s | 5.26 s |
| | rule tries | 1840 | 2869 | 1255 | 1176 |
| | term size | 25819 | 26254 | 35338 | 302808 |
| boot (2) | time | 0.02 s | 0.03 s | 0.03 s | 0.03 s |

All four solve the 55 problems (time: total of the attempts; term size:
total of the proof terms). Where they differ (times in s, rule tries in
parentheses):

| problem | meson | meson_split 1 | meson_split 2 | meson_split 8 |
|---|---|---|---|---|
| p12, metis_PROP_12 | 0.20-0.30 (437) | 0.08 (873) | 0.04-0.06 (148) | 0.63-0.68 (151) |
| metis_XOR_ASSOC | 0.32 (436) | 0.23 (873) | 0.07 (430) | 0.68 (148) |
| metis_SPLIT_NOT_IFF | 0.05 (14) | 0.02 (28) | 0.03 (11) | 0.07 (20) |
| p10 | 0.014 (68) | 0.018 (11) | 0.024 (13) | 0.10 (24) |
| m11 | 0.014 (39) | 0.03 (8) | 0.04 (9) | 0.18 (32) |
| metis_ALL_3_CLAUSES | 0.04 (456) | 0.06 (704) | 0.06 (357) | 1.47 (426) |
| metis_BAD_CONNECTIONS | 0.03 (397) | 0.11 (245) | 0.05 (212) | 1.75 (296) |

- One or two splits help on the problems whose negated goal is a
  negated equivalence (p12, XOR_ASSOC, SPLIT_NOT_IFF: the split
  removes the distribution of the 441 clauses), and cost a few ms
  elsewhere (one more Rocq goal and meson call per case).
- 8 splits (HOL Light's default) are slower everywhere a split
  happens: up to 2^8 cases, each with its own meson call and certificate
  (proof terms up to 100 times larger). The default of meson_split is 2 (best total on Pelletier
  and Metis, small terms), not HOL Light's 8.

## Columns

- `tauto`, `intuition`, `firstorder`, `btauto`: run in a file that does
  not load `Classical_Prop`. The first three are then intuitionistic.
  `btauto` is `unfold is_true; btauto` (it proves equalities between
  booleans).
- `tauto+classic`: `tauto` in a file that loads `Classical_Prop` (as
  `meson` does). Rocq's `tauto` then reasons classically.
- `meson`: the time includes the search in Elpi and the check by
  `vm_compute`.
**Attempts.** `intros`, then the tactic under `timeout 10`. `ok`/`FAIL`
is followed by the time of the attempt (a failure is reported as soon as
the tactic gives up, or at the 10 s timeout: `FAIL 10.`).

**Qed.** Every problem a tactic solved is proved again in a lemma and
`Time Qed` gives the time the kernel takes to check the proof term (for
`meson` too).

**Proof term size.** The number of nodes of the body of the lemma after
`Qed`, counted by `bench/TermSize.v` without unfolding any constant: each
application (plus its head and its arguments), `fun`, `forall`, `let`,
`fix`, `match` (plus its scrutinee, return type and branches), constant,
inductive type, constructor, sort, bound variable and primitive value
counts 1; casts are not counted (Elpi does not represent them). The term
of `meson` is small because the work is done by computation in the
kernel: the term is `meson_bool benv f c` or `meson_sound env benv f c` applied to a proof of
`mcheck f c = true` by reflexivity (`c` is the certificate), that is the atoms, the formula and
the certificate; the clauses and the check are computed at `Qed`, whose
time is in the previous table.

**Axioms.** The output of `Print Assumptions` (`none`: closed).

**meson.** `clauses`: the number of clauses of `cnf false false f`; `cert
size`: the number of nodes (reductions and extensions) of the
certificate (all the tableaux of a proof with splits).

## Tables

### Attempts (status, median time)

| problem | tauto | intuition | firstorder | tauto+classic | btauto | meson |
|---|---|---|---|---|---|---|
| p1 | FAIL 0.002 | FAIL 0.015 | FAIL 0.001 | ok 0.006 | FAIL 0. | ok 0.012 |
| p2 | FAIL 0.001 | FAIL 0.009 | FAIL 0.001 | ok 0.005 | FAIL 0. | ok 0.011 |
| p3 | ok 0.001 | ok 0.001 | ok 0. | ok 0.001 | FAIL 0. | ok 0.016 |
| p4 | FAIL 0.001 | FAIL 0.023 | FAIL 0.002 | ok 0.011 | FAIL 0. | ok 0.011 |
| p5 | FAIL 0.002 | FAIL 0.004 | FAIL 0. | ok 0.007 | FAIL 0. | ok 0.011 |
| p6 | FAIL 0. | FAIL 0.011 | FAIL 0.002 | ok 0.001 | FAIL 0. | ok 0.01 |
| p7 | FAIL 0.001 | FAIL 0.03 | FAIL 0.005 | ok 0.002 | FAIL 0. | ok 0.01 |
| p8 | FAIL 0. | FAIL 0.001 | FAIL 0. | ok 0.002 | FAIL 0. | ok 0.01 |
| p9 | ok 0.014 | ok 0.013 | ok 0.002 | ok 0.013 | FAIL 0. | ok 0.012 |
| p10 | ok 0.004 | ok 0.004 | ok 0.001 | ok 0.004 | FAIL 0. | ok 0.014 |
| p11 | ok 0. | ok 0. | ok 0. | ok 0. | FAIL 0. | ok 0.015 |
| p12 | FAIL 0.015 | FAIL 0.035 | FAIL 0.005 | ok 0.32 | FAIL 0. | ok 0.21 |
| p13 | ok 0.005 | ok 0.006 | ok 0.001 | ok 0.006 | FAIL 0. | ok 0.015 |
| p14 | FAIL 0.005 | FAIL 0.032 | FAIL 0.006 | ok 0.211 | FAIL 0. | ok 0.015 |
| p15 | FAIL 0.001 | FAIL 0.015 | FAIL 0.002 | ok 0.01 | FAIL 0. | ok 0.011 |
| p16 | FAIL 0. | FAIL 0.002 | FAIL 0. | ok 0.003 | FAIL 0. | ok 0.016 |
| p17 | FAIL 0.01 | FAIL 0.066 | FAIL 0.014 | ok 1.22 | FAIL 0. | ok 0.024 |
| m1 | ok 0.001 | ok 0.001 | ok 0. | ok 0.001 | FAIL 0. | ok 0.014 |
| m2 | FAIL 0. | FAIL 0.042 | FAIL 0.01 | ok 0.001 | FAIL 0. | ok 0.016 |
| m3 | ok 0.001 | ok 0.001 | ok 0. | ok 0.001 | FAIL 0. | ok 0.013 |
| m4 | ok 0. | ok 0. | ok 0. | ok 0. | FAIL 0. | ok 0.019 |
| m5 | ok 0.001 | ok 0.001 | ok 0. | ok 0.022 | FAIL 0. | ok 0.013 |
| m6 | FAIL 0.001 | FAIL 0.02 | FAIL 0.005 | ok 0.004 | FAIL 0. | ok 0.011 |
| m7 | ok 0.001 | ok 0.001 | ok 0. | ok 0.001 | FAIL 0. | ok 0.011 |
| m8 | ok 0.001 | ok 0.001 | ok 0. | ok 0.001 | FAIL 0. | ok 0.015 |
| m9 | FAIL 0.001 | FAIL 0.054 | FAIL 0.012 | ok 0.003 | FAIL 0. | ok 0.016 |
| m10 | FAIL 0.019 | FAIL 0.03 | FAIL 0.005 | ok 0.028 | FAIL 0. | ok 0.012 |
| m11 | ok 0.005 | ok 0.004 | ok 0.003 | ok 0.004 | FAIL 0. | ok 0.016 |
| metis_TRUE | ok 0. | ok 0. | ok 0. | ok 0. | FAIL 0. | ok 0.01 |
| metis_PROP_1 | FAIL 0.002 | FAIL 0.01 | FAIL 0.001 | ok 0.009 | FAIL 0. | ok 0.012 |
| metis_PROP_2 | FAIL 0.001 | FAIL 0.008 | FAIL 0.001 | ok 0.004 | FAIL 0. | ok 0.01 |
| metis_PROP_3 | ok 0.001 | ok 0.001 | ok 0. | ok 0.001 | FAIL 0. | ok 0.015 |
| metis_PROP_4 | FAIL 0.001 | FAIL 0.021 | FAIL 0.002 | ok 0.01 | FAIL 0. | ok 0.011 |
| metis_PROP_5 | FAIL 0.002 | FAIL 0.003 | FAIL 0. | ok 0.007 | FAIL 0. | ok 0.011 |
| metis_PROP_6 | FAIL 0. | FAIL 0.012 | FAIL 0.001 | ok 0.001 | FAIL 0. | ok 0.01 |
| metis_PROP_7 | FAIL 0.001 | FAIL 0.024 | FAIL 0.004 | ok 0.002 | FAIL 0. | ok 0.01 |
| metis_PROP_8 | FAIL 0. | FAIL 0.001 | FAIL 0. | ok 0.002 | FAIL 0. | ok 0.01 |
| metis_PROP_9 | ok 0.014 | ok 0.015 | ok 0.002 | ok 0.013 | FAIL 0. | ok 0.012 |
| metis_PROP_10 | ok 0.003 | ok 0.005 | ok 0. | ok 0.003 | FAIL 0. | ok 0.013 |
| metis_PROP_11 | ok 0. | ok 0. | ok 0. | ok 0.027 | FAIL 0. | ok 0.013 |
| metis_PROP_12 | FAIL 0.187 | FAIL 0.028 | FAIL 0.004 | ok 0.136 | FAIL 0. | ok 0.185 |
| metis_PROP_13 | ok 0.006 | ok 0.008 | ok 0.001 | ok 0.006 | FAIL 0. | ok 0.015 |
| metis_PROP_14 | FAIL 0.005 | FAIL 0.031 | FAIL 0.006 | ok 0.574 | FAIL 0. | ok 0.015 |
| metis_PROP_15 | FAIL 0.001 | FAIL 0.013 | FAIL 0.002 | ok 0.017 | FAIL 0. | ok 0.012 |
| metis_PROP_16 | FAIL 0. | FAIL 0.001 | FAIL 0. | ok 0.005 | FAIL 0. | ok 0.015 |
| metis_PROP_17 | FAIL 0.01 | FAIL 0.07 | FAIL 0.01 | ok 1.194 | FAIL 0. | ok 0.023 |
| metis_MATHS4_EXAMPLE | FAIL 0.003 | FAIL 0.012 | FAIL 0.003 | ok 0.009 | FAIL 0. | ok 0.012 |
| metis_LOGICPROOF_1996 | FAIL 0.003 | FAIL 0.02 | FAIL 0.002 | ok 0.014 | FAIL 0. | ok 0.012 |
| metis_XOR_ASSOC | ok 0.054 | ok 0.053 | ok 0.01 | ok 0.055 | FAIL 0. | ok 0.265 |
| metis_ALL_3_CLAUSES | FAIL 10. | FAIL 10. | ok 1.697 | FAIL 10. | FAIL 0. | ok 0.052 |
| metis_CLAUSE_SIMP | ok 0.001 | ok 0.002 | ok 0. | ok 0.001 | FAIL 0. | ok 0.016 |
| metis_SPLIT_NOT_IFF | FAIL 0.009 | FAIL 0.008 | FAIL 0.001 | ok 0.033 | FAIL 0. | ok 0.014 |
| metis_BAD_CONNECTIONS | ok 1.487 | ok 1.421 | ok 0.141 | ok 1.437 | FAIL 0. | ok 0.028 |
| bool_eqtype_predU1r | FAIL 0. | ok 0.002 | FAIL 0.001 | FAIL 0.001 | FAIL 0. | ok 0.015 |
| bool_ssrbool_contra | FAIL 0. | FAIL 0.009 | FAIL 0.001 | FAIL 0. | FAIL 0. | ok 0.012 |
| bool_ssrbool_contraL | FAIL 0. | FAIL 0.009 | FAIL 0.001 | FAIL 0.001 | FAIL 0. | ok 0.015 |
| bool_ssrbool_contraLR | FAIL 0. | FAIL 0.007 | FAIL 0.001 | FAIL 0.001 | FAIL 0. | ok 0.011 |
| bool_ssrbool_contraNN | FAIL 0. | FAIL 0.009 | FAIL 0.001 | FAIL 0.001 | FAIL 0. | ok 0.01 |
| bool_ssrbool_contraNnot | FAIL 0. | FAIL 0.009 | FAIL 0.001 | FAIL 0.003 | FAIL 0. | ok 0.01 |
| boot_ssrbool_contra_not | ok 0. | ok 0. | ok 0. | ok 0.001 | FAIL 0. | ok 0.011 |
| bool_ssrbool_contra_notN | FAIL 0. | FAIL 0.011 | FAIL 0.001 | FAIL 0.001 | FAIL 0. | ok 0.01 |
| bool_ssrbool_contra_notT | FAIL 0. | FAIL 0.007 | FAIL 0.001 | FAIL 0.001 | FAIL 0. | ok 0.011 |
| bool_ssrbool_contraNT | FAIL 0. | FAIL 0.005 | FAIL 0.001 | FAIL 0. | FAIL 0. | ok 0.011 |
| bool_ssrbool_contraPN | FAIL 0. | ok 0.002 | FAIL 0.001 | FAIL 0.001 | FAIL 0. | ok 0.01 |
| boot_ssrbool_contraPnot | ok 0. | ok 0. | ok 0. | ok 0.001 | FAIL 0. | ok 0.011 |
| bool_ssrbool_contraPT | FAIL 0. | FAIL 0.006 | FAIL 0.001 | FAIL 0. | FAIL 0. | ok 0.014 |
| bool_ssrbool_contraR | FAIL 0. | FAIL 0.005 | FAIL 0.001 | FAIL 0.001 | FAIL 0. | ok 0.011 |
| bool_ssrbool_contraT | FAIL 0. | FAIL 0.006 | FAIL 0.001 | FAIL 0. | FAIL 0. | ok 0.014 |
| bool_ssrbool_contraTN | FAIL 0. | FAIL 0.008 | FAIL 0.001 | FAIL 0. | FAIL 0. | ok 0.016 |
| bool_ssrbool_contraTnot | FAIL 0. | FAIL 0.008 | FAIL 0.003 | FAIL 0.001 | FAIL 0. | ok 0.011 |
| bool_ssrbool_contraTT | FAIL 0. | FAIL 0.005 | FAIL 0.001 | FAIL 0. | FAIL 0. | ok 0.016 |
| bool_ssrbool_implybb | FAIL 0. | FAIL 0.005 | FAIL 0.001 | FAIL 0. | FAIL 0. | ok 0.01 |
| bool_ssrbool_implybT | FAIL 0. | FAIL 0.006 | FAIL 0.001 | FAIL 0. | FAIL 0. | ok 0.009 |
| bool_ssrbool_implyFb | FAIL 0. | ok 0. | ok 0. | FAIL 0. | FAIL 0. | ok 0.009 |
| bool_ssrbool_isT | FAIL 0. | ok 0. | ok 0. | FAIL 0. | ok 0. | ok 0.009 |
| bool_ssrbool_is_true_true | FAIL 0. | ok 0. | ok 0. | FAIL 0. | ok 0. | ok 0.009 |
| bool_ssrbool_negbNE | FAIL 0. | FAIL 0.005 | FAIL 0.001 | FAIL 0. | FAIL 0. | ok 0.01 |
| bool_ssrbool_not_false_is_true | FAIL 0. | ok 0. | ok 0. | FAIL 0.001 | FAIL 0. | ok 0.009 |
| bool_ssrbool_notF | FAIL 0. | ok 0. | ok 0. | FAIL 0. | FAIL 0. | ok 0.009 |
| bool_ssrbool_orbT | FAIL 0. | ok 0.002 | FAIL 0.001 | FAIL 0. | ok 0. | ok 0.009 |
| bool_ssrbool_orTb | FAIL 0. | ok 0. | ok 0. | FAIL 0. | ok 0. | ok 0.015 |
| bool_ssrbool_wlog_neg | FAIL 0. | FAIL 0.01 | FAIL 0.001 | FAIL 0. | FAIL 0. | ok 0.01 |

### Qed (median time)

| problem | tauto | intuition | firstorder | tauto+classic | btauto | meson |
|---|---|---|---|---|---|---|
| p1 | - | - | - | 0. | - | 0. |
| p2 | - | - | - | 0. | - | 0. |
| p3 | 0. | 0. | 0. | 0. | - | 0. |
| p4 | - | - | - | 0.001 | - | 0. |
| p5 | - | - | - | 0. | - | 0. |
| p6 | - | - | - | 0. | - | 0. |
| p7 | - | - | - | 0. | - | 0. |
| p8 | - | - | - | 0. | - | 0. |
| p9 | 0.001 | 0. | 0.001 | 0.001 | - | 0. |
| p10 | 0. | 0. | 0. | 0. | - | 0. |
| p11 | 0. | 0. | 0. | 0. | - | 0. |
| p12 | - | - | - | 0.008 | - | 0.018 |
| p13 | 0. | 0. | 0. | 0.001 | - | 0.001 |
| p14 | - | - | - | 0.041 | - | 0.001 |
| p15 | - | - | - | 0.001 | - | 0. |
| p16 | - | - | - | 0. | - | 0. |
| p17 | - | - | - | 0.055 | - | 0.001 |
| m1 | 0. | 0. | 0. | 0. | - | 0. |
| m2 | - | - | - | 0. | - | 0. |
| m3 | 0. | 0. | 0. | 0. | - | 0. |
| m4 | 0. | 0. | 0. | 0. | - | 0. |
| m5 | 0. | 0. | 0. | 0. | - | 0. |
| m6 | - | - | - | 0. | - | 0. |
| m7 | 0. | 0. | 0. | 0. | - | 0. |
| m8 | 0. | 0. | 0. | 0. | - | 0. |
| m9 | - | - | - | 0.001 | - | 0. |
| m10 | - | - | - | 0.002 | - | 0. |
| m11 | 0.001 | 0.001 | 0.001 | 0.002 | - | 0.001 |
| metis_TRUE | 0. | 0. | 0. | 0. | - | 0. |
| metis_PROP_1 | - | - | - | 0. | - | 0. |
| metis_PROP_2 | - | - | - | 0. | - | 0. |
| metis_PROP_3 | 0. | 0. | 0. | 0. | - | 0. |
| metis_PROP_4 | - | - | - | 0.001 | - | 0. |
| metis_PROP_5 | - | - | - | 0. | - | 0. |
| metis_PROP_6 | - | - | - | 0. | - | 0. |
| metis_PROP_7 | - | - | - | 0. | - | 0. |
| metis_PROP_8 | - | - | - | 0. | - | 0. |
| metis_PROP_9 | 0. | 0. | 0.001 | 0.001 | - | 0. |
| metis_PROP_10 | 0. | 0. | 0. | 0. | - | 0. |
| metis_PROP_11 | 0. | 0. | 0. | 0. | - | 0. |
| metis_PROP_12 | - | - | - | 0.009 | - | 0.016 |
| metis_PROP_13 | 0. | 0. | 0. | 0. | - | 0.001 |
| metis_PROP_14 | - | - | - | 0.009 | - | 0.001 |
| metis_PROP_15 | - | - | - | 0.001 | - | 0. |
| metis_PROP_16 | - | - | - | 0. | - | 0. |
| metis_PROP_17 | - | - | - | 0.039 | - | 0.002 |
| metis_MATHS4_EXAMPLE | - | - | - | 0. | - | 0.001 |
| metis_LOGICPROOF_1996 | - | - | - | 0. | - | 0.001 |
| metis_XOR_ASSOC | 0.003 | 0.003 | 0.005 | 0.003 | - | 0.021 |
| metis_ALL_3_CLAUSES | - | - | 0.148 | - | - | 0.001 |
| metis_CLAUSE_SIMP | 0. | 0. | 0. | 0. | - | 0. |
| metis_SPLIT_NOT_IFF | - | - | - | 0.002 | - | 0.001 |
| metis_BAD_CONNECTIONS | 0.037 | 0.041 | 0.022 | 0.02 | - | 0.001 |
| bool_eqtype_predU1r | - | 0. | - | - | - | 0. |
| bool_ssrbool_contra | - | - | - | - | - | 0. |
| bool_ssrbool_contraL | - | - | - | - | - | 0. |
| bool_ssrbool_contraLR | - | - | - | - | - | 0. |
| bool_ssrbool_contraNN | - | - | - | - | - | 0. |
| bool_ssrbool_contraNnot | - | - | - | - | - | 0. |
| boot_ssrbool_contra_not | 0. | 0. | 0. | 0. | - | 0. |
| bool_ssrbool_contra_notN | - | - | - | - | - | 0. |
| bool_ssrbool_contra_notT | - | - | - | - | - | 0. |
| bool_ssrbool_contraNT | - | - | - | - | - | 0. |
| bool_ssrbool_contraPN | - | 0. | - | - | - | 0. |
| boot_ssrbool_contraPnot | 0. | 0. | 0. | 0. | - | 0. |
| bool_ssrbool_contraPT | - | - | - | - | - | 0. |
| bool_ssrbool_contraR | - | - | - | - | - | 0. |
| bool_ssrbool_contraT | - | - | - | - | - | 0. |
| bool_ssrbool_contraTN | - | - | - | - | - | 0. |
| bool_ssrbool_contraTnot | - | - | - | - | - | 0. |
| bool_ssrbool_contraTT | - | - | - | - | - | 0. |
| bool_ssrbool_implybb | - | - | - | - | - | 0. |
| bool_ssrbool_implybT | - | - | - | - | - | 0. |
| bool_ssrbool_implyFb | - | 0. | 0. | - | - | 0. |
| bool_ssrbool_isT | - | 0. | 0. | - | 0. | 0. |
| bool_ssrbool_is_true_true | - | 0. | 0. | - | 0. | 0. |
| bool_ssrbool_negbNE | - | - | - | - | - | 0. |
| bool_ssrbool_not_false_is_true | - | 0. | 0. | - | - | 0. |
| bool_ssrbool_notF | - | 0. | 0. | - | - | 0. |
| bool_ssrbool_orbT | - | 0. | - | - | 0. | 0. |
| bool_ssrbool_orTb | - | 0. | 0. | - | 0. | 0. |
| bool_ssrbool_wlog_neg | - | - | - | - | - | 0. |

### Proof term size (nodes)

| problem | tauto | intuition | firstorder | tauto+classic | btauto | meson |
|---|---|---|---|---|---|---|
| p1 | - | - | - | 348 | - | 227 |
| p2 | - | - | - | 320 | - | 117 |
| p3 | 55 | 55 | 47 | 55 | - | 123 |
| p4 | - | - | - | 619 | - | 227 |
| p5 | - | - | - | 213 | - | 222 |
| p6 | - | - | - | 77 | - | 71 |
| p7 | - | - | - | 141 | - | 83 |
| p8 | - | - | - | 72 | - | 106 |
| p9 | 511 | 511 | 443 | 511 | - | 267 |
| p10 | 148 | 148 | 105 | 148 | - | 400 |
| p11 | 19 | 19 | 19 | 19 | - | 93 |
| p12 | - | - | - | 4314 | - | 6451 |
| p13 | 263 | 263 | 273 | 263 | - | 423 |
| p14 | - | - | - | 5927 | - | 523 |
| p15 | - | - | - | 617 | - | 215 |
| p16 | - | - | - | 160 | - | 107 |
| p17 | - | - | - | 45750 | - | 883 |
| m1 | 126 | 126 | 125 | 126 | - | 226 |
| m2 | - | - | - | 177 | - | 83 |
| m3 | 58 | 58 | 57 | 58 | - | 159 |
| m4 | 136 | 136 | 138 | 136 | - | 333 |
| m5 | 149 | 149 | 83 | 149 | - | 290 |
| m6 | - | - | - | 119 | - | 176 |
| m7 | 168 | 168 | 169 | 168 | - | 221 |
| m8 | 96 | 96 | 98 | 96 | - | 261 |
| m9 | - | - | - | 267 | - | 177 |
| m10 | - | - | - | 1236 | - | 251 |
| m11 | 655 | 655 | 603 | 655 | - | 506 |
| metis_TRUE | 4 | 4 | 4 | 4 | - | 26 |
| metis_PROP_1 | - | - | - | 348 | - | 227 |
| metis_PROP_2 | - | - | - | 320 | - | 117 |
| metis_PROP_3 | 55 | 55 | 47 | 55 | - | 123 |
| metis_PROP_4 | - | - | - | 619 | - | 227 |
| metis_PROP_5 | - | - | - | 213 | - | 222 |
| metis_PROP_6 | - | - | - | 77 | - | 71 |
| metis_PROP_7 | - | - | - | 141 | - | 83 |
| metis_PROP_8 | - | - | - | 72 | - | 106 |
| metis_PROP_9 | 511 | 511 | 443 | 511 | - | 233 |
| metis_PROP_10 | 201 | 201 | 163 | 201 | - | 354 |
| metis_PROP_11 | 19 | 19 | 19 | 19 | - | 93 |
| metis_PROP_12 | - | - | - | 4314 | - | 6451 |
| metis_PROP_13 | 263 | 263 | 273 | 263 | - | 423 |
| metis_PROP_14 | - | - | - | 5927 | - | 523 |
| metis_PROP_15 | - | - | - | 617 | - | 215 |
| metis_PROP_16 | - | - | - | 160 | - | 107 |
| metis_PROP_17 | - | - | - | 45750 | - | 883 |
| metis_MATHS4_EXAMPLE | - | - | - | 153 | - | 273 |
| metis_LOGICPROOF_1996 | - | - | - | 238 | - | 249 |
| metis_XOR_ASSOC | 2278 | 2278 | 2501 | 2278 | - | 12299 |
| metis_ALL_3_CLAUSES | - | - | 162987 | - | - | 873 |
| metis_CLAUSE_SIMP | 54 | 54 | 55 | 54 | - | 198 |
| metis_SPLIT_NOT_IFF | - | - | - | 1838 | - | 575 |
| metis_BAD_CONNECTIONS | 18275 | 18275 | 12563 | 18275 | - | 940 |
| bool_eqtype_predU1r | - | 68 | - | - | - | 111 |
| bool_ssrbool_contra | - | - | - | - | - | 160 |
| bool_ssrbool_contraL | - | - | - | - | - | 160 |
| bool_ssrbool_contraLR | - | - | - | - | - | 162 |
| bool_ssrbool_contraNN | - | - | - | - | - | 160 |
| bool_ssrbool_contraNnot | - | - | - | - | - | 145 |
| boot_ssrbool_contra_not | 36 | 36 | 35 | 36 | - | 141 |
| bool_ssrbool_contra_notN | - | - | - | - | - | 143 |
| bool_ssrbool_contra_notT | - | - | - | - | - | 145 |
| bool_ssrbool_contraNT | - | - | - | - | - | 162 |
| bool_ssrbool_contraPN | - | 53 | - | - | - | 143 |
| boot_ssrbool_contraPnot | 38 | 38 | 37 | 38 | - | 141 |
| bool_ssrbool_contraPT | - | - | - | - | - | 145 |
| bool_ssrbool_contraR | - | - | - | - | - | 162 |
| bool_ssrbool_contraT | - | - | - | - | - | 97 |
| bool_ssrbool_contraTN | - | - | - | - | - | 160 |
| bool_ssrbool_contraTnot | - | - | - | - | - | 145 |
| bool_ssrbool_contraTT | - | - | - | - | - | 162 |
| bool_ssrbool_implybb | - | - | - | - | - | 66 |
| bool_ssrbool_implybT | - | - | - | - | - | 50 |
| bool_ssrbool_implyFb | - | 14 | 9 | - | - | 46 |
| bool_ssrbool_isT | - | 9 | 7 | - | 39 | 30 |
| bool_ssrbool_is_true_true | - | 9 | 7 | - | 39 | 30 |
| bool_ssrbool_negbNE | - | - | - | - | - | 91 |
| bool_ssrbool_not_false_is_true | - | 20 | 17 | - | - | 36 |
| bool_ssrbool_notF | - | 20 | 17 | - | - | 36 |
| bool_ssrbool_orbT | - | 25 | - | - | 58 | 50 |
| bool_ssrbool_orTb | - | 14 | 9 | - | 58 | 46 |
| bool_ssrbool_wlog_neg | - | - | - | - | - | 101 |

### Axioms

| problem | tauto | intuition | firstorder | tauto+classic | btauto | meson |
|---|---|---|---|---|---|---|
| p1 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| p2 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| p3 | none | none | none | none | - | Classical_Prop.classic |
| p4 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| p5 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| p6 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| p7 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| p8 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| p9 | none | none | none | none | - | Classical_Prop.classic |
| p10 | none | none | none | none | - | Classical_Prop.classic |
| p11 | none | none | none | none | - | Classical_Prop.classic |
| p12 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| p13 | none | none | none | none | - | Classical_Prop.classic |
| p14 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| p15 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| p16 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| p17 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| m1 | none | none | none | none | - | none |
| m2 | - | - | - | Classical_Prop.classic | - | none |
| m3 | none | none | none | none | - | Classical_Prop.classic |
| m4 | none | none | none | none | - | none |
| m5 | none | none | none | none | - | none |
| m6 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| m7 | none | none | none | none | - | none |
| m8 | none | none | none | none | - | Classical_Prop.classic |
| m9 | - | - | - | Classical_Prop.classic | - | none |
| m10 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| m11 | none | none | none | none | - | none |
| metis_TRUE | none | none | none | none | - | none |
| metis_PROP_1 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| metis_PROP_2 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| metis_PROP_3 | none | none | none | none | - | Classical_Prop.classic |
| metis_PROP_4 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| metis_PROP_5 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| metis_PROP_6 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| metis_PROP_7 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| metis_PROP_8 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| metis_PROP_9 | none | none | none | none | - | Classical_Prop.classic |
| metis_PROP_10 | none | none | none | none | - | Classical_Prop.classic |
| metis_PROP_11 | none | none | none | none | - | Classical_Prop.classic |
| metis_PROP_12 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| metis_PROP_13 | none | none | none | none | - | Classical_Prop.classic |
| metis_PROP_14 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| metis_PROP_15 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| metis_PROP_16 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| metis_PROP_17 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| metis_MATHS4_EXAMPLE | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| metis_LOGICPROOF_1996 | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| metis_XOR_ASSOC | none | none | none | none | - | Classical_Prop.classic |
| metis_ALL_3_CLAUSES | - | - | none | - | - | Classical_Prop.classic |
| metis_CLAUSE_SIMP | none | none | none | none | - | Classical_Prop.classic |
| metis_SPLIT_NOT_IFF | - | - | - | Classical_Prop.classic | - | Classical_Prop.classic |
| metis_BAD_CONNECTIONS | none | none | none | none | - | Classical_Prop.classic |
| bool_eqtype_predU1r | - | none | - | - | - | none |
| bool_ssrbool_contra | - | - | - | - | - | none |
| bool_ssrbool_contraL | - | - | - | - | - | none |
| bool_ssrbool_contraLR | - | - | - | - | - | none |
| bool_ssrbool_contraNN | - | - | - | - | - | none |
| bool_ssrbool_contraNnot | - | - | - | - | - | Classical_Prop.classic |
| boot_ssrbool_contra_not | none | none | none | none | - | Classical_Prop.classic |
| bool_ssrbool_contra_notN | - | - | - | - | - | Classical_Prop.classic |
| bool_ssrbool_contra_notT | - | - | - | - | - | Classical_Prop.classic |
| bool_ssrbool_contraNT | - | - | - | - | - | none |
| bool_ssrbool_contraPN | - | none | - | - | - | Classical_Prop.classic |
| boot_ssrbool_contraPnot | none | none | none | none | - | Classical_Prop.classic |
| bool_ssrbool_contraPT | - | - | - | - | - | Classical_Prop.classic |
| bool_ssrbool_contraR | - | - | - | - | - | none |
| bool_ssrbool_contraT | - | - | - | - | - | none |
| bool_ssrbool_contraTN | - | - | - | - | - | none |
| bool_ssrbool_contraTnot | - | - | - | - | - | Classical_Prop.classic |
| bool_ssrbool_contraTT | - | - | - | - | - | none |
| bool_ssrbool_implybb | - | - | - | - | - | none |
| bool_ssrbool_implybT | - | - | - | - | - | none |
| bool_ssrbool_implyFb | - | none | none | - | - | none |
| bool_ssrbool_isT | - | none | none | - | none | none |
| bool_ssrbool_is_true_true | - | none | none | - | none | none |
| bool_ssrbool_negbNE | - | - | - | - | - | none |
| bool_ssrbool_not_false_is_true | - | none | none | - | - | none |
| bool_ssrbool_notF | - | none | none | - | - | none |
| bool_ssrbool_orbT | - | none | - | - | none | none |
| bool_ssrbool_orTb | - | none | none | - | none | none |
| bool_ssrbool_wlog_neg | - | - | - | - | - | none |

### meson: clauses and certificates

| problem | clauses | cert size |
|---|---|---|
| p1 | 9 | 2 |
| p2 | 4 | 1 |
| p3 | 4 | 1 |
| p4 | 9 | 2 |
| p5 | 5 | 3 |
| p6 | 2 | 1 |
| p7 | 2 | 1 |
| p8 | 3 | 1 |
| p9 | 4 | 6 |
| p10 | 8 | 9 |
| p11 | 4 | 1 |
| p12 | 441 | 23 |
| p13 | 24 | 4 |
| p14 | 36 | 5 |
| p15 | 9 | 2 |
| p16 | 4 | 1 |
| p17 | 55 | 6 |
| m1 | 3 | 2 |
| m2 | 2 | 1 |
| m3 | 3 | 2 |
| m4 | 4 | 3 |
| m5 | 6 | 5 |
| m6 | 3 | 3 |
| m7 | 3 | 2 |
| m8 | 4 | 4 |
| m9 | 3 | 1 |
| m10 | 9 | 2 |
| m11 | 8 | 7 |
| metis_TRUE | 1 | 0 |
| metis_PROP_1 | 9 | 2 |
| metis_PROP_2 | 4 | 1 |
| metis_PROP_3 | 4 | 1 |
| metis_PROP_4 | 9 | 2 |
| metis_PROP_5 | 5 | 3 |
| metis_PROP_6 | 2 | 1 |
| metis_PROP_7 | 2 | 1 |
| metis_PROP_8 | 3 | 1 |
| metis_PROP_9 | 4 | 3 |
| metis_PROP_10 | 9 | 6 |
| metis_PROP_11 | 4 | 1 |
| metis_PROP_12 | 441 | 23 |
| metis_PROP_13 | 24 | 4 |
| metis_PROP_14 | 36 | 5 |
| metis_PROP_15 | 9 | 2 |
| metis_PROP_16 | 4 | 1 |
| metis_PROP_17 | 55 | 6 |
| metis_MATHS4_EXAMPLE | 5 | 3 |
| metis_LOGICPROOF_1996 | 4 | 5 |
| metis_XOR_ASSOC | 441 | 23 |
| metis_ALL_3_CLAUSES | 8 | 23 |
| metis_CLAUSE_SIMP | 7 | 3 |
| metis_SPLIT_NOT_IFF | 32 | 6 |
| metis_BAD_CONNECTIONS | 9 | 12 |
| bool_eqtype_predU1r | 3 | 1 |
| bool_ssrbool_contra | 3 | 2 |
| bool_ssrbool_contraL | 3 | 2 |
| bool_ssrbool_contraLR | 3 | 2 |
| bool_ssrbool_contraNN | 3 | 2 |
| bool_ssrbool_contraNnot | 3 | 2 |
| boot_ssrbool_contra_not | 3 | 2 |
| bool_ssrbool_contra_notN | 3 | 2 |
| bool_ssrbool_contra_notT | 3 | 2 |
| bool_ssrbool_contraNT | 3 | 2 |
| bool_ssrbool_contraPN | 3 | 2 |
| boot_ssrbool_contraPnot | 3 | 2 |
| bool_ssrbool_contraPT | 3 | 2 |
| bool_ssrbool_contraR | 3 | 2 |
| bool_ssrbool_contraT | 2 | 1 |
| bool_ssrbool_contraTN | 3 | 2 |
| bool_ssrbool_contraTnot | 3 | 2 |
| bool_ssrbool_contraTT | 3 | 2 |
| bool_ssrbool_implybb | 2 | 1 |
| bool_ssrbool_implybT | 2 | 0 |
| bool_ssrbool_implyFb | 2 | 0 |
| bool_ssrbool_isT | 1 | 0 |
| bool_ssrbool_is_true_true | 1 | 0 |
| bool_ssrbool_negbNE | 2 | 1 |
| bool_ssrbool_not_false_is_true | 1 | 0 |
| bool_ssrbool_notF | 1 | 0 |
| bool_ssrbool_orbT | 2 | 0 |
| bool_ssrbool_orTb | 2 | 0 |
| bool_ssrbool_wlog_neg | 2 | 1 |

## mathcomp boot

`bench/BootScan.v` looks at every lemma (constant whose type is a
proposition) of the modules of mathcomp boot and of Corelib's `ssrbool`
and `ssrfun`, which boot exports. The leading binders whose type is not a
proposition are parameters; the rest is read as meson reads a goal (->,
/\, \/, ~, <->, True, False; every other subterm is an atom). "prop": the
formula has a connective and is a tautology (truth table); "bool": it is
not, but it becomes one when the boolean connectives under `is_true`
(&&, ||, ==>, ~~, true, false) are read too, as meson does. Equations between booleans
(`andbC : a && b = b && a`) are neither.

| module | lemmas | prop | bool |
|---|---|---|---|
| Corelib.ssr.ssrbool | 286 | 2 | 26 |
| Corelib.ssr.ssrfun | 57 | 0 | 0 |
| mathcomp.boot.ssrbool | 7 | 0 | 0 |
| mathcomp.boot.ssrfun | 8 | 0 | 0 |
| mathcomp.boot.eqtype | 100 | 0 | 1 |
| mathcomp.boot.ssrnat | 460 | 0 | 0 |
| mathcomp.boot.seq | 761 | 0 | 0 |
| mathcomp.boot.choice | 31 | 0 | 0 |
| mathcomp.boot.path | 204 | 0 | 0 |
| mathcomp.boot.div | 203 | 0 | 0 |
| mathcomp.boot.fintype | 274 | 0 | 0 |
| mathcomp.boot.fingraph | 128 | 0 | 0 |
| mathcomp.boot.tuple | 92 | 0 | 0 |
| mathcomp.boot.finfun | 42 | 0 | 0 |
| mathcomp.boot.bigop | 322 | 0 | 0 |
| mathcomp.boot.monoid | 208 | 0 | 0 |
| mathcomp.boot.nmodule | 161 | 0 | 0 |
| mathcomp.boot.finset | 391 | 0 | 0 |
| mathcomp.boot.prime | 176 | 0 | 0 |
| mathcomp.boot.binomial | 57 | 0 | 0 |
| mathcomp.boot.generic_quotient | 44 | 0 | 0 |
| mathcomp.boot.ssrAC | 9 | 0 | 0 |
| total | 4021 | 2 | 27 |

The 2 prop lemmas (`contra_not`, `contraPnot`, both of Corelib's
ssrbool) are the boot family. The 27 bool lemmas, the bool family: eqtype.predU1r and, in
Corelib's ssrbool, contra, contraL, contraLR, contraNN, contraNnot,
contra_notN, contra_notT, contraNT, contraPN, contraPT, contraR, contraT,
contraTN, contraTnot, contraTT, implybb, implybT, implyFb, isT,
is_true_true, negbNE, notF, not_false_is_true, orbT, orTb, wlog_neg. A
library states few tautologies: what meson could do with mathcomp is
first-order reasoning from other lemmas (level 2); `bench/LEVEL2.md`
lists 417 candidate lemmas whose proof only combines other lemmas (found
by `bench/level2.ml`, criterion in its header), with the lemmas their
proof cites.

## Earlier versions

### Lemmas vs lemmas+splits (55 problems)

Two versions of `meson`: `meson lemmas` (commit c4b3fa7: search
refinements and lemmas, the current checker) and `meson lemmas+splits`
(commit 95c64a5, reverted: the same with case splits of disjunctive
hypotheses inside the checker, at most 8 on a branch, one tableau per
case). Each cell: solved / problems, total
time of the attempts (with failures, up to the 10 s timeout), median time
of the solved ones.

| family | tauto | intuition | firstorder | tauto+classic | meson lemmas | meson lemmas+splits |
|---|---|---|---|---|---|---|
| Pelletier | 5/17, 0.15 s, 0.004 | 5/17, 0.12 s, 0.005 | 5/17, 0.04 s, 0. | 17/17, 1.95 s, 0.006 | 17/17, 0.38 s, 0.011 | 17/17, 0.58 s, 0.015 |
| mathcomp | 7/11, 0.03 s, 0.002 | 7/11, 0.07 s, 0.001 | 7/11, 0.03 s, 0. | 11/11, 0.06 s, 0.002 | 11/11, 0.12 s, 0.011 | 11/11, 0.23 s, 0.015 |
| Metis | 9/25, 11.71 s, 0.005 | 9/25, 11.98 s, 0.003 | 10/25, 2.01 s, 0. | 24/25, 13.62 s, 0.006 | 25/25, 1.00 s, 0.011 | 25/25, 2.34 s, 0.017 |
| boot | 2/2, 0.00 s, 0. | 2/2, 0.00 s, 0. | 2/2, 0.00 s, 0. | 2/2, 0.00 s, 0.001 | 2/2, 0.02 s, 0.01 | 2/2, 0.03 s, 0.013 |

- `meson` (both versions) solves all 55 problems; every proof has
  `Classical_Prop.classic` as only axiom. `tauto+classic` solves 54
  (it times out on metis_ALL_3_CLAUSES, which firstorder solves in 1.7 s
  and meson in 0.04 s). The intuitionistic `tauto`, `intuition` and
  `firstorder` fail on the classical problems.
- **Lemmas vs lemmas+splits.** The splits cut the rule tries (all
  problems: 2498 to 1094; Pelletier 576 to 265, Metis 1840 to 756) but
  each case costs a computation of its clauses in Rocq and a new search,
  so they are slower in total: Pelletier 0.38 s to 0.58 s, mathcomp 0.12 s
  to 0.23 s, Metis 1.00 s to 2.34 s. They help only on the parity
  problems (metis_PROP_12 0.32 to 0.22 s, metis_XOR_ASSOC 0.32 to 0.21 s;
  but p12, the same as metis_PROP_12, 0.19 to 0.22 s) and are much slower
  on metis_ALL_3_CLAUSES (0.04 to 0.70 s, rule tries 456 to 275) and
  metis_BAD_CONNECTIONS (0.03 to 0.73 s, 397 to 100). They make 25 of
  the 55 problems need more rule tries, 11 fewer. On this bench, lemmas
  only is better.

### On the first 28 problems

v1: commit ed82ce4 (the first search, clausal form by distribution);
v3: the refinements below, up to the lemmas (commit c4b3fa7). A
definitional clausal form (v2, commit f56795b) was tried and reverted:
fewer clauses (p12: 37 instead of 441) but longer certificates and a
slower search (p12: about 10.7 s; BENCH.md of commit 4e66b7e).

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

## Metis problems out of scope (first order, for level 2)

| problem | collection | reason |
|---|---|---|
| SIMPLE | nonequality | quantifiers |
| CYCLIC | nonequality | quantifiers |
| MICHAEL_NORRISH_BUG | nonequality | quantifiers |
| RELATION_COMPOSITION | nonequality | quantifiers |
| TOBIAS_NIPKOW | nonequality | equality |
| SLEDGEHAMMER | nonequality | equality |
| SPLITTING_UNSOUNDNESS | nonequality | quantifiers |
| P18 | nonequality | quantifiers |
| P19 | nonequality | quantifiers |
| P20 | nonequality | quantifiers |
| P21 | nonequality | quantifiers |
| P22 | nonequality | quantifiers |
| P23 | nonequality | quantifiers |
| P24 | nonequality | quantifiers |
| P25 | nonequality | quantifiers |
| P26 | nonequality | quantifiers |
| P27 | nonequality | quantifiers |
| P28 | nonequality | quantifiers |
| P29 | nonequality | quantifiers |
| P30 | nonequality | quantifiers |
| P31 | nonequality | quantifiers |
| P32 | nonequality | quantifiers |
| P33 | nonequality | quantifiers |
| P34 | nonequality | quantifiers |
| P35 | nonequality | quantifiers |
| P36 | nonequality | quantifiers |
| P37 | nonequality | quantifiers |
| P38 | nonequality | quantifiers |
| P39 | nonequality | quantifiers |
| P40 | nonequality | quantifiers |
| P41 | nonequality | quantifiers |
| P42 | nonequality | quantifiers |
| P43 | nonequality | quantifiers |
| P44 | nonequality | quantifiers |
| P45 | nonequality | quantifiers |
| P46 | nonequality | quantifiers |
| P50 | nonequality | quantifiers |
| LOGICPROOF_L10 | nonequality | quantifiers |
| BARBER | nonequality | quantifiers |
| LOGICPROOF_1999 | nonequality | quantifiers |
| P55 | nonequality | quantifiers |
| P57 | nonequality | quantifiers |
| P58 | nonequality | quantifiers |
| P59 | nonequality | quantifiers |
| P60 | nonequality | quantifiers |
| GILMORE_1 | nonequality | quantifiers |
| GILMORE_2 | nonequality | quantifiers |
| GILMORE_3 | nonequality | quantifiers |
| GILMORE_4 | nonequality | quantifiers |
| GILMORE_5 | nonequality | quantifiers |
| GILMORE_6 | nonequality | quantifiers |
| GILMORE_7 | nonequality | quantifiers |
| GILMORE_8 | nonequality | quantifiers |
| GILMORE_9 | nonequality | quantifiers |
| GILMORE_9a | nonequality | quantifiers |
| LOS | nonequality | quantifiers |
| STEAM_ROLLER | nonequality | quantifiers |
| MODEL_COMPLETENESS | nonequality | quantifiers |
| REFLEXIVITY | equality | equality |
| SYMMETRY | equality | equality |
| TRANSITIVITY | equality | equality |
| TRANS_SYMM | equality | equality |
| SUBSTITUTIVITY | equality | equality |
| CYCLIC_SUBSTITUTION_BUG | equality | equality |
| JUDITA_1 | equality | equality |
| JUDITA_2 | equality | equality |
| JUDITA_3 | equality | equality |
| JUDITA_4 | equality | equality |
| JUDITA_5 | equality | equality |
| INJECTIVITY_1 | equality | equality |
| INJECTIVITY_2 | equality | equality |
| SELF_REWRITE | equality | equality |
| EQUALITY_ORDERING | equality | equality |
| P48 | equality | equality |
| P49 | equality | equality |
| P51 | equality | equality |
| P52 | equality | equality |
| UNSKOLEMIZED_MELHAM | equality | equality |
| CONGRUENCE_CLOSURE_EXAMPLE | equality | equality |
| EWD_1 | equality | equality |
| EWD_2 | equality | equality |
| JIA | equality | equality |
| WISHNU | equality | equality |
| AGATHA | equality | equality |
| DIVIDES_9_1 | equality | equality |
| DIVIDES_9_2 | equality | equality |
| XOR_COUNT_COMMUTATIVE | equality | equality |
| XOR_COUNT_ASSOCIATIVE | equality | equality |
| REVERSE_REVERSE | equality | equality |
| GROUP_INVERSE_INVERSE | equality | equality |
| GROUP_RIGHT_INVERSE | equality | equality |
| GROUP_RIGHT_IDENTITY | equality | equality |
| GROUP_IDENTITY_EQUIV | equality | equality |
| KLEIN_GROUP_COMMUTATIVE | equality | equality |
| DOUBLE_DISTRIB | equality | equality |
| CONWAY_2 | equality | equality |
| JACOBSON_2 | equality | equality |
| JACOBSON_3 | equality | equality |
| UNION_2_SUBSET | equality | equality |
| UNION_2 | equality | equality |
| UNION_3_SUBSET | equality | equality |
| UNION_3 | equality | equality |
| ALG005-1 | tptp | equality |
| ALG006-1 | tptp | equality |
| BOO021-1 | tptp | equality |
| COL058-2 | tptp | equality |
| COL060-3 | tptp | equality |
| GEO002-4 | tptp | equality |
| GEO036-2 | tptp | equality |
| GRP010-4 | tptp | equality |
| GRP057-1 | tptp | equality |
| GRP086-1 | tptp | equality |
| GRP104-1 | tptp | equality |
| GRP128-4.003 | tptp | equality |
| HEN006-3 | tptp | equality |
| LAT005-3 | tptp | equality |
| LCL009-1 | tptp | quantifiers |
| LCL087-1 | tptp | quantifiers |
| LCL107-1 | tptp | quantifiers |
| LCL187-1 | tptp | quantifiers |
| LDA007-3 | tptp | equality |
| NUM001-1 | tptp | equality |
| NUM014-1 | tptp | quantifiers |
| PUZ001-1 | tptp | quantifiers |
| PUZ011-1 | tptp | quantifiers |
| PUZ020-1 | tptp | equality |
| ROB002-1 | tptp | equality |
| Coder_4_0 | hol | equality |
| DeepSyntax_47 | hol | equality |
| divides_9 | hol | equality |
| Encode_28 | hol | equality |
| euclid_4 | hol | equality |
| euclid_8 | hol | equality |
| extra_arith_6 | hol | equality |
| extra_real_5 | hol | quantifiers |
| gcd_19 | hol | equality |
| gcd_20 | hol | equality |
| gcd_21 | hol | equality |
| int_arith_6 | hol | equality |
| int_arith_139 | hol | equality |
| llist_69 | hol | equality |
| MachineTransition_0 | hol | equality |
| MachineTransition_2_1 | hol | equality |
| MachineTransition_52 | hol | equality |
| measure_138 | hol | quantifiers |
| Omega_13 | hol | equality |
| Omega_71 | hol | equality |
| pred_set_1 | hol | equality |
| pred_set_54_1 | hol | equality |
| prob_44 | hol | equality |
| prob_53 | hol | equality |
| prob_extra_22 | hol | quantifiers |
| root2_2 | hol | equality |
| TermRewriting_13 | hol | quantifiers |

## Third cleaning pass (2026-12-22)

The level-1 search now runs in the database `meson.db` shared with level
2, its literals carry the atoms (terms) instead of numbers, and it
returns a tableau turned into the certificate afterwards. `sh bench/run.sh`
(3 runs, all tactics) before (158dddd) and after the pass, load average
2 to 4: `meson` still solves the 82 problems, with the same certificates
(nodes, clauses), proof term sizes and axioms. Total time of the meson
attempts per family, before → after: Pelletier 0.55 → 0.59 s, mathcomp
0.23 → 0.24 s, Metis 1.08 → 1.12 s, boot 0.04 → 0.04 s, bool 0.51 →
0.58 s; p12 alone (5 runs each) 0.20-0.33 s before, 0.25-0.47 s after.

## Tags (2026-12-22)

The options `Meson Conversion` and `Meson Budget` are now the tags
`noconv` and `budget N` of each call (same defaults). `sh bench/run.sh`
(3 runs): `meson` solves the 82 problems; meson time per family:
Pelletier 0.56 s, mathcomp 0.22 s, Metis 1.20 s, boot 0.05 s, bool 0.61 s
(0.59, 0.24, 1.12, 0.04, 0.58 s in the previous section: load noise).
After `Meson Term Size` and `Meson Equality` became tags too (level 2
only), `sh bench/run.sh` again: 82/82; Pelletier 0.66 s, mathcomp 0.27 s,
Metis 1.18 s, boot 0.06 s, bool 0.70 s.

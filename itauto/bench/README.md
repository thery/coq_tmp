# The open benchmark set of mitauto

Frozen on 2026-12-26 (commit of this file).  Measure on it freely; a
separate hidden set is run by others.

- `gen.ml` (OCaml, fixed seeds) writes `Goals.v` (42 statements,
  Stdlib only), `mitauto/NAME.v` and `itauto/NAME.v` (one file per goal and
  tool, an untimed warm-up goal first), `Dump.v` and `goals.txt`.
- `run.sh mitauto|itauto [SRC]`: tactic and Qed times, one goal per process,
  pinned on CPU 7 (mitauto on rocq92-tofix, itauto on cyp92).
- `dump.sh`: the tables read by mitauto, in `Tables.v` (frozen with the set).
- `vm.sh SRC [proto|profile]`: the bare solver of SRC in the VM on
  `Tables.v`; `proto`: the prototypes of `Proto.v` (unproved: watched
  literals, binary clauses apart, option queue, against the current
  solver); `profile`: the clause-length profile.
- `qed.sh [R] [SRC]`: where the Qed time goes, per goal: the rest
  (table, proof term, theory and fact proofs), the conversion of the
  meaning of the goal node, the run of the solver (variants of the
  closing step in `QedProf.v`); pinned on CPU `$CPU` (default 9).

## Families

Clauses after `clausify` (the solver's form: each disjunction or
implication node adds its own literal), PH5 etc. as the largest member;
columns: clauses, then with 1, 2, 3, 4..7, 8+ literals, and kept
implications (the arrow rule).

| family | goals | origin | largest member profile |
|--------|-------|--------|------------------------|
| ph | ph1..ph5 | itauto's pigeon-hole benchmark (same formula, checked on the table of ph5) | 199: 1 / 117 / 0 / 81 / 0, arrows 0 |
| ksat | sat3_12_1, sat3_16_1, sat3_20_1, sat4_8_1, sat4_10_1, sat5_7_1, sat5_7_3 | random k-SAT, k distinct variables, clauses added until no model (fixed seeds) | sat5_7_3: 143: 1 / 0 / 7 / 135 / 0 |
| full | full5, full6, full7 | the 2^k clauses on k variables | full7: 136: 1 / 0 / 7 / 0 / 128 |
| ladder | ladder4_2 .. ladder5_3 | n-way disjunction at each of d levels | ladder8_2: 27: 0 / 0 / 24 / 0 / 3 |
| int | debruijn1..3 (ILTP SYJ201), equiv2..4 (SYJ206), dneg2..6, impl (itauto's test-suite) | intuitionistic, the rule for implications | debruijn3: 43: 0 / 28 / 14 / 0 / 1, arrows 14 |
| bool | morgan2,4,8, orb_true, andb_diag, neg_involutive, test_orb (itauto's test-suite) | booleans, read as connectives (bool.elpi) | morgan8: 188: 1 / 108 / 69 / 10 / 0 |
| lia | cases2,4,6, l1, comb3 (itauto's test-suite) | theory leaves (lia) | 2 clauses, 3 to 6 leaves per value |

Random k-SAT for k >= 6 needs too many clauses (k = 6, n = 9: 411
clauses, 43 s for mitauto; k = 7, n = 9: 872 clauses, out of memory at
4 GB), hence the full family for long clauses.  Not run: itauto on
equiv4 (stopped after 500 s).

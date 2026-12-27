# The theory set of mitauto

Goals whose leaves need a theory (lia or congruence), for the theory
features of DESIGN.md section 8.  Kept apart from the open set of
`bench/` (frozen), so that both can be run.

- `gen.ml` (OCaml: `ocaml -I +unix unix.cma gen.ml`) writes `Goals.v`
  (45 statements, Stdlib only), `goals.txt` (family, name, theory
  tactic) and one file per goal and tool in `mitauto/` and `itauto/` (an
  untimed warm-up goal first; `Set Mitauto Trace` in the mitauto files).
- `run.sh mitauto|itauto [SRC]`: one goal per process, pinned on CPU
  `$CPU` (default 9); per goal the number of theory clauses (mitauto only),
  the tactic time and the Qed time.  `SKIP="name .."` skips goals;
  `PRE=".."` is a prelude every goal file loads (e.g. the decidable
  atoms on Z: `From ItautoMC Require Export DecZ.` for mitauto,
  `From Cdcl Require Export ZArithDec.` for itauto).
- `runs.sh N mitauto|itauto [SRC]`: N runs, medians of the times.

Notes: lia keeps a cache file (`.lia.cache`) in the work directory, so
all runs but the very first see lia's answers cached, for both tools
and for every version of mitauto alike.  On these small goals a jump of
about 0.15 s, once per process, appears on some goals and not others
(a major collection of the OCaml heap or the first use of some VM code:
it moves with `OCAMLRUNPARAM`); compare goals of the same size, and the
theory clause counts, which do not depend on the machine.

## Families

| family | goals | origin |
|--------|-------|--------|
| paper | ex1, ex2, ex3, ex3z | itauto paper, Examples 1 and 2 (ex3: Example 2 with congruence, ex3z: with lia) |
| suite | l1, cc, comb2, comb3, comp_congr, discr, xy, frame | itauto's test-suite, arith.v (frame: the goal from Rocq issue 10743, its axioms as binders) |
| cases | cases2, cases4, cases6 | x is one of 0..n, so 0 <= x <= n |
| or | or2, or4, or8 | Example 2 of the paper with n cases |
| split | split2, split4, split6, csplit2, csplit4 | k binary case splits that the theory does not need (lia; csplit: congruence) |
| arith | total, abs, max, sign, interval | small case analyses on integers |
| dec | em_le, em_eq, em_nat, em_two, em_mixed | excluded middle on arithmetic atoms: proved only with decidable atoms (see below) |
| no | no_list, no_pred, no_comm, no_sub, no_f1..no_f4, no_hg, no_chain, no_or, no_case | lia and congruence together: itauto's no_test_lia.v (there by `smt`, here by `mitauto_smt`), and two of our own (no_or, no_case) |

## Expected failures without DecZ

em_le, em_eq, em_two and em_mixed fail when `PRE` is empty, by design.
Each is excluded middle on an atom on Z, with a conclusion `p` that is
any proposition: em_le is `(x <= y -> p) -> (~ x <= y -> p) -> p`.  It
does not hold intuitionistically (a Kripke model with two worlds, `x <=
y` true only in the second, `p` in none, refutes it); only `~ ~ p`
does.  mitauto reasons classically on an atom only when the atom is
decidable (an instance of `MitautoDec`, src/Dec.v), and the instances on
Z are in src/DecZ.v, not loaded by `mitauto`.  lia does not help: at
a stuck leaf it is asked for a clause about the leaf's atoms, and `p`
is arbitrary.  em_nat passes in both cases (equality on nat, an eqType:
Dec.v).  With `PRE="From ItautoMC Require Export DecZ."` the
four pass (0.018 to 0.13 s); itauto loads its Z instances (ZArithDec)
by default.

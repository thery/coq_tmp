# mitauto: itauto revisited in mathcomp style

A reflexive, proved-sound intuitionistic SAT solver for Rocq, after
Frédéric Besson's itauto (ITP 2021), rewritten in mathcomp style.
See [DESIGN.md](DESIGN.md).

Status: proof of concept, built with Rocq 9.2 (switch rocq92-tofix).

- `src/Form.v`: formulas as a table of nodes and their meaning.
- `src/Lit.v`: literals and the result of the solver.
- `src/Solver.v`: clausal form, search with dependency sets and
  backjumping, and the soundness theorem `solve_sound` (no axiom).
- `src/Tactic.v`: the tactic `mitauto` / `mitauto tac` (Elpi reader; `tac`
  proves the clauses of the leaves where the solver is stuck).
- `src/theory.elpi`: the theory step: the clause of a leaf, proved by
  `tac`, keeps only the premises its proof uses (`Set Mitauto Trace` prints
  the clauses).
- `src/No.v`, `src/no.elpi`: `mitauto_no t1 with t2`, two theories combined
  by exchanging equalities (Nelson-Oppen), and `mitauto_smt` (lia and
  congruence).
- `src/Dec.v`, `src/dec.elpi`, `src/DecZ.v`: decidable atoms through the
  class `MitautoDec` (equality on an eqType and comparisons on nat in Dec.v,
  loaded by `mitauto`; equality and comparisons on Z in DecZ.v, to load).
- `src/util.elpi`: small Elpi helpers shared by the tactics.
- `tests/`: the examples of the paper and of itauto's test-suite.
- `bench/`: the open benchmark set; `bench/thy/`: the theory set (goals
  with lia and congruence leaves).
- `scout/Scout.v`: the same search in Elpi, for timing only.

Build: `make`; tests: `make test`.

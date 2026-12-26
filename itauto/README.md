# itauto in mathcomp style

A reflexive, proved-sound intuitionistic SAT solver for Rocq, after
Frédéric Besson's itauto (ITP 2021), rewritten in mathcomp style.
See [DESIGN.md](DESIGN.md).

Status: proof of concept, built with Rocq 9.2 (switch rocq92-tofix).

- `src/Form.v`: formulas as a table of nodes and their meaning.
- `src/Lit.v`: literals and the result of the solver.
- `src/Solver.v`: clausal form, search with dependency sets and
  backjumping, and the soundness theorem `solve_sound` (no axiom).
- `src/Tactic.v`: the tactic `itp` / `itp tac` (Elpi reader; `tac`
  proves the clauses of the leaves where the solver is stuck).
- `tests/`: the examples of the paper and of itauto's test-suite.
- `scout/Scout.v`: the same search in Elpi, for timing only.

Build: `make`; tests: `make test`.

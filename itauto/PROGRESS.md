# mitauto: progress (2026-12-26, evening)

## State (branch itauto-mc)

- Solver: units in a map, occurrence lists (full scan only at the
  start), lazy one-pass split over the clauses not yet satisfied,
  `reduce`; functor over NUM, `IntNum` for the tactic.  No Admitted.
- Reader: binary numbers, nodes in a string map; after a leaf it does
  not read the previous hypotheses again (69ae7a43).
- Theory loop: leaf clauses are hypotheses `itp_clause C`, cleared
  before the theory proves a new one; fuel bounded by `csize`.
- Open benchmark set bench/ (0cb898f0): 42 goals, 7 families, frozen
  tables, scripts run.sh / vm.sh / dump.sh, prototypes Proto.v.
- All decisions taken on PH re-measured on the whole set (TRIED.md): the
  six kept ones hold on every family; watched literals and the option
  queue stay dropped; binary clauses apart gain on the int family only
  (0.52x to 0.67x on 4 goals, within 5 % elsewhere): candidate.

## Next

1. Binary clauses apart (proved), if accepted on the int-family gain.
2. Elpi calls cost about quadratically in the hypotheses (0.5 s per call
   with 135): read from a reverted goal while keeping the context for the
   theory.
3. bool family (13x itauto) and lia family (11x: leaf clauses not
   minimised).
4. The name: the tactic is `mitauto` (was `itp`); later, once no other
   agent works in it, rename the directory itauto/ to mitauto/ and the
   load-path prefix ItautoMC.

## Work files

~/claudeExp/itauto-work: run-*/ (work dirs of the scripts), vmres/ and
tac/ (raw results of TRIED.md), commits/ (built copies of the old
commits), agg.sh, pair.sh, tacagg.sh, rounds.sh.

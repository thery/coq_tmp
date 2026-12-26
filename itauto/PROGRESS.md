# Progress (2026-12-26, evening)

## State (branch itauto-mc)

- Boolean layer wired into `itp` (c9d9ce02).
- Binary tries on key bits, src/Trie.v (96f5f1fc); the number/map
  interface NUM, src/Num.v, with `NatNum` (a4167f7d) and the
  machine-integer instance `IntNum`, src/NumInt.v (559e52cb).
- The solver is a functor `Make (N : NUM)` (1893e967); the tactic uses
  `Make IntNum`.  tests/Instances.v prints the axioms: `NatNum` closed,
  `IntNum` only the primitive-integer axioms (Uint63Axioms).
- Literals compare with a direct equality (de816995).
- Units in a map (0994c3aa); unit propagation through occurrence lists
  and a queue of pending units (c724b1c3).
- Faster reader in Tactic.v (6fb3952e): nodes numbered by a search tree
  on Elpi data, goal given by `refine.no_check`.
- `make test` passes; no Admitted in the files of _RocqProject.
- Timings in TRIED.md: on PH3..PH5 the tactic is 2.7x to 5.6x slower
  than itauto (it was 18x to 175x); two watched literals were measured
  on a prototype and not kept (10 % slower on PH1..PH5).

## Next

1. The search: on PH5 it is about 3.5x slower than itauto's checker;
   `find_split` still scans every clause at each decision.
2. The reader: 0.44 s on PH5 (the `refine.no_check` step and the
   building of the Rocq terms).
3. The first run of the solver in a file costs about 0.1 s once (PH2).

## Work files

~/claudeExp/itauto-work: bench/ (run.sh, PH files, dump5.out, vm5.v,
ph_itp5.v, phase5.v, wl_defs.v = the watched-literal prototype),
base559/ (copy of 559e52cb, for the comparison of TRIED.md; can be
deleted).

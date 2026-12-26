# Progress (2026-12-26, late afternoon)

## State (branch itauto-mc)

- Boolean layer wired into `itp` (c9d9ce02).
- Binary tries on key bits, src/Trie.v; the number/map interface NUM,
  src/Num.v, with `NatNum` and the machine-integer instance `IntNum`,
  src/NumInt.v (cleaned on main, e2a82c3e, merged).
- The solver is a functor `Make (N : NUM)`; the tactic uses
  `Make IntNum`.  tests/Instances.v prints the axioms: `NatNum` closed,
  `IntNum` only the primitive-integer axioms (Uint63Axioms).
- Units in a map; unit propagation through occurrence lists, all the
  clauses scanned only at the start (8e5e78fc).
- `find_split`: one lazy pass (ab081ae7, a1177940), over the clauses
  not yet satisfied (e9519cf6).
- Reader: numbers in binary (1c175323), nodes in a string map
  (bb4e750c).
- `make test` passes; no Admitted in the files of _RocqProject.
- Timings in TRIED.md: on PH5 the bare search takes 0.081 s (itauto's
  checker 0.129 s); the whole tactic 0.20 s + Qed 0.115 s against
  itauto 0.136 s + 0.129 s.

## Next

1. The tactic outside the search on PH5: `itp read` 0.11 s,
   `itp_bool` 0.02 to 0.05 s.
2. The first run of the solver in a file costs about 0.1 s once (PH2).

## Work files

~/claudeExp/itauto-work: bench/ (run.sh, ab.sh, PH files, dump5.out,
vm5.v, ph_itp5.v, phase5.v, probe6.v, and the unproved prototypes
wl_defs.v, dbl3_defs.v, sf_defs.v, bn_defs.v), baseH/ (copy of the last
baseline; can be deleted).

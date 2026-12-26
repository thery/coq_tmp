# Progress (2026-12-26, evening)

## State (branch itauto-mc)

- Boolean layer wired into `itp` (c9d9ce02): `itp` reads `&&`, `||`,
  `negb`, ... through BoolForm.v; four goals of the tests that used to
  fail are proved.
- Binary tries on key bits, src/Trie.v (96f5f1fc), fully proved.
- The number/map interface NUM, src/Num.v, with the instance `NatNum`
  (a4167f7d); the machine-integer instance `IntNum`, src/NumInt.v
  (559e52cb), proved through `to_nat`.
- The solver is a functor `Make (N : NUM)` (1893e967): keys in the
  search, table and flags as maps built once, result on node numbers.
  The tactic uses `Make IntNum`.  tests/Instances.v runs both instances
  and prints their axioms: `NatNum` closed, `IntNum` only the
  primitive-integer axioms.
- Literals compare with a direct equality (de816995): 2.7x faster search.
- `make test` passes; no Admitted in the files of _RocqProject.
- Timings in TRIED.md: on PH1..PH4 itp is 18x to 175x slower than
  itauto.

## Next

1. Units in a map (key -> sign and dependencies) instead of a list:
   `assigned` and `dep` become lookups; a conflict is seen when a unit
   is added.
2. Unit propagation without rescanning every clause (itauto watches two
   literals per clause).
3. Timing PH1..PH4 again after each of them.

## Work files

~/claudeExp/itauto-work: bench/ (run.sh, PH files, tables.v,
vm_num.v, vm_old.v), base559/ (copy of 559e52cb with the direct literal
equality, for the comparison of TRIED.md; can be deleted).

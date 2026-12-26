# Measurements and attempts

Machine: one physical core, `taskset -c 2`, load < 10, Rocq 9.2
(rocq92-tofix) for itp, tauto and the scout; installed itauto 9.1.0 on
the switch cyp92.  PHn: itauto's benchmark/pigeon_hole.v,
`pigeon_hole false n (n-1)` (n+1 pigeons, n holes), after `simpl_pigeon`.

## Baseline (commit e1ce9c9c), set PH1..PH4

itp rows PH1..PH3 measured at e1ce9c9c; the PH4 run was made just
before it (same search, VM-cast Qed) and stopped after 9 min.

Time of the tactic / of Qed, in seconds.  **itp uses unary `nat` for atoms
and literals (each comparison linear in the number): not comparable
with itauto (machine integers, O(1) comparison).**  The comparable
timings come with the machine-integer instance of the number/set
interface (DESIGN.md), which brings the same `Uint63` axioms as itauto.

| goal | itp tactic | itp Qed | tauto | itauto vitautog | itauto |
|------|-----------:|--------:|------:|----------------:|-------:|
| PH1  | 0.029 | 0.003 | 0.005 | 0.008 | 0.006 |
| PH2  | 0.065 | 0.046 | 0.094 | 0.006 | 0.009 |
| PH3  | 2.5   | 2.3   | 1.6   | 0.016 | 0.022 |
| PH4  | not finished after 9 min | | | 0.027 | |

itauto vitautog, PH5: 0.13 s, PH6: 0.81 s.  At e1ce9c9c a valid goal
costs one VM run at tactic time and one at Qed (before it, the tactic
ran the VM twice: PH3 took 4.7 s).

PH3 is small: 47 nodes, 12 atoms, 61 clauses with 165 literals.  The
time goes into the search.

## Tried

1. **Qed by the VM** (kept, e1ce9c9c).  The kernel checked the goal
   against `nth False (sem E BE T) N` with its default conversion, which
   recomputes shared nodes: Qed of PH3 did not finish in a minute.  With
   the marker `itp_goal` and a `vm_cast`, Qed of PH3 takes 2.3 s.

2. **Backjumping off** (measurement only, copy under ~/claudeExp, bare
   `vm_compute` of `solve`).  PH3: 2.41 s without, 2.30 s with.  On
   pigeon-hole formulas almost every conflict uses all the decisions, so
   backjumping rarely skips a branch; Example 5 of the paper (tests) is
   the kind of goal where it does.  Kept.

3. **Split on a clause with a positive literal first** (as itauto,
   Formula.v find_split: `select_in_wmap true` before `false`).  Copy of
   Solver.v under ~/claudeExp (find_split_sound admitted there), bare
   `vm_compute` of `solve` on the PH3 and PH4 tables:
   PH3 2.3 s -> 0.96 s, PH4 over 9 min -> 20 s.  With its proof
   (`find_split_sound`, `solve_sound` still closed): PH3 0.96 s, PH4
   20.2 s; a first proved form that scanned the clauses twice (`has`,
   then `find`) took 1.30 s and 27.7 s.  Ready as commit 6354f392 on the
   branch itauto-findsplit, to apply after the cleaning merge.

## The Elpi scout (scout/Scout.v)

The same search, written in Elpi, on the table made by `itp read`.
Set PH1..PH3 (search as in e1ce9c9c, reading included):
0.035 s, 0.054 s, 0.94 s, against 0.03 s, 0.06 s, 2.3 s for one VM run
of `solve`.  The scout is faster than the VM run on this set (Elpi
integers against unary `nat` in the VM), so it would not be the
bottleneck: with a scout, a valid goal would cost the scout at tactic
time and one VM run at Qed (itauto's design).

## Boolean sub-language (src/BoolForm.v, src/bool.elpi, tactic itpb)

The reader adds, for each operator met in the goal (`&&`, `||`, `==>`,
`negb`, `if`, `true`, `false`, equalities on bool), its defining facts
as one hypothesis, each fact a proved lemma; the solver is unchanged
(bool atoms are decidable atoms).  The bool goals of itauto's
test-suite that `itp` failed on are proved (tests/Bool.v).  It uses no
number, so it does not depend on the number/set interface.

## Number/map interface (Num.v, NumInt.v; commits 1893e967, de816995)

Machine and switches as above; one job at a time, `taskset -c 2`, load
below 5 for every run (2026-12-26, 14:42 to 14:51).

**Bare VM run of `solve`**, set: the PH3 and PH4 tables dumped by
`itp read` (bench/r92/tables.v, 47 and 85 nodes).  Seconds.

| solver | PH3 | PH4 |
|--------|----:|----:|
| before the interface (559e52cb: lists, `nat`) | 0.96 | 20.4 |
| same, literal equality made direct (`eqlit`, measured on a copy) | 0.36 | 7.6 |
| functor, `NatNum`, first literal equality (`Equality.copy`) | 1.95 | 33.2 |
| functor, `IntNum`, first literal equality | 1.52 | 22.7 |
| functor, `NatNum`, direct literal equality (de816995) | 0.46 | 9.2 |
| functor, `IntNum`, direct literal equality (de816995) | 0.32 | 4.97 |

Reading: most of the gain comes from the literal equality.  The
equality built by `Equality.copy (lit K) (can_type ..)` is rebuilt at
each comparison in the VM; 90 000 comparisons took 0.21 s against
0.06 s with `hasDecEq.Build` on a direct `eqlit` (0.034 s calling
`eqlit` itself; rocq-mcp server, unpinned).  The machine-integer keys
then gain 1.1x (PH3) and 1.5x (PH4) over the old solver with the same
equality; the maps and the functor cost about 20 % on `nat`
(`NatNum` against the old solver, same equality).

**Whole tactic against itauto**, set PH1..PH4 (PH5 for itp only, it was
in the bench file).  Time of the tactic / of Qed, seconds.  itp: commit
de816995 (`IntNum`, boolean layer on); itauto 9.1.0 on cyp92.

| goal | itp | itp Qed | itauto | itauto Qed | vitautog | vitautog Qed |
|------|----:|--------:|-------:|-----------:|---------:|-------------:|
| PH1  | 0.017 | 0.002 | 0.006 | 0.003 | 0.004 | 0.002 |
| PH2  | 0.158 | 0.022 | 0.008 | 0.008 | 0.005 | 0.007 |
| PH3  | 0.372 | 0.335 | 0.021 | 0.020 | 0.015 | 0.020 |
| PH4  | 5.76  | 4.86  | 0.033 | 0.032 | 0.027 | 0.031 |
| PH5  | 78.2  | 77.6  |       |       |       |       |

itp is 18x (PH3) to 175x (PH4) slower than itauto on this set, and the
gap grows with the size.  The keys are now compared in one step; what
is left is the search itself: the units are a list (`assigned` scans
it) and unit propagation rescans every clause at each step, where
itauto keeps the units in a map and watches two literals per clause.

Not explained: itp on PH2 takes 0.158 s here against 0.065 s at
e1ce9c9c, while PH3 went from 2.5 s to 0.37 s; not investigated.

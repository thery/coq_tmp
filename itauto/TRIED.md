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

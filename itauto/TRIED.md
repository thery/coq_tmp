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

PH2 (0.158 s here, 0.065 s at e1ce9c9c): explained in the next section.

## The search after the interface (commits 0994c3aa, c724b1c3, 6fb3952e)

Same machine, one job at a time, `taskset -c 2`, load 2 to 3
(2026-12-26, 14:57 to 15:14).

**Bare VM run of `solve`**, set: the PH1..PH5 tables dumped by
`itp read` with the reader of each commit (bench/r92/dump5.out; PH5 has
140 nodes, 199 clauses of 571 literals after `clausify`).  Seconds,
`IntNum` (`NatNum` in brackets).

| solver | PH1 | PH2 | PH3 | PH4 | PH5 |
|--------|----:|----:|----:|----:|----:|
| before the interface (559e52cb, direct literal equality) | 0.002 | 0.016 | 0.367 | 7.49 | |
| units in a map (0994c3aa) | 0.002 (0.001) | 0.002 (0.005) | 0.018 (0.054) | 0.138 (0.586) | 1.30 (7.92) |
| + occurrence lists (c724b1c3) | 0.002 (0.001) | 0.002 (0.003) | 0.009 (0.022) | 0.054 (0.197) | 0.446 (2.21) |

**Whole tactic**, set PH1..PH5, time of the tactic / of Qed, seconds.
itauto 9.1.0 on cyp92, same pinning.

| goal | list units (ea4fcf19) | units in a map | + occurrences | + reader (6fb3952e) | itauto | vitautog |
|------|------:|------:|------:|------:|------:|------:|
| PH1 | 0.017 / 0.002 | 0.017 / 0.001 | 0.017 / 0.002 | 0.017 / 0.001 | 0.006 / 0.003 | 0.004 / 0.002 |
| PH2 | 0.158 / 0.022 | 0.141 / 0.007 | 0.143 / 0.006 | 0.142 / 0.005 | 0.008 / 0.007 | 0.005 / 0.007 |
| PH3 | 0.372 / 0.335 | 0.084 / 0.045 | 0.074 / 0.024 | 0.056 / 0.020 | 0.021 / 0.020 | 0.015 / 0.020 |
| PH4 | 5.76 / 4.86   | 0.377 / 0.184 | 0.287 / 0.098 | 0.183 / 0.085 | 0.033 / 0.032 | 0.027 / 0.031 |
| PH5 | 78.2 / 77.6   | 2.05 / 1.65   | 1.20 / 0.491  | 0.764 / 0.506 | 0.136 / 0.129 | 0.118 / 0.128 |

On PH3..PH5 itp is now 2.7x (PH3) to 5.6x (PH4, PH5) slower than
itauto for the tactic, 1x to 3.9x for Qed; it was 18x to 175x.

Kept:

- **Units in a map** (0994c3aa): key -> literal and dependencies;
  `assigned` and `dep` are lookups, a clash is seen when a unit is
  added (`add`, `push`), the scan for conflicts is gone.  PH4 bare VM
  4.97 s -> 0.138 s.
- **Occurrence lists** (c724b1c3): a map from each literal to the
  clauses where it occurs, built once; after a unit l, only the clauses
  where `neg l` occurs are looked at, through a queue of pending units
  (all the clauses are looked at again only when the queue is empty).
  PH5 bare VM 1.30 s -> 0.446 s.  Soundness only needs the clauses of
  the map to be clauses of `cs` (`occ_in`).
- **Reader** (6fb3952e, Tactic.v): `itp read` took 0.90 s on PH5, of
  which 0.62 s was the numbering of the nodes (a linear `std.lookup`
  by unification on nodes holding unary Rocq numbers) and 0.29 s the
  type-checking of the new goal by `refine`.  Nodes are now Elpi data
  with Elpi integers, numbered through a search tree (`std.map`), and
  turned into Rocq terms once; the new goal is given by
  `refine.no_check` (the kernel checks the proof at Qed).  `itp read`
  on PH5: 0.90 s -> 0.44 s.  A first try with the search tree on the
  Rocq terms themselves was slower (1.44 s: `cmp_term` walks the unary
  numbers too).  The atoms keep the association list (compared up to
  unification; they may contain variables of the context).

Reverted:

- **No rescan when the queue empties** (pending units as an option,
  None for the first full scan): PH5 0.446 s -> 0.431 s, PH4
  0.054 s -> 0.063 s; no gain beyond noise, one more case in the proof.
- **Two watched literals per clause** (as itauto, Formula.v
  shorten_clauses): measured on an unproved prototype first
  (bench/r92/wl_defs.v: clause store by id with its two watches, map
  from literals to the ids watching them, a watch moves to a literal
  not refuted, otherwise the clause is looked at as before).  Same run,
  PH1..PH5: 0.002 / 0.002 / 0.010 / 0.060 / 0.458 s against
  0.001 / 0.002 / 0.009 / 0.053 / 0.419 s for the occurrence lists,
  so 10 % slower: the PH clauses are short (binary, plus the Tseitin
  clauses of 6 or 7 literals), so a watch saves little scanning and
  costs the bookkeeping.  Not proved, not committed.

**PH2 (0.158 s against 0.065 s at e1ce9c9c).**  Measured with PH2 three
times in one file (bench/r92/ph2probe.v): the first `itp` takes
0.159 s, the next ones 0.043 s.  The extra 0.1 s is paid once per file,
at the first real run of the solver in the VM (the code of the solver
is prepared on first use), whatever the goal; in the bench files PH2
is the first goal the solver does not close at once.  In steady state
PH2 takes 0.043 s, below the 0.065 s of e1ce9c9c.

**Where the time goes now (PH5).**  Timed step by step on PH4 then
PH5 in one file (bench/r92/phase5.v; the sum, 0.93 s, is above the
0.764 s of the table, where earlier goals had already warmed Elpi and
the VM): `itp read` 0.44 s (server measure, unpinned: numbering 0.1 s,
Rocq terms 0.05 s, `refine.no_check` 0.15 s), the run of the solver in
the cast 0.47 s (bare VM 0.43 s, of which `clausify` 0.024 s: the rest
is the search).  itauto's Qed (its checker in the VM) takes 0.129 s,
so our search is about 3.5x slower than its.

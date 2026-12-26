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

## Split, reader, search (commits ab081ae7 to bb4e750c)

Same machine, `taskset -c 2`, load 2 to 5 (2026-12-26, afternoon).
Each change measured A/B: the commit before it (a copy built in
~/claudeExp/itauto-work/baseH) and the worktree, run alternately in the
same minutes (bench/ab.sh).  Set for the bare VM: the PH1..PH5 tables of
bench/r92/dump5.out (`vm5.v`, `IntNum`, `NatNum` in brackets); set for
the tactic: PH1..PH5 (`ph_itp5.v`).  PH1..PH3 take under 0.01 s in the
VM and do not move; the figures below are PH4 and PH5.

**Where the time went first** (unproved copies of the search in
bench/r92, PH5): counting gave 86 decisions, 1132 unit steps; calling a
part twice per step and taking the extra time gave, at a1177940
(0.165 s): finding units 0.08 to 0.12 s (full scans of all clauses
0.05 to 0.08 s, occurrence lists 0.025 s), `find_split` 0.055 s, adding
a unit about 0.  Before ab081ae7, `find_split` was 0.3 s of 0.45 s.

Kept (each one keeps the same search: same decisions, same result):

| change | PH4 bare VM | PH5 bare VM |
|--------|------------:|------------:|
| lazy split (ab081ae7): one pass, each test only when needed; the VM computes both arguments of `&&` and `\|\|`, so `has`/`all` went through the whole list | | 0.43 -> 0.215 (NatNum 1.08) |
| one pass per clause (a1177940, `reduce`): one map lookup per literal for both "satisfied?" and "what is left?" | 0.033 -> 0.027 | 0.205 -> 0.164 (1.1 -> 0.9) |
| full scan only at the start (8e5e78fc, flag `full`): occurrence lists find every later unit (counted: the later full scans found 0 units on PH3..PH5) | 0.027 -> 0.022 | 0.168 -> 0.115 (1.0 -> 0.62) |
| split candidates shrink (e9519cf6): the clauses satisfied at a decision are dropped for the branches below | 0.021 -> 0.018 | 0.111 -> 0.081 (0.55 -> 0.32) |

Reader (`itp read`, PH5, bench/r92/phase5.v and probe6.v, timed with
`std.time` inside the step):

- numbers in binary (1c175323, `nat_of_bin (Npos ..)`): the table holds
  hundreds of numbers, the unary ones made most of its size.  PH5
  0.44 -> 0.158 s, PH4 0.10 -> 0.048 s.
- nodes found in Elpi's built-in string map (bb4e750c, key: the node
  printed by `std.any->string`) instead of `std.map` with `cmp_term`:
  numbering the formula (`rf`) 0.062 -> 0.031 s on PH5 (median of 6);
  whole tactic PH4 0.088 -> 0.074 s, PH5 0.240 -> 0.203 s (4 A/B runs).
  The rest of the step on PH5: building the Rocq terms 0.008 s,
  `coq.typecheck` of the new goal 0.01 s, `refine.no_check` 0.01 s
  (either can take 0.04 to 0.06 s more when a GC falls in it).

Measured and not kept:

- pending units as an option (None: full scan) instead of the flag:
  PH5 0.165 -> 0.143 s, but PH4 and NatNum PH4 slower; the start order
  of the units changed the dependencies, so the search itself changed.
- a `let`-shared goal type in the reader: the unification of the goal
  type 0.006 s against 0.06 to 0.09 s, but measured before the binary
  numbers, which removed most of that cost; not tried again.
- binary clauses apart (as CaDiCaL/Kissat: per literal the list of
  (other literal, clause) of the 2-literal clauses, looked at first,
  then the occurrence lists of the longer clauses; bench/r92/bn_defs.v,
  unproved): PH4 0.019 -> 0.018 s, PH5 0.080 -> 0.080 s (3 runs each).
  In the VM a binary clause costs two map lookups instead of one, and
  the unit search is now a small part of the time.  Ordering the
  occurrence lists with the binary clauses first: same figures.

**Now (bb4e750c), whole tactic, tactic / Qed, seconds** (same run):

| goal | itp | itauto (cyp92) | vitautog |
|------|----:|------:|------:|
| PH3 | 0.037 / 0.013 | 0.021 / 0.020 | 0.015 / 0.020 |
| PH4 | 0.074 / 0.037 | 0.033 / 0.032 | 0.027 / 0.031 |
| PH5 | 0.202 / 0.115 | 0.136 / 0.129 | 0.118 / 0.128 |

The bare search on PH5 (0.081 s) is now below itauto's checker (its
Qed, 0.129 s).  The tactic on PH5 is 1.5x itauto's: `itp_bool` 0.016 to
0.05 s, `itp read` 0.11 s, the cast 0.09 s (phase5.v); on PH4 it is
2.2x.  The Qed is below itauto's on PH5.

## Every PH-only decision again, on the open set (bench/, frozen in 0cb898f0)

Rule (2026-12-26): no keep/drop decision from one family of examples.
Set: the 42 goals of bench/ in 7 families (bench/README.md, with the
clause-length profiles).  Bare VM run of the solver on the frozen tables
(bench/vm.sh), one process per goal, CPU 7, 3 runs, median per goal,
then summed per family (seconds).  Each column is the commit that made
the decision; the column before it is its baseline.  `+`: the sum leaves
out goals over the limit (1893e967: 10 goals over 120 s, among them
ph5, five of the seven ksat, full6, full7, equiv4).

| family | 1893e967 functor | 0994c3aa units map | c724b1c3 occurrences | 30a52cde | ab081ae7 lazy split | a1177940 reduce | 8e5e78fc full flag | e9519cf6 shrinking | HEAD |
|--------|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| ph | 34.0+ | 1.98 | 0.825 | 0.825 | 0.325 | 0.262 | 0.185 | 0.142 | 0.143 |
| ksat | 22.5+ | 11.5 | 3.09 | 3.07 | 2.47 | 2.04 | 1.23 | 1.21 | 1.22 |
| full | 29.3+ | 56.6 | 25.8 | 25.8 | 8.34 | 7.45 | 4.66 | 3.44 | 3.48 |
| ladder | 25.1 | 0.300 | 0.260 | 0.260 | 0.193 | 0.158 | 0.120 | 0.121 | 0.122 |
| int | 10.7+ | 11.9 | 10.5 | 10.6 | 4.90 | 4.23 | 3.51 | 3.19 | 3.16 |
| bool | 28.7 | 0.183 | 0.065 | 0.065 | 0.062 | 0.059 | 0.057 | 0.058 | 0.058 |
| lia | 0.007 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

(lia: the solver stops at the first leaf, the time is in the theory
loop.)  Per goal (bench pair check): no goal is slower than 1.1x its
baseline at any of these steps; goals faster than 0.9x (above 5 ms):
occurrences 27 of 42, lazy split 24, reduce 23, full flag 22, shrinking
6 (ph, full, int).  **All six kept decisions are confirmed on every
family.**

Dropped decisions, against the current solver (bench/Proto.v, unproved
prototypes sharing the clausal form, same runs):

| family | solver | watched literals | binary apart | option queue | binary apart, false literal checked on a hit |
|--------|---:|---:|---:|---:|---:|
| ph | 0.143 | 0.206 | 0.145 | 0.199 | 0.146 |
| ksat | 1.21 | 1.38 | 1.24 | 1.21 | 1.24 |
| full | 3.49 | 5.30 | 3.51 | 3.46 | 3.52 |
| ladder | 0.124 | 0.161 | 0.129 | 0.121 | 0.127 |
| int | 3.18 | 2.03 | 1.67 | 1.66 | 1.71 |
| bool | 0.057 | 0.072 | 0.058 | 0.096 | 0.059 |

- Two watched literals (faithful prototype: the current solver with the
  occurrence lists replaced by watches, same full flag, lazy split,
  reduce, shrinking): slower on 22 goals of 5 families (full6 2.0x,
  ph5 1.5x), faster on the int family only.  Stays dropped.
- Option queue: slower on ph (1.4x) and bool (1.5x to 1.9x), faster on
  int.  Stays dropped.
- Binary clauses apart: within 5 % on ph, ksat, full, ladder, bool
  (ladder +4 %), and the int family 3.18 -> 1.67 s: debruijn2, debruijn3,
  equiv3, equiv4 all 0.52x to 0.67x (equiv4 3.08 -> 1.60 s).  The
  version that a proof needs (the false literal checked on each hit)
  measures the same.  A gain on one family (two ILTP sub-families) and
  no loss over 5 % elsewhere: a candidate to adopt, not done yet (it
  needs its proof).

Bugs found by the set, fixed in 69ae7a43: lia cases4 ran out of fuel,
then out of memory: (1) the fuel counted the nodes, not the premises of
an implication, which repeat after a leaf; (2) after a leaf the reader
read again the hypotheses already in the marked goal (the formula grew
with each leaf); (3) the earlier leaf clauses were given to lia with the
new one, and lia split on each disjunction.  Leaf clauses are now
hypotheses `itp_clause C`, cleared before the theory proves a new one.

Elpi cost per call (probe, not in the set's figures): with the 135
hypotheses of sat5_7_1 in the context, an empty Elpi tactic takes 0.5 s
(0.03 s with the same formula as the goal), about quadratic in the
number of hypotheses (270 hypotheses: 0.75 to 0.9 s).  `itp read` there
takes 2.4 s for a 0.37 s search.  Reverting the Prop hypotheses first
brings itp_bool + read + close from 3.3 s to 0.8 s, but then a theory
(lia) no longer sees them: not applied.

**Whole tactic against itauto on the open set** (bench/run.sh, one
process per goal after an untimed warm-up goal, CPU 7, 3 runs, median
per goal, sums per family over the goals both prove; itp at 0cb898f0,
itauto 9.1.0 on cyp92), tactic / Qed, seconds:

| family | goals | itp | itauto | itp / itauto (tactic + Qed) |
|--------|------:|----:|-------:|----:|
| ph | 5 | 0.96 / 0.42 | 0.54 / 0.47 | 1.37 |
| ksat | 7 | 14.4 / 1.94 | 13.9 / 10.3 | 0.67 |
| full | 3 | 8.59 / 4.02 | 50.1 / 45.0 | 0.13 |
| ladder | 5 | 1.48 / 0.39 | 0.81 / 0.60 | 1.33 |
| int | 8 | 0.61 / 0.13 | 19.1 / 17.0 | 0.02 (equiv3: 0.15 s against 35.9 s) |
| bool | 7 | 1.27 / 0.20 | 0.06 / 0.05 | 13 |
| lia | 5 | 8.12 / 0.67 | 0.50 / 0.33 | 11 |

Not in the sums: equiv4, itp 3.1 / 3.2 s, itauto stopped after 500 s.
Every goal of the set is proved by itp (42/42).  Where itp is behind:
bool (itp_bool and the Elpi calls: morgan8 0.52 s against 0.02 s), lia
(the leaf clauses are not minimised: cases6 makes 3 leaves per value,
each one a call of lia and a new read: 5.9 s against 0.32 s), ksat (the
Elpi calls with 100+ hypotheses, see above: the search is 0.37 s of
3.4 s on sat5_7_1).  Some files pay a fixed 0.2 s once (ph3 Qed,
ph4 and morgan4 tactic, ladder4_2 Qed; itauto too: ph4 Qed, ladder4_3
Qed), the same in all 3 runs: a cost at a fixed point of the file, not
of the goal.

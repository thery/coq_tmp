# mitauto: measurements and attempts

Machine: one physical core, `taskset -c 2`, load < 10, Rocq 9.2
(rocq92-tofix) for mitauto, tauto and the scout; installed itauto 9.1.0 on
the switch cyp92.  PHn: itauto's benchmark/pigeon_hole.v,
`pigeon_hole false n (n-1)` (n+1 pigeons, n holes), after `simpl_pigeon`.

## Baseline (commit e1ce9c9c), set PH1..PH4

mitauto rows PH1..PH3 measured at e1ce9c9c; the PH4 run was made just
before it (same search, VM-cast Qed) and stopped after 9 min.

Time of the tactic / of Qed, in seconds.  **mitauto uses unary `nat` for atoms
and literals (each comparison linear in the number): not comparable
with itauto (machine integers, O(1) comparison).**  The comparable
timings come with the machine-integer instance of the number/set
interface (DESIGN.md), which brings the same `Uint63` axioms as itauto.

| goal | mitauto tactic | mitauto Qed | tauto | itauto vitautog | itauto |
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

The same search, written in Elpi, on the table made by `mitauto read`.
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
test-suite that `mitauto` failed on are proved (tests/Bool.v).  It uses no
number, so it does not depend on the number/set interface.

## Number/map interface (Num.v, NumInt.v; commits 1893e967, de816995)

Machine and switches as above; one job at a time, `taskset -c 2`, load
below 5 for every run (2026-12-26, 14:42 to 14:51).

**Bare VM run of `solve`**, set: the PH3 and PH4 tables dumped by
`mitauto read` (bench/r92/tables.v, 47 and 85 nodes).  Seconds.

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

**Whole tactic against itauto**, set PH1..PH4 (PH5 for mitauto only, it was
in the bench file).  Time of the tactic / of Qed, seconds.  mitauto: commit
de816995 (`IntNum`, boolean layer on); itauto 9.1.0 on cyp92.

| goal | mitauto | mitauto Qed | itauto | itauto Qed | vitautog | vitautog Qed |
|------|----:|--------:|-------:|-----------:|---------:|-------------:|
| PH1  | 0.017 | 0.002 | 0.006 | 0.003 | 0.004 | 0.002 |
| PH2  | 0.158 | 0.022 | 0.008 | 0.008 | 0.005 | 0.007 |
| PH3  | 0.372 | 0.335 | 0.021 | 0.020 | 0.015 | 0.020 |
| PH4  | 5.76  | 4.86  | 0.033 | 0.032 | 0.027 | 0.031 |
| PH5  | 78.2  | 77.6  |       |       |       |       |

mitauto is 18x (PH3) to 175x (PH4) slower than itauto on this set, and the
gap grows with the size.  The keys are now compared in one step; what
is left is the search itself: the units are a list (`assigned` scans
it) and unit propagation rescans every clause at each step, where
itauto keeps the units in a map and watches two literals per clause.

PH2 (0.158 s here, 0.065 s at e1ce9c9c): explained in the next section.

## The search after the interface (commits 0994c3aa, c724b1c3, 6fb3952e)

Same machine, one job at a time, `taskset -c 2`, load 2 to 3
(2026-12-26, 14:57 to 15:14).

**Bare VM run of `solve`**, set: the PH1..PH5 tables dumped by
`mitauto read` with the reader of each commit (bench/r92/dump5.out; PH5 has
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

On PH3..PH5 mitauto is now 2.7x (PH3) to 5.6x (PH4, PH5) slower than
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
- **Reader** (6fb3952e, Tactic.v): `mitauto read` took 0.90 s on PH5, of
  which 0.62 s was the numbering of the nodes (a linear `std.lookup`
  by unification on nodes holding unary Rocq numbers) and 0.29 s the
  type-checking of the new goal by `refine`.  Nodes are now Elpi data
  with Elpi integers, numbered through a search tree (`std.map`), and
  turned into Rocq terms once; the new goal is given by
  `refine.no_check` (the kernel checks the proof at Qed).  `mitauto read`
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
times in one file (bench/r92/ph2probe.v): the first `mitauto` takes
0.159 s, the next ones 0.043 s.  The extra 0.1 s is paid once per file,
at the first real run of the solver in the VM (the code of the solver
is prepared on first use), whatever the goal; in the bench files PH2
is the first goal the solver does not close at once.  In steady state
PH2 takes 0.043 s, below the 0.065 s of e1ce9c9c.

**Where the time goes now (PH5).**  Timed step by step on PH4 then
PH5 in one file (bench/r92/phase5.v; the sum, 0.93 s, is above the
0.764 s of the table, where earlier goals had already warmed Elpi and
the VM): `mitauto read` 0.44 s (server measure, unpinned: numbering 0.1 s,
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

Reader (`mitauto read`, PH5, bench/r92/phase5.v and probe6.v, timed with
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

| goal | mitauto | itauto (cyp92) | vitautog |
|------|----:|------:|------:|
| PH3 | 0.037 / 0.013 | 0.021 / 0.020 | 0.015 / 0.020 |
| PH4 | 0.074 / 0.037 | 0.033 / 0.032 | 0.027 / 0.031 |
| PH5 | 0.202 / 0.115 | 0.136 / 0.129 | 0.118 / 0.128 |

The bare search on PH5 (0.081 s) is now below itauto's checker (its
Qed, 0.129 s).  The tactic on PH5 is 1.5x itauto's: `itp_bool` 0.016 to
0.05 s, `mitauto read` 0.11 s, the cast 0.09 s (phase5.v); on PH4 it is
2.2x.  The Qed is below itauto's on PH5.

## Theory clause minimisation (branch itauto-feat, commit cc1cabe3)

Set: the theory set `bench/thy` (28 goals, 7 families: the paper's
examples, itauto's test-suite arith.v, cases, or, split, arith; README
there).  `bench/thy/runs.sh 3`, one goal per process, pinned on CPU 9,
load 8 to 10, medians of 3 runs (2026-12-26, 18:07 to 18:25).  Before:
the commit 0cb898f0 (whole leaf clause), with a line printed per theory
clause; after: cc1cabe3.  Theory clauses are counted exactly (they do
not depend on the machine).  lia's cache file is warm in all runs but
the first.

Theory clauses before -> after, and tactic / Qed seconds:

| goal | clauses | tactic before | after | Qed before | after | itauto tactic / Qed |
|------|--------:|------:|------:|------:|------:|------:|
| ex1 | 1 -> 1 | 0.04 | 0.04 | 0.004 | 0.004 | 0.01 / 0.007 |
| ex2 | 1 -> 1 | 0.043 | 0.045 | 0.003 | 0.002 | 0.009 / 0.005 |
| ex3 | 2 -> 1 | 0.243 | 0.048 | 0.005 | 0.003 | 0.01 / 0.006 |
| ex3z | 2 -> 1 | 0.268 | 0.05 | 0.007 | 0.005 | 0.027 / 0.018 |
| l1 | 1 -> 1 | 0.04 | 0.039 | 0.004 | 0.003 | 0.016 / 0.011 |
| cc | 1 -> 1 | 0.043 | 0.04 | 0.003 | 0.002 | 0.008 / 0.004 |
| comb2 | 0 -> 0 | 0.022 | 0.023 | 0.001 | 0.001 | 0.005 / 0.003 |
| comb3 | 1 -> 1 | 0.042 | 0.043 | 0.004 | 0.004 | 0.016 / 0.011 |
| comp_congr | 1 -> 1 | 0.043 | 0.044 | 0.003 | 0.003 | 0.009 / 0.005 |
| discr | 1 -> 1 | 0.04 | 0.04 | 0.003 | 0.002 | 0.007 / 0.003 |
| xy | 1 -> 1 | 0.051 | 0.051 | 0.007 | 0.185 | 0.009 / 0.005 |
| frame | 0 -> 0 | 0.271 | 0.272 | 0.019 | 0.019 | 0.024 / 0.01 |
| cases2 | 9 -> 5 | 0.513 | 0.301 | 0.032 | 0.013 | 0.047 / 0.029 |
| cases4 | 15 -> 7 | 1.501 | 0.409 | 0.109 | 0.026 | 0.074 / 0.222 |
| cases6 | 21 -> 9 | 5.637 | 0.57 | 0.506 | 0.062 | 0.294 / 0.037 |
| or2 | 2 -> 1 | 0.242 | 0.049 | 0.007 | 0.005 | 0.027 / 0.019 |
| or4 | 4 -> 1 | 0.351 | 0.22 | 0.016 | 0.006 | 0.029 / 0.021 |
| or8 | 8 -> 1 | 0.953 | 0.266 | 0.076 | 0.01 | 0.035 / 0.027 |
| split2 | 5 -> 1 | 0.39 | 0.052 | 0.019 | 0.005 | 0.011 / 0.007 |
| split4 | 41 -> 1 | 31.219 | 0.253 | 1.422 | 0.006 | 0.013 / 0.007 |
| split6 | - -> 1 | not run | 0.285 | | 0.008 | 0.013 / 0.007 |
| csplit2 | 5 -> 1 | 0.406 | 0.06 | 0.017 | 0.197 | 0.01 / 0.005 |
| csplit4 | 41 -> 1 | 35.441 | 0.26 | 1.541 | 0.005 | 0.011 / 0.005 |
| total | 1 -> 1 | 0.038 | 0.04 | 0.003 | 0.003 | 0.011 / 0.006 |
| abs | 5 -> 5 | 0.31 | 0.318 | 0.015 | 0.017 | 0.026 / 0.018 |
| max | 20 -> 11 | 2.6 | 0.657 | 0.288 | 0.04 | 0.04 / 0.025 |
| sign | 1 -> 1 | 0.05 | 0.05 | 0.005 | 0.006 | 0.012 / 0.007 |
| interval | 3 -> 3 | 0.319 | 0.319 | 0.014 | 0.013 | 0.034 / 0.018 |

split6 before: not run (split4 already took 31 s; 2^6 branches).

Reading:
- Fewer theory clauses on 13 goals of 27 (split6 not run before),
  never more; on the 14 others
  (one clause, or clauses that already used every premise) the times
  stay within 0.01 s, apart from the once-per-process jump below (Qed
  of xy).
- Example 2 of the paper (ex3, ex3z): 2 clauses -> 1, as in the paper's
  description of itauto.  orN: n -> 1.  splitK and csplitK (k case
  splits the theory does not need): 5 -> 1 (k = 2), 41 -> 1 (k = 4:
  31 s -> 0.25 s for lia, 35 s -> 0.26 s for congruence).  cases6:
  21 -> 9, max: 20 -> 11.
- The jump of about 0.15 to 0.2 s on some goals (ex3/or2 before, or4,
  or8, split4..6 after, the Qed of xy and csplit2 after) is a cost paid
  once per process (it moves with OCAMLRUNPARAM; bench/thy/README):
  compare goals of the same size, or the clause counts.
- mitauto is still 2x (cases6) to 22x (split6) slower than itauto on these goals (tactic); feature 2
  (fewer re-runs) is about this.

## One theory loop, the goal read once (commit 87f74995)

Set: the 28 goals of the theory set at commit 12a5cdd3 (bench/thy, a
copy of it was run), `runs.sh 3`, pinned on CPU 9, load 7 to 10, medians
of 3 runs (2026-12-26, 18:27 to 18:40).  Before: cc1cabe3 (Ltac loop:
read, close or leaf, re-read); after: 87f74995 (one Elpi call, one VM
run per round, the final close not re-run).  The theory clauses are the
same in both (same clauses, same order).

| goal | clauses | tactic before | after | Qed before | after |
|------|--------:|------:|------:|------:|------:|
| ex1 | 1 | 0.04 | 0.034 | 0.004 | 0.004 |
| ex2 | 1 | 0.043 | 0.034 | 0.002 | 0.002 |
| ex3 | 1 | 0.05 | 0.036 | 0.003 | 0.003 |
| ex3z | 1 | 0.052 | 0.039 | 0.005 | 0.006 |
| l1 | 1 | 0.04 | 0.032 | 0.003 | 0.003 |
| cc | 1 | 0.042 | 0.035 | 0.002 | 0.002 |
| comb2 | 0 | 0.026 | 0.025 | 0.001 | 0.001 |
| comb3 | 1 | 0.041 | 0.034 | 0.004 | 0.004 |
| comp_congr | 1 | 0.044 | 0.034 | 0.002 | 0.002 |
| discr | 1 | 0.042 | 0.031 | 0.002 | 0.002 |
| xy | 1 | 0.056 | 0.041 | 0.2 | 0.012 |
| frame | 0 | 0.275 | 0.281 | 0.02 | 0.018 |
| cases2 | 5 | 0.332 | 0.071 | 0.014 | 0.222 |
| cases4 | 7 | 0.433 | 0.308 | 0.028 | 0.02 |
| cases6 | 9 | 0.6 | 0.358 | 0.067 | 0.038 |
| or2 | 1 | 0.054 | 0.039 | 0.006 | 0.005 |
| or4 | 1 | 0.262 | 0.045 | 0.007 | 0.007 |
| or8 | 1 | 0.287 | 0.059 | 0.011 | 0.199 |
| split2 | 1 | 0.057 | 0.039 | 0.006 | 0.005 |
| split4 | 1 | 0.24 | 0.047 | 0.006 | 0.006 |
| split6 | 1 | 0.28 | 0.054 | 0.008 | 0.007 |
| csplit2 | 1 | 0.06 | 0.041 | 0.188 | 0.003 |
| csplit4 | 1 | 0.27 | 0.049 | 0.005 | 0.005 |
| total | 1 | 0.045 | 0.033 | 0.004 | 0.003 |
| abs | 5 | 0.366 | 0.261 | 0.019 | 0.012 |
| max | 11 -> 13 | 0.717 | 0.391 | 0.041 | 0.039 |
| sign | 1 | 0.054 | 0.04 | 0.006 | 0.006 |
| interval | 3 | 0.363 | 0.274 | 0.014 | 0.01 |

Kept.  The tactic time drops on 26 of the 28 goals, most where the
Ltac loop ran several VM runs: or4 0.26 -> 0.045 s, split4 0.24 ->
0.047 s, split6 0.28 -> 0.054 s, cases2 0.33 -> 0.071 s, max 0.72 ->
0.39 s; comb2 and frame are unchanged.  The few Qed jumps of about 0.2 s (xy and
csplit2 before, cases2 and or8 after) are the once-per-process pause
seen before (section on feature 1), not a property of the goal.  max
gets 13 clauses instead of 11 (each clause is now a premise of the goal
node, not a hypothesis, so the order of the search may differ; not
investigated further).

## Conclusions of a theory clause: False first (variant A)

Same set, same runs (on cc1cabe3, only the order of `conclusions` in
theory.elpi changed): the theory is tried first on False, then on each
positive atom, then on their disjunction, instead of disjunction, atoms,
False.  Clauses: abs 5 -> 1, max 11 -> 2, cases2 5 -> 4, cases4 7 -> 6,
cases6 9 -> 8, others equal; tactic time abs 0.37 -> 0.046 s, max 0.72
-> 0.27 s, cases6 0.60 -> 0.49 s, others within noise.  Kept (applied
on top of the one loop): a clause with conclusion False holds whatever
the positive atoms, so it closes more branches of the search.

## Theory combination: mitauto_smt = lia and congruence (Nelson-Oppen)

Set: bench/thy, 45 goals (family `no`: 10 goals of itauto's
no_test_lia.v and 2 of ours), `runs.sh 3`, CPU 9, medians of 3 runs
(2026-12-26, 19:49); itauto `smt` from the run of 18:40, same set.
Before: these goals are not provable by `mitauto lia` nor `mitauto congruence`.

| goal | clauses | mitauto_smt tactic | Qed | itauto smt tactic | Qed |
|------|--------:|------:|------:|------:|------:|
| no_list | 1 | 0.045 | 0.003 | 0.035 | 0.006 |
| no_pred | 1 | 0.051 | 0.003 | 0.026 | 0.009 |
| no_comm | 1 | 0.046 | 0.004 | 0.007 | 0.004 |
| no_sub | 1 | 0.311 | 0.008 | 0.068 | 0.016 |
| no_f1 | 1 | 0.054 | 0.204 | 0.037 | 0.009 |
| no_f2 | 1 | 0.279 | 0.008 | 0.056 | 0.014 |
| no_f3 | 1 | 0.259 | 0.01 | 0.048 | 0.01 |
| no_f4 | 1 | 0.263 | 0.007 | 0.067 | 0.015 |
| no_hg | 1 | 0.392 | 0.005 | 0.066 | 0.011 |
| no_chain | 1 | 52.296 | 0.533 | 20.127 | 0.031 |
| no_or | 2 | 0.294 | 0.005 | 0.339 | 0.013 |
| no_case | 2 | 0.287 | 0.006 | 0.337 | 0.011 |

Kept: the 12 goals are proved.  mitauto_smt is slower than itauto on 9
goals (1.3x on no_list to 6.6x on no_comm), slightly faster on no_or
and no_case (0.29 against 0.34 s), and no_chain takes 52 s (itauto
20 s; not profiled: each equality of the chain is searched among all
the pairs of shared terms, by lia then congruence).
Times near 0.25 s in this table and the next ones partly come from a
pause of about 0.2 s that each process takes once (it moves between the
warm-up goal, the timed tactic and the Qed from one build to the next;
measured on ex1: 0.23 s in the second mitauto call of a file, 0.02 s in
the third).

## Decidable atoms through a class (Dec.v, DecZ.v)

Same set and runs (19:49): `mitauto` alone, and with `PRE` = `From ItautoMC
Require Export DecZ.` (decidable equality and comparisons on Z).

| goal | mitauto | mitauto, DecZ | itauto (ZArithDec by default) |
|------|----:|----:|----:|
| em_le | FAIL | 0.035 | 0.006 |
| em_eq | FAIL | 0.034 | 0.007 |
| em_nat | 0.033 | 0.033 | FAIL |
| em_two | FAIL | 0.04 | 0.008 |
| em_mixed | FAIL | 0.276 | 0.027 |

Kept: 4 goals more with DecZ (excluded middle on Z comparisons and
equality); em_nat (equality on nat, an eqType) is proved by `mitauto` alone
and not by itauto.  Cost on the 40 other goals: the same theory
clauses except xy (1 -> 0) and no_or (2 -> 3); tactic time ex2 0.037
-> 0.037, no_hg 0.39 -> 0.43, cases6 0.31 -> 0.46, no_chain 52 -> 53 s;
on 19 goals the pause above moved into the timed tactic (ex1 0.035 ->
0.21 s), so their figures with DecZ are not comparable.
Two versions measured on the way (same set, one run of 3 each): the
facts as a hypothesis made no_chain 253 s with the booleans
`mitauto_decide P` given to the theory in the leaves, 131 s without them,
53 s as a premise of the goal (kept).

## Theory calls without the Prop hypotheses of the goal (reverted)

itauto clears the hypotheses before it calls the theory (cdcl.ml
dirty_clear).  Tried: `itp_clear` (clear every Prop hypothesis) before
`intros; tac` at each theory call.  Measured on single goals of
bench/thy (45 goals, with `PRE` = DecZ, one run each, CPU 9): no_f2
0.27 s (0.28 s without clearing in the final run: no gain), cases6 8 ->
14 theory clauses (0.55 -> 0.73 s), and
the goal of tests/Suite.v line 46 (arith.v, `~ (x = 0 \/ x = 1) -> y =
0`) is no longer proved: its leaf has only the atoms x = 1, x = 0, y =
0, and lia found the rest in the hypotheses (the implication with a
negated disjunction is kept aside by the solver, not in the leaf).
Reverted; the theory keeps seeing the hypotheses of the goal.

## One Elpi call per mitauto (facts added by the run itself)

Found on the open set bench/ (42 goals, CPU 9, one run each): with
features 3-4 the tactic time went up, ksat sat4_10_1 2.2 -> 3.1 s,
sat5_7_1 3.3 -> 4.0 s, full7 6.3 -> 7.4 s.  Cause, measured on
sat4_10_1 (40 hypotheses): an Elpi tactic that does nothing takes 0.5
to 1.0 s there (the translation of the context), and `mitauto` made three
calls (itp_dec, itp_bool, the run).  Now one call: the facts of the
boolean operators and of the decidable atoms are computed by the run
and added as one premise of the goal (`with-facts`, Tactic.v).

Set: bench/ (42 goals), 3 runs interleaved before/after, medians, CPU 9
(2026-12-26, 20:25 to 20:45).  Before: 3e5a8b48 (main with features 1,
2 and A); after: f1a691c9.  All 42 proved by both.  Sum of the tactic
times 29.9 -> 27.5 s, of the Qed times 10.0 -> 10.0 s.  ksat:
sat3_16_1 1.23 -> 1.07 s, sat4_10_1 2.26 -> 2.00 s, sat5_7_1 3.27 ->
2.60 s, sat5_7_3 3.37 -> 2.61 s; full7 6.52 -> 6.03 s; bool test_orb
0.28 -> 0.06 s; ph4 0.31 -> 0.35 s, ph5 0.50 -> 0.56 s, ladder8_2 0.41
-> 0.46 s (not profiled; the reader now also searches an instance of
MitautoDec for each atom).  The Qed of sat5_7_1 0.45 -> 0.74 s in this run is
the once-per-process pause: in one file with the same goal twice, Qed
takes 0.45 s with both versions.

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
number of hypotheses (270 hypotheses: 0.75 to 0.9 s).  `mitauto read` there
takes 2.4 s for a 0.37 s search.  Reverting the Prop hypotheses first
brings itp_bool + read + close from 3.3 s to 0.8 s, but then a theory
(lia) no longer sees them: not applied.

**Whole tactic against itauto on the open set** (bench/run.sh, one
process per goal after an untimed warm-up goal, CPU 7, 3 runs, median
per goal, sums per family over the goals both prove; mitauto at 0cb898f0,
itauto 9.1.0 on cyp92), tactic / Qed, seconds:

| family | goals | mitauto | itauto | mitauto / itauto (tactic + Qed) |
|--------|------:|----:|-------:|----:|
| ph | 5 | 0.96 / 0.42 | 0.54 / 0.47 | 1.37 |
| ksat | 7 | 14.4 / 1.94 | 13.9 / 10.3 | 0.67 |
| full | 3 | 8.59 / 4.02 | 50.1 / 45.0 | 0.13 |
| ladder | 5 | 1.48 / 0.39 | 0.81 / 0.60 | 1.33 |
| int | 8 | 0.61 / 0.13 | 19.1 / 17.0 | 0.02 (equiv3: 0.15 s against 35.9 s) |
| bool | 7 | 1.27 / 0.20 | 0.06 / 0.05 | 13 |
| lia | 5 | 8.12 / 0.67 | 0.50 / 0.33 | 11 |

Not in the sums: equiv4, mitauto 3.1 / 3.2 s, itauto stopped after 500 s.
Every goal of the set is proved by mitauto (42/42).  Where mitauto is behind:
bool (itp_bool and the Elpi calls: morgan8 0.52 s against 0.02 s), lia
(the leaf clauses are not minimised: cases6 makes 3 leaves per value,
each one a call of lia and a new read: 5.9 s against 0.32 s), ksat (the
Elpi calls with 100+ hypotheses, see above: the search is 0.37 s of
3.4 s on sat5_7_1).  Some files pay a fixed 0.2 s once (ph3 Qed,
ph4 and morgan4 tactic, ladder4_2 Qed; itauto too: ph4 Qed, ladder4_3
Qed), the same in all 3 runs: a cost at a fixed point of the file, not
of the goal.

## Reader: `<->` and a conclusion `~ A` (branch itauto-gap)

Set: the gap set (bench/gap, REPORT.md: own goals where mitauto was slower
than itauto or failed) and the open set (bench/, 42 goals).  `run.sh`
of bench/gap, one goal per process, pinned on CPU 0, load 6 to 8,
medians of 3 runs (2026-12-26, evening); A/B: the commit before
(614ee9ee) built in ~/claudeExp/itauto-gap-work/base, then this one.

Two rules of itauto's reading were missing in `rf` (Tactic.v):
- `A <-> B` was an atom, so every goal with `<->` was stuck ("the
  theory proves no clause of the leaf").  It is now read as
  `(A -> B) /\ (B -> A)` (itauto, Formula.v to_formula, case IFF); the
  meaning of the nodes is `iff` unfolded, so no proof changes.
- a conclusion `~ A` ended the premise list, so on `H -> ~ ~ X` the goal
  was the node `~ ~ X`, not decidable: the search was intuitionistic and
  the arrow rule opened 22335 sub-searches on dns4.  `prems` now goes
  through a last `~ A` as `A -> False` (itauto unfolds `not` and takes
  all the premises at once, Formula.v intro_impl): the goal is False and
  the search may reason by cases (dns4: 14 decisions, no sub-search).

Tactic / Qed, seconds, before -> after (itauto 9.1.0):

| goal | before | after | itauto |
|------|-------:|------:|-------:|
| trans3, trans6 | FAIL | 0.019 / 0.002, 0.026 / 0.005 | 0.004, 0.009 |
| idebruijn1, idebruijn2 | FAIL | 0.023 / 0.004, 0.034 / 0.011 | 0.008, 0.019 |
| iequiv2, iequiv3 | FAIL | 0.017 / 0.002, 0.063 / 0.045 | 0.011, 13.6 |
| dns2, dns3, dns4 | 0.031, 0.32, 3.48 / 3.67 | 0.020, 0.022, 0.026 / 0.005 | 0.005, 0.008, 0.011 |

Open set: no goal changes beyond noise (ratios 0.92 to 1.13, the largest
on goals under 0.03 s: dneg2 0.015 -> 0.017 s).  Kept; tests/Reader.v.

## The whole tactic against itauto again, after features 1-4 and the reader fix (main 83bb7c30)

Set: the open set (bench/, 42 goals, unchanged).  `run.sh itp` and
`run.sh itauto`, one goal per process, pinned on CPU 7, load 6 to 7,
3 rounds each, medians per goal summed per family over the goals both
tools prove (itauto stopped on equiv4).  Before: 5b34d72d (rounds of
20:22 to 20:40); after: 83bb7c30 (20:51 to 21:08, 2026-12-26).  itauto
is the same program in both: its sums moved by under 1.5 % per family.

Tactic + Qed seconds, itp before -> after, itauto, ratio after:

| family | goals | itp 5b34d72d | itp 83bb7c30 | itauto | itp / itauto |
|--------|------:|------:|------:|------:|------:|
| ph | 5 | 1.39 | 1.66 | 1.03 | 1.62 |
| ksat | 7 | 16.34 | 15.48 | 24.04 | 0.64 |
| full | 3 | 12.61 | 11.35 | 94.73 | 0.12 |
| ladder | 5 | 1.87 | 2.10 | 1.52 | 1.38 |
| int (both prove) | 9 | 0.75 | 0.77 | 35.69 | 0.02 |
| bool | 7 | 1.47 | 1.33 | 0.11 | 12 |
| lia | 5 | 8.79 | 0.80 | 0.80 | 1.00 |

- lia: 8.8 -> 0.80 s, now level with itauto (cases6 5.87 -> 0.32 s
  tactic, itauto 0.32 s): the theory clause minimisation (cc1cabe3) and
  the one-call loop (87f74995).  cases4 is still 0.30 s against 0.09 s.
- ksat 5 % faster (sat5_7_1 3.4 -> 2.8 s tactic: one Elpi call), full
  10 %, bool 10 %.
- ph +19 % and ladder +12 % (ph5 0.51 -> 0.62 s, ladder8_2 0.42 ->
  0.50 s tactic; the jumps of ph3 and ladder4_2 are the once-per-process
  pause moving from the Qed to the tactic).  Bisected below.

Bisected on 6 goals (ph4, ph5, ladder5_3, ladder6_2, ladder8_2,
sat3_20_1), the sources of each commit built in
~/claudeExp/itauto-work/commits, CPU 7, 3 rounds, median tactic
seconds.  The slowdown comes with 76a6f558 (decidable atoms, Dec.v):
ph5 0.50 (87f74995) -> 0.67 (76a6f558) -> 0.63 (f1a691c9, one Elpi
call); 451021a8, the reader fix on top of 87f74995 without it, is at
0.52.  Variants of 83bb7c30's dec.elpi, same runs:

| goal | 87f74995 | 83bb7c30 | atoms walked, no class search | no dec-facts |
|------|------:|------:|------:|------:|
| ph4 | 0.316 | 0.340 | 0.307 | 0.309 |
| ph5 | 0.460 | 0.556 | 0.477 | 0.489 |
| ladder5_3 | 0.328 | 0.394 | 0.337 | 0.348 |
| ladder6_2 | 0.299 | 0.350 | 0.340 | 0.301 |
| ladder8_2 | 0.391 | 0.498 | 0.396 | 0.418 |
| sat3_20_1 | 1.639 | 1.581 | 1.276 | 1.368 |

The cost is the type-class search for an instance of `ItpDec`, one per
atom (`dec-fact`, coq.elaborate-skeleton), which fails on every atom of
these goals (atoms `p i j`, no instance); the walk over the atoms is
cheap.  Not fixed here (dec.elpi is the decidable-atoms feature).

## Split choice: a clause with a positive literal on an atom first (branch itauto-gap)

Same protocol as the reader entry (bench/gap run.sh, CPU 0, medians of 3,
A/B against the commit before, built in ~/claudeExp/itauto-gap-work/base).

`split_scan` took the first open clause with a positive literal.  On
graph colouring written as CNF (`~ c u j \/ ~ c v j` for each edge,
bench/gap col*) these edge clauses come first, and their positive
literals are the compound nodes `~ c u j`: the search branched on
edges, not on the colours of a vertex (col6: 15358 decisions, against
205 for the same problem written `c u j -> c v j -> False`).  Now the
first open clause with a positive literal on an atom is taken, else the
first with a positive literal, else the first (Solver.v `pos_atom`,
`split_scan`; proof `split_scanP` follows the new candidate).  A split on
an atom decides an atom of the goal; a split on a compound literal only
one of its definitions.  itauto (Formula.v find_split) searches its
clause map by the key of the watched literal, positive literals first;
that its atoms come first in that order is read from its code, not
measured.

Tactic / Qed, seconds, before -> after (itauto 9.1.0 for reference):

| goal | before | after | itauto |
|------|-------:|------:|-------:|
| col4 | 0.164 / 0.015 | 0.165 / 0.012 | 0.041 |
| col5 | 0.405 / 0.141 | 0.296 / 0.038 | 0.233 |
| col6 | 10.69 / 9.94 | 0.807 / 0.159 | 1.085 |
| colimp4..6, psat8..16, dsat8..16 | | x0.96 to x1.05 (tactic) | |

Open set (42 goals): tactic within x0.87 to x1.12 (above x1.05: morgan4
1.12, cases6 1.09, ladder6_2 1.09; morgan4 run 6 more times: 0.168 ->
0.172, noise; cases6 and ladder6_2 not rerun).  One goal is slower in the search:
sat4_10_1, Qed 0.172 -> 0.248 s (x1.4, recheck of 6 runs), tactic 1.65
-> 1.74 s (x1.05): the order of the splits changed.  sat3_20_1 is
faster (Qed 0.202 -> 0.159).  Kept.

## Booleans read as connectives (branch itauto-gap)

Same protocol (bench/gap run.sh, CPU 0, medians of 3, A/B against the
step before, acb75169).

The boolean operators were facts added as a premise (`a && b -> a`,
`a && b -> b`, `a -> b -> a && b`, ... for each operator met), the
operator itself staying an atom.  On bsat16 this gave 784 clauses,
against 56 for the same problem written with Prop connectives.  Now
the reader rewrites the goal and the hypotheses: `is_true (a && b)`
becomes `is_true a /\ is_true b`, and so on for `||`, `==>`, `~~`,
`if then else` (`(c -> a) /\ (c \/ b)`), `true`, `false`, `x = true`,
`x = false` (`~ x`) and `x = y` (`x <-> y`), down to the bool atoms
(bool.elpi `tr`, `trb`), with a proof of `T <-> T'` from the lemmas of
BoolForm.v; the hypotheses are used through it, the goal is proved
back through it.  This is itauto's reading (Formula.v to_formula, the
cases of BForm).  `with-facts` now adds only the facts of the decidable
atoms.

Tactic / Qed, seconds, before -> after:

| goal | before | after |
|------|-------:|------:|
| bsat8 | 3.44 / 1.23 | 0.35 / 0.06 |
| bsat12 | 6.78 / 1.86 | 0.56 / 0.08 |
| bsat16 | 14.15 / 2.89 | 1.10 / 0.28 |
| esat8 | 6.09 / 1.89 | 0.36 / 0.06 |
| esat12 | 11.66 / 2.51 | 0.58 / 0.08 |
| esat16 | 24.43 / 5.34 | 1.10 / 0.28 |
| psat, dsat (no bool operator) | | x0.94 to x1.05 |

bsat16 now runs at 1.2 times dsat16, its Prop twin (0.89 s / 0.72 s for
the read phase).  Open set bool family: morgan2/4/8 tactic x0.55, x0.12,
x0.13; orb_true, andb_diag, neg_involutive, test_orb x0.43 to x0.82,
Qed lower too (test_orb 0.124 -> 0.002 s).  Other families: tactic x0.86
to x1.08.  One Qed changed without reason found: equiv3 (no boolean),
0.045 -> 0.15 s in its bench file, over 6 runs; with the same goal alone
in a file (no earlier `mitauto` call) both versions take 0.045 s, and the
proof table printed by `elpi mitauto read` is the same; the extra time is
partly system time (0.02 s), a garbage collection is a guess, not
checked.  equiv4 is unchanged (2.37 -> 2.41 s Qed).

bench/gap phase files: `elpi itp_bool` removed (the translation is part
of `elpi mitauto read`), and `itp_close` called through Ltac2 (it became an
Ltac2 function on main).

## Reading cost: the Prop hypotheses moved into the goal (branch mitauto-reader)

Same protocol (bench/gap run.sh, CPU 0, medians of 3, A/B against
82164e1e).

Profile of the Elpi call on colimp6 and sat4_10_1 (tactic 0.75 s and
1.52 s): reading (tr, rf) 0.05 / 0.09 s, solver rounds 0.09 / 0.23 s,
table and proof term 0.03 / 0.07 s, refine 0.01 / 0.02 s; the facts of
the decidable atoms (dec.elpi, not changed here) 0.20 / 0.17 s.  The
rest, 0.33 / 0.88 s, is outside the Elpi program: the translation of the
goal's context into Elpi at the call (an Elpi tactic that does nothing:
0.09 / 0.30 s) and the creation of the new goal in that context at the
end (refining with a hole and nothing else: about 0.5 s on sat4_10_1).
Both grow with the hypotheses of the context (40 on sat4_10_1).  With
the hypotheses reverted before the call: 0.23 / 0.66 s.

So plain `mitauto` (no theory) first moves the Prop hypotheses without
body into the goal, in their order (Ltac2 `itp_revert`); the formula and
the table are the same (checked on full7: same `itp_goal`).  `mitauto
tac` keeps them in the context: a theory may use them (tests/Suite.v,
lia on a leaf clause needs the context).

The boolean premises then go through the goal translation, one
equivalence per premise (bool.elpi `tr-back`: `fun h1 .. hn => ..`): one
equivalence on the whole goal, `itp_iff_imp` nested n times, gave bsat16
Qed 0.28 -> 0.87 s (each level holds the rest of the goal).  Building the
n binders in Elpi is still more than linear (bsat8, 12, 16: 0.07, 0.15,
0.36 s); a `sigma H\ if ..` under each binder doubled it (removed).

Tactic / Qed, before -> after: col4-6 x0.25 to x0.61, colimp4-6 x0.22 to
x0.60, psat/dsat x0.42 to x0.65, bsat/esat x0.81 to x0.91 (tactic).  Open
set: sat family x0.35 to x0.48 (sat4_10_1 1.53 -> 0.53 s), ladder x0.24
to x0.78, full x0.61 to x0.78, ph x0.83 to x0.98, others x0.94 to x1.06.
Slower Qed, rechecked with 6 interleaved runs: full7 2.42 -> 3.04 s
(x1.26; with an isolated file 2.39 -> 2.65 s), sat4_10_1 0.229 -> 0.262 s,
bsat12 0.079 -> 0.088 s, esat12 0.080 -> 0.091 s; the table is the same.
A garbage collection (see "Where the Qed time goes"): with `Optimize
Heap` just before Qed, full7 takes 2.65 s with the hypotheses in the
goal and 2.63-2.66 s with them in the context (2 runs each).
Sums tactic + Qed: full7 6.95 -> 6.16 s, sat4_10_1 1.78 -> 0.81 s.  These
figures are from before the merge of the dec.elpi change of main.

equiv3 (Qed 0.045 -> 0.14 s when preceded by another `mitauto` in its
file): also a garbage collection, 0.044 s with `Optimize Heap` just
before Qed (2 runs).

## The class search only on the atoms an instance may decide (dec.elpi)

The fix of the slowdown above.  `dec-facts` reads the instances of
`MitautoDec` once per call and keeps, for each, the head of the
propositions it decides (or "any" when that head is an argument of the
instance).  An atom is searched only if its head is one of them or may
unfold (a let-bound variable, a transparent constant); atoms headed by a
variable of the context, an inductive type, a constructor or an opaque
constant cannot match any instance and are skipped, so no fact is lost.

Set: the open set (42 goals) and the family dec of bench/thy (5 goals,
`PRE` = DecZ), one goal per process, CPU 7, 3 rounds (21:32 to 21:47),
medians; before: 9a6928ba, after: the same with this dec.elpi (measured
before the rename to mitauto, same code).  Family sums, tactic / Qed
seconds:

| family | before | after |
|--------|-------:|------:|
| ph | 1.266 / 0.268 | 0.951 / 0.416 |
| ladder | 1.805 / 0.187 | 1.448 / 0.383 |
| ksat | 12.43 / 2.47 | 11.72 / 2.44 |
| full | 7.60 / 3.54 | 7.44 / 3.54 |
| int | 3.72 / 3.28 | 3.71 / 3.33 |
| bool | 0.904 / 0.346 | 0.900 / 0.365 |
| lia | 0.715 / 0.042 | 0.731 / 0.040 |
| dec (bench/thy) | 0.370 / 0.025 | 0.397 / 0.025 |

- Tactic + Qed: ph 1.53 -> 1.37 s, ladder 1.99 -> 1.83 s, ksat 14.9
  -> 14.2 s; ph5 0.58 -> 0.51 s, ladder8_2 0.48 -> 0.41 s, sat4_10_1
  2.24 -> 1.88 s (tactic).  The Qed rise on ph and ladder is the
  once-per-process pause moving from the tactic to the Qed (ph3 and
  ladder4_2: 0.2 s each).
- Other families within noise.  dec: the same theory clauses, all 5
  proved (em_mixed 0.25 -> 0.28 s tactic, others within 0.002 s).
- All 42 + 5 goals proved before and after.  Kept.

## Where the Qed time goes (bench/qed.sh, open set)

Set: the open set without the bool family (35 goals, 6 families).
Tool: bench/qed.sh.  Each goal is run three ways, and each difference
gives one part:

- **rest:** the solver goal is closed by an axiom.  Qed then checks the
  table, the term that uses the marked goal, and the proofs of the theory
  clauses and of the facts.
- **meaning:** the goal is closed by `solve_sound` with an axiom for the
  run.  Qed adds the conversion of the meaning of the goal node with F.
- **solver:** the real tactic.  Qed adds the run of the solver in the VM.

One process per goal and variant, CPU 9, 3 runs, median per goal, at
82164e1e (2026-12-26, evening, load 6 to 10).  Sums per family, in
seconds:

| family | goals | rest | meaning | solver | Qed |
|--------|------:|-----:|--------:|-------:|----:|
| ph | 5 | 0.05 | 0.02 | 0.18 | 0.25 |
| ksat | 7 | 0.93 | 0.11 | 1.31 | 2.35 |
| full | 3 | 0.11 | 0.07 | 3.31 | 3.49 |
| ladder | 5 | 0.04 | 0.02 | 0.12 | 0.18 |
| int | 9 | 0.02 | 0.01 | 3.40 | 3.42 |
| lia | 5 | 0.03 | 0.01 | 0.01 | 0.04 |
| all | 34 | 1.18 | 0.24 | 8.33 | 9.73 |

- **Solver: 86 % of the Qed time.**
  - full7 (2.99 s) and equiv4 (3.14 s) make 6.1 s of it.
  - The kernel runs the same search as the tactic: on these two goals
    the solver part of Qed equals the solver run inside the tactic
    (`coq.reduction.vm.norm` in `rounds`).
  - So any gain on the search counts twice: once in the tactic, once in
    Qed.
- **Rest: 0.93 s on ksat, a garbage collection, not the proof.**
  - sat5_7_1 and sat5_7_3 take 0.36 s each.  sat4_10_1 takes 0.05 s.
  - With `Optimize Heap` (Gc.compact) just before Qed, sat5_7_1 drops
    0.364 -> 0.051 s and sat4_10_1 0.047 -> 0.039 s (2 runs each).
  - The term itself is as cheap as on the other goals.  A major
    collection of the large heap left by the tactic (135 hypotheses in
    the Elpi context) falls in Qed.
- **Meaning conversion: small.**  At most 0.037 s per goal (full6).
- **Theory clauses and facts (lia family): 0.03 s in all.**  The theory
  proofs cost nothing measurable at Qed.

Conclusion: no Qed-specific gain is worth taking.  The general lever is
the search itself.  The measured candidate is "binary clauses apart"
(see "Every PH-only decision again" above).  It halved the int family's
bare run (3.18 -> 1.67 s, equiv4 3.08 -> 1.60 s) and stayed within 5 %
on the other families.  It needs its proof, so it is not adopted yet.
Nothing on full7 found yet: it has 2^7 clauses of 7 literals, so binary
clauses do not apply.

## Cleaning pass on the code of the day (branch mitauto-clean)

Readability only; no change of behaviour intended.
- dec.elpi: `head-gref` (the head of a term is a global reference) used by
  `inst-head`, `rigid` and `candidate`: one test where the global/pglobal
  pair was written three times.  `rigid` now takes the atom, not its head.
- util.elpi: `add-new` (add to a list once), replacing `add` in no.elpi
  and the last two clauses of `atoms` in dec.elpi.
- no.elpi: `hyp-shared`, a named predicate for the fold over the
  hypotheses (was an inline lambda with `if`), like `hyp-atoms` in dec.elpi.
- DecZ.v: `Z_ge_spec`, `Z_gt_spec` renamed `itp_Z_geP`, `itp_Z_gtP`
  (mathcomp name for a reflect lemma, mitauto prefix).
- bool.elpi: the line `pred tr-back ...` was glued to the end of the
  comment above it, so tr-back had no declaration (Elpi warned
  "Undeclared global tr-back"); restored.
- Comments made to match the code: dec.elpi `atoms` (lists the
  connectives it walks), Dec.v header (the facts come from the goal and
  its hypotheses and form one premise).
- make test output identical (Print Assumptions included) before/after.
- Not changed, noted: `atoms` (dec.elpi) does not walk `<->`, while the
  reader does; a decidable atom under `<->` gets no fact.  Adding the
  clause changes behaviour, so it is left for a decision.

## Dropping the premises a theory clause can do without (theory.elpi shrink)

After `core` (the premises the theory's proof uses), each remaining
premise is dropped in turn when the theory still proves the clause
without it (deletion-based minimisation of an unsatisfiable core).  The
proof term only tells which premises a proof used, not which ones it
needs: on cases6 lia proves `x = k -> 0 <= x` from the premise `x = k`
while the hypothesis `x = 0 \/ .. \/ x = 6` gives `0 <= x` alone.

Set: the open set (42 goals) and bench/thy (45 goals, family dec with
`PRE` = DecZ), one goal per process, CPU 7; before: 24a86ce8.

Variant 1, every clause shrunk (2 rounds of 3 for bench/thy, the third
refused by the load check, load >= 10): cases6 8 -> 2 clauses, cases
family 1.01 -> 0.84 s, but no_chain 58.2 / 55.0 -> 186.0 / 177.9 s
(the failing tries of itp_smt, Nelson-Oppen, are expensive): the family
no 3.1x slower.  Not kept.

Variant 2, kept: a clause is shrunk only when its conclusion is already
the conclusion of an earlier clause (the same conclusion coming back
with other premises is the sign that they are not needed); the failing
tries are paid only then.  cases6: 8 -> 3 clauses (`x = 0 -> 0 <= x`,
`x <= 6`, `0 <= x`).

Variant 2, 3 rounds (22:22 to 22:55, 2026-12-26; the rounds the load
check refused were run again), medians, family sums tactic / Qed
seconds, before -> after:

| family | before | after | ratio |
|--------|-------:|------:|------:|
| ph | 1.104 / 0.228 | 1.092 / 0.226 | 0.99 |
| ksat | 11.16 / 2.41 | 11.15 / 2.41 | 1.00 |
| full | 7.50 / 3.54 | 7.38 / 3.53 | 0.99 |
| ladder | 1.398 / 0.361 | 1.389 / 0.368 | 1.00 |
| int | 3.73 / 3.51 | 3.74 / 3.50 | 1.00 |
| bool | 0.212 / 0.038 | 0.227 / 0.041 | 1.07 |
| lia | 0.729 / 0.039 | 0.271 / 0.213 | 0.63 |
| thy cases | 0.863 / 0.032 | 0.747 / 0.022 | 0.86 |
| thy no | 57.00 / 0.72 | 56.91 / 0.74 | 1.00 |
| thy or, split, arith, suite | 2.11 / 1.06 | 2.05 / 1.06 | 0.98 |
| thy paper | 0.148 / 0.013 | 0.156 / 0.014 | 1.06 |
| thy dec | 0.355 / 0.190 | 0.371 / 0.191 | 1.03 |

- Theory clauses: cases2 4 -> 3, cases4 6 -> 3, cases6 8 -> 3; the
  same on every other goal.  Open set: cases4 0.276 -> 0.068 s,
  cases6 0.318 -> 0.068 s (tactic; the Qed 0.19 s of cases6 is the
  once-per-process pause).
- bool (no theory call, so no shrink) and paper (goals of 0.04 s,
  +0.003 s each) are noise; no family is slower by more than 10 %.
- All 87 goals proved before and after.  Kept.

## Facts of the decidable atoms from the reader's table (dec.elpi, Tactic.v read-facts)

dec.elpi walked the formula with its own list of connectives (`~`, `/\`,
`\/`, `->`), not the reader's: an atom met only under `<->` got no fact
(tests/Dec.v em_iff: `(x <= y <-> p) -> p \/ ~ p` on Z, not proved
before).  Now the goal and hypotheses are read first, the candidates for
`MitautoDec` are the Prop atoms of the reader's table (every connective
the reader reads, by construction), and the facts are read into the same
table as one more premise of the goal node.  dec.elpi loses its walk.

Set: open set (42 goals) and bench/thy (45 goals, dec with `PRE` = DecZ),
CPU 7, before 15a44a0c, after this commit, 4 rounds (the first partly
refused by the load check: 3 runs for 5 goals of bench/thy), medians,
23:02 to 23:42.  Family sums tactic + Qed, ratio after / before: ph 0.95,
ksat 0.98, full 0.99, ladder 0.99, int 1.00, bool 0.99, lia 1.02; bench/thy
no 1.00, cases 1.01, or 1.04, split 0.99, paper 0.99, arith 0.99, suite
0.98, dec 0.98.  The same theory clauses on every goal; all goals proved
before and after.  Kept.

## Where the time of the int family goes (measured, nothing changed)

Set: the 10 goals of the family int of the open set.  Steps of mitauto
(`elpi mitauto read`, a bare VM run of `solve`, `itp_close`), CPU 7, 3
runs, and the counters of bench/gap/Count.v (exact): units, decisions,
arrow sub-searches, steps, clauses, kept implications.  itauto: tactic /
Qed from the rounds of 20:51 (CPU 7).  2026-12-26, 23:45.

| goal | units | dec. | arrow sub-searches | read | VM | mitauto tactic / Qed | itauto |
|------|------:|----:|------:|------:|------:|------:|------:|
| impl | 8 | 0 | 1 | 0.025 | 0.001 | 0.027 / 0.002 | 0.007 / 0.004 |
| dneg2 | 13 | 2 | 0 | 0.025 | 0.001 | 0.027 / 0.003 | 0.007 / 0.004 |
| dneg4 | 55 | 14 | 0 | 0.025 | 0.002 | 0.029 / 0.005 | 0.010 / 0.008 |
| dneg6 | 223 | 62 | 0 | 0.027 | 0.008 | 0.038 / 0.012 | 0.027 / 0.025 |
| equiv2 | 28 | 0 | 6 | 0.026 | 0.002 | 0.030 / 0.004 | 0.019 / 0.015 |
| equiv3 | 725 | 0 | 168 | 0.033 | 0.058 | 0.093 / 0.06 | 18.8 / 16.6 |
| equiv4 | 25943 | 0 | 6295 | 0.044 | 3.01 | 3.10 / 3.17 | over 500 s |
| debruijn1 | 52 | 0 | 7 | 0.032 | 0.004 | 0.036 / 0.007 | 0.014 / 0.011 |
| debruijn2 | 128 | 0 | 13 | 0.041 | 0.010 | 0.050 / 0.015 | 0.030 / 0.023 |
| debruijn3 | 234 | 0 | 19 | 0.055 | 0.019 | 0.248 / 0.026 | 0.056 / 0.045 |

(debruijn3's tactic holds the once-per-process pause of 0.2 s.)

- The search is not where mitauto loses: on the 8 small goals the VM run
  is 0.001 to 0.019 s; mitauto is slower than itauto by a nearly fixed
  0.02 s, the read.  On equiv3 and equiv4 the search is long (168 and
  6295 arrow sub-searches) but itauto is 200x slower or does not finish.
- The read is mostly the compilation of the Elpi program, at every call.
  With `Set Debug "elpitime"` on impl: `get_and_compile` 0.020 s, the
  query itself 0.005 s.  rocq-elpi 3.7.0 keeps its compiled programs in
  `compiler_cache_code`, a local summary (src/rocq_elpi_programs.ml); an
  entry added during a tactic is not kept, so a file that uses mitauto
  but declares no Elpi program of its own compiles the base program
  again at every call.  One `Elpi Tactic noop. Elpi Accumulate lp:{{
  solve _ _. }}.` in the file (a toplevel compilation of the shared
  base) brings `get_and_compile` to 0.005 s and the read of impl from
  0.024 to 0.011 s (debruijn3 tactic 0.070 -> 0.058 s), 3 runs each.
- A general fix is in rocq-elpi, not in mitauto: keep the compiler cache
  filled by a tactic (or fill it when the library that declares the
  program is loaded).  A dummy declaration per user file would be a
  trick, not applied.  With the fix the small int goals would be at
  about 0.010 to 0.015 s of tactic against itauto's 0.007 to 0.03 s.

## `mitauto tac` with the hypotheses in the goal; the boolean wrappers (branch mitauto-theory)

Same protocol (CPU 0, medians of 3, A/B).

- `mitauto tac` now also moves the Prop hypotheses into the goal
  (`itp_revert`, before: plain `mitauto` only).  The theory still sees
  them: each leaf call runs with the premises of the goal declared as
  hypotheses of its context (Tactic.v `theory-in`), and the ones its
  proof uses become premises of the clause.  Tried first: giving them to
  the theory as premises of the leaf.  The clause minimisation then
  drops only leaf premises, so the hypotheses came back in every clause
  (cases4: 3 -> 6 clauses), and the facts of the decidable atoms, a
  premise of the goal then, went to Nelson-Oppen too (no_f2 0.14 ->
  0.35 s).  With `theory-in` and without the facts: the clauses are the
  same as before on bench/thy.
- The goal is read by `tr` once: the premises one by one
  (`prem-infos`), the rebuilding of the proof (`tr-back`) from what that
  pass recorded.  The per-premise wrappers `fun h1 .. hn => ..` are built
  with the recorded premises given as clauses (`prem-at`), not as a list
  carried down the n binders (Elpi copies the arguments of a call under
  `pi` at each level): bsat8/12/16 0.07 / 0.15 / 0.36 -> 0.017 / 0.030 /
  0.053 s for that part.
- A first version cost plain `mitauto` 4 to 13 % more tactic time on the
  sat families (sat5_7_1 0.659 -> 0.731 s): the new pass walked and
  copied every premise, and type-checked each one (`is-prop`).  Now `tr`
  is skipped on a formula with no boolean operator under `is_true` and
  no equality on bool (bool.elpi `has-bool`, a walk that builds
  nothing), and `is-prop` recognises the connectives, `is_true` and the
  equalities by their head (read of sat5_7_1: 0.12 -> 0.10 s).

A/B against 0605ebc3 (before the merge of main's read-facts), tactic /
Qed: bsat8-16 and esat8-16 tactic x0.58 to x0.78 (bsat16 0.999 -> 0.575
s; Qed 0.268 -> 0.302 s); psat, dsat, sat, col, colimp, ladder, full
x0.93 to x1.06 (sat5_7_1 0.659 -> 0.627 s, full7 2.781 -> 2.737 s).
Open set: no goal lost, sums 10.85 -> 10.53 s (tactic), 7.29 -> 7.58 s
(Qed).  bench/thy: the same 41 goals proved (the 4 em_* fail on both),
same clause counts, sum tactic 38.72 -> 38.00 s, Qed 0.66 -> 0.90 s.
The Qed rises are 0.1 s jumps that move between tactic and Qed from one
version to the other (or8 tactic 0.142 -> 0.037 s, Qed 0.005 -> 0.101 s;
debruijn3, ph3 the same), the garbage collections of "Where the Qed
time goes".

After the merge of main's `read-facts` (the facts read after the goal,
so the theory gets the premises of the goal read, without them), A/B
against a24e9ac3: bsat/esat tactic x0.59 to x0.77, others x0.95 to
x1.05; open set no goal lost, tactic 10.66 -> 10.51 s, Qed 7.46 -> 7.61
s; bench/thy same goals and clauses, tactic 38.40 -> 38.13 s, Qed 0.64
-> 0.80 s (the same 0.1 s jumps).  bsat16 / esat16 Qed 0.268 -> 0.304 s
in the A/B; with `Optimize Heap` just before Qed 0.235 s on both
(3 runs each): a garbage collection, the term costs the same.

## The em_* goals of bench/thy (branch mitauto-em)

em_le, em_eq, em_two, em_mixed fail on main (d702a887) because bench/thy
runs with `PRE` empty: their atoms are on Z, whose decidability
instances are in DecZ.v, not loaded by `mitauto`.  Each goal needs
excluded middle on such an atom with an arbitrary conclusion `p`, which
does not hold intuitionistically, so the failure is right.  Marked as
expected failures in bench/thy/README.md.

Cost of loading DecZ for the whole set, measured (CPU 0, medians of
3, d702a887): the four pass (em_le 0.018, em_eq 0.018, em_two 0.021,
em_mixed 0.133 s tactic).  Clauses change on two goals: no_or 2 -> 3,
xy 1 -> 0.  Tactic + Qed: no family 37.36 -> 37.62 s.  The small
families move by 0.1 s jumps (the once-per-process pause; with DecZ it
falls in the timed part of more goals: abs, max, sign, or4, split4).
Beyond those: cases4 and cases6 about +0.05 s each, the others
+0 to +0.01 s.  Not loaded by default here: loading it from Tactic.v
would make every user depend on Stdlib ZArith.  Open choice.

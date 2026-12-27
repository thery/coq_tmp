# Where mitauto loses time against itauto: the gap set

Our own goals of four kinds, 2 to 4 sizes each. `gen.ml` writes `Gap.v`
and one file per goal and tool.  mitauto is at commit e7d587fd (origin/main)
and runs on rocq92-tofix; itauto 9.1.0 runs on cyp92.  Every run is pinned
with `taskset -c 0 nice -n 19`, under `ulimit -v 4000000`, one job at a
time, at load 6 to 8.  Times are the median of 3 runs, in seconds,
tactic / Qed.  The counters come from `Count.v`, an unproved counting copy
of the search (same steps): they are exact and do not depend on the
machine.  No timeout and no step budget decided any outcome.

Scripts:
- `run.sh mitauto|mitautofix|itauto|phase [N]`: N runs per goal.
- `median.sh FILE`: the median per goal.
- `count.sh`: the counters.

`mitautofix` is a prototype, not a change to mitauto: `unfold iff, not in *; mitauto`.

## Summary

| kind | goal | mitauto | mitautofix | itauto | cause |
|------|------|----:|-------:|-------:|-------|
| colouring as CNF (K_n, n-1 colours, `~a \/ ~b`) | col4 / col5 / col6 | 0.17 / 0.41 / 10.6 | same | 0.04 / 0.23 / 1.09 | choice of the clause to split on |
| same, written `a -> b -> False` | colimp4 / 5 / 6 | 0.06 / 0.30 / 0.72 | same | 0.03 / 0.19 / 0.36 | reading in Elpi (fixed cost) |
| 3-SAT over bool, `is_true (x \|\| negb y \|\| z)` | bsat8 / 12 / 16 | 4.9 / 9.7 / 19.5 | same | FAIL | boolean layer (`itp_bool` facts) |
| same, `(..) = true` | esat8 / 12 / 16 | 8.5 / 15.7 / 33.4 | same | 0.26 / 0.47 / 0.63 | boolean layer |
| same clauses, Prop connectives on `is_true (b i)` | dsat8 / 12 / 16 | 0.30 / 0.46 / 1.03 | same | 0.22 / 0.31 / 0.63 | (the target of a boolean reader) |
| same clauses over Prop | psat8 / 12 / 16 | 0.28 / 0.42 / 0.97 | same | 0.21 / 0.30 / 0.62 | reading in Elpi |
| double-negation shift, n pairs | dns2 / 3 / 4 | 0.03 / 0.32 / 3.48 | 0.021 / 0.022 / 0.026 | 0.005 / 0.008 / 0.011 | the conclusion `~ A` is not flattened |
| `<->` | trans3, trans6, idebruijn1-2, iequiv2-3 | FAIL (all 6) | 0.02 to 0.065 | 0.004 to 0.019, iequiv3 13.6 | no reading of `<->` |

Qed, same goals (mitauto / mitautofix / itauto): col6 10.2 / 10.3 / 0.83, dns4
3.67 / 0.005 / 0.009, bsat16 2.83 / 2.86 / FAIL, esat16 5.24 / 5.19 / 0.33,
iequiv3 FAIL / 0.045 / 12.1.

What does NOT explain the gap here: extraction.  `itauto tac` runs its
extracted search in OCaml (`gen_conflicts`), then runs the verified
solver again with `vm_compute` (`vitautog`, theories/Itauto.v).  So its
tactic time also includes one search in the VM, as ours does.  Its Qed
is a third run in the VM.  None of these goals needs the theory, so mitauto
makes one solver round (one `mitauto read`, one VM cast); there is no
re-run loop.  Watched literals were not tested on these goals.  Hash-consing,
lia/Zify and native_compute do not apply to them.

## 1. Graph colouring as CNF

Steps of mitauto on col6 (phase, median of 3):
- `itp_bool` 0.22
- `mitauto read` 0.49
- bare VM run of `solve` 9.83
- VM cast 9.79, Qed 9.41

On colimp6 (the same problem written `a -> b -> False`): 0.22 / 0.46 /
0.07 / 0.10 / 0.10.

Counters (decisions, units):

| goal | solver split | prototype split |
|------|-------------:|----------------:|
| col4 | 22, 227 | 9, 107 |
| col5 | 382, 3610 | 40, 446 |
| col6 | 15358, 145902 | 205, 2302 |
| colimp6 | 205, 1192 | 205, 1192 |

Bare VM time of the counting copy on col6: 10.1 s with the solver's split,
0.11 s with the prototype split.

Cause: the choice of the clause to split on.  `find_split` takes the first
open clause that still has a positive literal.  In col, the edge clauses
`~ c u j \/ ~ c v j` have two positive literals (on the nodes `~ c u j`),
and they come before the colour clauses.  So the search branches on
edges, not on the colours of a vertex.

The prototype split (Count.v, `split_scan1`) first takes a clause with a
positive literal on an atom, then one with any positive literal, then the
first clause.  It makes col take the same search as colimp: 75x fewer
decisions on col6.  It changes no other goal of the set by more than a
few decisions: psat16 goes from 173 to 207 decisions (0.085 s to 0.097 s,
one run), and dsat8 from 17 to 16.

itauto is slowed down by this form too (col6 1.09 s against 0.36 s for
colimp6), but much less.  Guess, not checked: its `find_split` scans the
clauses in the order of the key of the watched literal
(Formula.v:7592 `select_in_wmap`, Patricia tree), and atoms are created
first, so they have small keys.

Not a missing feature: a heuristic.

Estimated gain on col6: tactic 10.6 s to about 0.8 s (colimp6's 0.72 s
plus the extra nodes), Qed 10.2 s to about 0.1 s.  This estimate comes
from the bare VM runs (10.1 s to 0.11 s); the whole tactic with the
prototype split was not run.

What is left after that (colimp6: 0.72 s against 0.36 s) is the Elpi side.
`itp_bool` takes 0.22 s even though the goal has no boolean, and
`mitauto read` takes 0.46 s.  The search itself is 0.07 s.

## 2. Random 3-SAT over booleans

Steps of mitauto (median of 3):

| goal | itp_bool | mitauto read | bare VM | cast | Qed |
|------|---------:|---------:|--------:|-----:|----:|
| bsat8 | 2.16 | 2.51 | 0.37 | 0.43 | 1.14 |
| bsat16 | 10.07 | 8.28 | 1.41 | 1.36 | 2.87 |
| esat8 | 4.50 | 3.54 | 0.61 | 0.58 | 1.41 |
| dsat8 | 0.03 | 0.27 | 0.011 | 0.013 | 0.028 |
| dsat16 | 0.25 | 0.67 | 0.08 | 0.10 | 0.11 |
| psat16 | 0.24 | 0.65 | 0.08 | 0.08 | 0.13 |

Counters, clauses / units / decisions:
- bsat8 784 / 1041 / 12, dsat8 56 / 200 / 17;
- bsat16 1408 / 9074 / 176, esat16 1820 / 9403 / 176, dsat16 99 / 2094 / 173.

The cause is the boolean layer.  For each operator in the goal
(`||` twice per clause, `negb`, and `= true` in esat), `itp_bool` adds
its defining facts in both directions as one big Prop hypothesis
(BoolForm.v).  The reader then reads that hypothesis, and the solver gets
14x to 18x more clauses for the same search (the decisions are the same
as on dsat).

On bsat16, 18.3 s of 19.5 s are spent in Elpi (`itp_bool` 10.1 and
`mitauto read` 8.3); the search in the VM takes 1.4 s.

The feature not ported is itauto's boolean formulas: `BForm` with kind
`IsBool`, turned into the solver's connectives by `to_formula`
(Formula.v:10401, `||` is LOR, `negb` is NOT, `= true` is EQB).  With it,
`is_true (x || negb y || z)` is one clause on decidable atoms.

dsat is that formula written by hand: the same clauses with Prop
connectives on the atoms `is_true (b i)`.  It measures what porting the
feature would give.
- mitauto on dsat: 0.30 / 0.46 / 1.03 s, against 4.9 / 9.7 / 19.5 on bsat
  (16x to 21x faster) and 8.5 / 15.7 / 33.4 on esat.
- itauto on esat: 0.26 / 0.47 / 0.63.

So with the feature, mitauto would be at 1.2x / 1.0x / 1.6x of itauto here.
The remaining gap on the largest size is the Elpi reading:
`itp_bool` 0.25 s and `mitauto read` 0.67 s on dsat16, against a search of
0.08 s.

itauto fails on the `is_true (..)` form ("Leaf tactic cannot prove", on
2-variable goals too); it proves the `= true` form.  Not investigated.

## 3. Double-negation shift

`(a1 -> ~~ b1) /\ .. /\ (an -> ~~ bn) -> ~~ ((a1 -> b1) /\ .. /\ (an -> bn))`.

On dns4, `itp_bool` and `mitauto read` take 0.01 s each.  The bare VM run of
`solve` takes 3.41 s, the cast 3.69 s and Qed 3.39 s.

Counters for dns4 (decisions / arrow sub-searches / units):
22500 / 22335 / 73394.  For dns3: 1958 / 1482 / 5543.  For dns2:
138 / 106 / 430.  There are 9 kept implications on dns4.

Cause: the reading of the goal.  `intros` stops at the conclusion
`~ ~ X`, which is not unfolded.  The reader reads `~ A` as its own node
(`rf {{ ~ lp:A }}`), so the goal is the node `~ ~ X`, whose atoms are not
decidable.  `intro_lits` then keeps it as the goal and the search is
intuitionistic.  The implications cannot be made flat, are kept aside,
and the arrow rule opens 22335 sub-searches.

itauto does `intros; unfold not in *` before reading (theories/Itauto.v,
`gen_conflicts`).  Its reader then sees `H -> (X -> False) -> False`, and
`intro_impl` (Formula.v:2931) takes all the premises at once.  The goal
is False, so the search is classical (`is_classic`) and every
implication becomes a flat clause.

Prototype: `unfold not in *` before `mitauto` (mitautofix).
- dns4: 3.48 s to 0.026 s (tactic), 3.67 s to 0.005 s (Qed).
  itauto: 0.011 / 0.009.
- Counters with the prototype on dns2..4: decisions 2 / 6 / 14, arrow
  sub-searches 0, units 19 / 38 / 75.

The missing rule is in the reader: in `prems`, a premise list should go
on through `~ A` as `A -> False`, so that a conclusion `~ A` gives the
premise A and the conclusion False.  This is the flattening itauto gets
from `unfold not`.  With it, the goal False is classical.

Measured gain (prototype): 130x on dns4, and the gap grows with n.

## 4. Equivalences

All 6 goals fail with "mitauto: the theory proves no clause of the leaf"
(the message "No applicable tactic" was not reproduced here).

The missing rule: `rf` in src/Tactic.v has no case for `<->`, so
`A <-> B` is read as an atom.  On `(p <-> q) -> (q <-> p)` the leaf has
the hypothesis atom `p <-> q` and the goal atom `q <-> p`.  The search is
stuck, and `mitauto` (with the theory `fail`) stops.

itauto reads `IFF` as the conjunction of the two implications
(Formula.v:10416, `to_formula`, case IFF).

Prototype: `unfold iff in *` before `mitauto`.  The 6 goals are proved:
- trans3 0.020, trans6 0.028, idebruijn1 0.028, idebruijn2 0.038, iequiv2
  0.020 (itauto: 0.004 to 0.019);
- iequiv3: mitauto 0.065 s / Qed 0.045 s, itauto 13.6 s / 12.1 s.

Counters on iequiv3: 725 units, 168 arrow sub-searches, no decision.
The search was not compared with itauto's (its steps are not counted).

The fix is one reader clause: `A <-> B` read as `NAnd [NImp [A] B; NImp [B] A]`.
The meaning is convertible, because `iff` unfolds to the conjunction, so
no proof changes.  It was not written here: the prototype is the unfold.
On the small goals what is left (2x to 5x, 0.01 to 0.02 s) is the fixed
cost of the Elpi reading.

## What is not measured

- Step counters of itauto: they are not obtainable without patching its
  plugin.  The explanation of its better split order on col is a guess
  from its code.
- The whole tactic with the prototype split.  Only the bare VM run of
  the counting copy was timed, one run.
- A real reader for bool, `<->` and `~`: measured through hand-written
  formulas (dsat) and `unfold` (mitautofix), not through new Elpi code.
- The Elpi cost of `itp_bool` and `mitauto read` (0.2 to 0.7 s on goals of
  100 to 300 nodes, half the tactic time on colimp6 and psat16) was not
  split further.
- Why itauto fails on the `is_true` form.

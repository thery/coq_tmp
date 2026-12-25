# Fixes after the boot scan

The boot scan (branch meson-bootscan, `bench/boot/results.txt` there)
sorted the failures of meson on the mathcomp boot lemmas by cause. This
file gives, for the three causes treated, the lemmas solved again with
the scan's protocol: the scan's attempts (`meson`, `meson []`, `meson
[lemmas of the proof]`), 5 s timeout, rerun by `bench/boostfix/rerun.sh`.
The lists are `bench/boostfix/list-*.txt`. The table below sums up the
steps; only the results of the final state are kept, in
`bench/boostfix/results/repair-*.res` (one line per lemma: name, attempt
that succeeded or FAIL, time) and `.ax` (axioms of the proofs found).

All the proofs found use no axiom or `Classical_Prop.classic` only.

## Lemmas solved, per cause and per step

| step (commit) | hidden_forall (542) | view (239) | equation (211) | solved sample (164) |
|---|---|---|---|---|
| scan | 0 | 0 | 0 | 164 |
| 1. atoms unfolded to connectives (45be913) | 18 | 11 | | |
| 2. conclusions split, existential conclusions, boolean equations (6b288f6) | 27 | 30 | | |
| + views in the context, boolean goals, propositional lemmas dropped, no anomaly (84430b3) | 43 | 41 | 9 | 144 |
| + regressions of the sample repaired (0c8e8ab) | | | 9 | 163 |
| 3. Brand's method (44b69bd) | | | 30 | 161 |
| before the repair (57d84a4) | | 20 of 216 (one file killed) | | |
| repair (7850819) | 52 | 41 | 32 | 164 |
| cleaning (5bd73c9) | | | | 164 |

The solved sample is about one lemma in six of the 985 solved by the scan:
it measures regressions. Empty cells were not measured.

1. Fix 1 (`unfold-connective`, Meson.v): an atom whose head constant
   unfolds (δ, then βιζ without fixpoints) to a connective, or a
   β-redex, is read as the connective (`{on D, P}`, `relU`). Atoms headed
   by a constant shared by two statements are first kept folded
   (`shared-modes`): unfolding them lost pblock_inj and sub_pnat_coprime
   in BENCH2.
2. Fix 2 (MesonFO.v readings): conclusions `A /\ B` and `A <-> B` split;
   `exists x, P x` and `ex2` conclusions read as refutations; `ex2`
   premises opened; boolean equations `b1 = b2` read as `b1 <-> b2`
   (`meson_eqb`), in a second search only; a goal `b1 = b2` also tried as
   `b1 <-> b2` (`meson_eqb_goal`); hypotheses of the context not in Prop
   with a reading in Prop (`reflect`) used; given lemmas whose atoms all
   have a variable as head (contraNN, isT) dropped.
3. Fix 3: Brand's modification method (README, Equality), before the
   equality axioms, which stay as a last search.

## Anomalies

Rocq raised anomalies on some open atoms given to its unification (not
caught by `Fail`): "in retyping: Not a sort" (a λ-binder of unknown type;
the binder types are now declared to be types, `type-binders`) and
"conversion was given unreduced term (FLambda)" (an ill-typed atom built
by Elpi's unification; clause variables are now typed by Elpi constraints,
`typed`). The cause was in meson. Reproducers: `bench/Anomalies.v`.

## Costs at commit 57d84a4, before the repair below

- BENCH (level 1): all problems solved; total times up to 1.7 times those
  before (Pelletier 0.73 s to 1.22 s), on a loaded machine.
- BENCH2 (392, one run, after fix 3): 245 to 252 solved (the monoid file,
  killed once after 660 s, rerun alone), 8 gained, expn_sum lost (5 s
  timeout). The solved attempts take 114 s in all against 53 s before;
  28 are more than twice slower and above 0.3 s (fintype.cast_ord_comp
  0.96 s to 4.99 s): the failing searches added before the one that
  succeeds (Brand's method fails in about 2 s with the whole budget).
- The view class lost about half of its gains between 84430b3 and the
  current commit (41 to 20): the boolean readings and goals tried in turn,
  and Brand's method, push lemmas past the 5 s timeout (eqtype.val_eqE
  0.56 s to 3.5 s, fintype.image_f 1.85 s to 10 s).

## rw_meson

See the README (Usage). Measured on the scan's failures of the classes
equation and bool, with the attempts that cite lemmas only (`ONLY=' lemmas"'`,
`TAC=rw_meson` in rerun.sh), commit 57d84a4 (meson with Brand's method), one
run at a time, `ulimit -v 4000000`:

| class | lemmas | meson | rw_meson | gained | lost |
|---|---|---|---|---|---|
| equation | 304 | 45 | 91 | 51 | 5 |
| bool | 324 (290 for meson) | 52 | 107 (95 of the 290) | 46 | 3 |

The proofs of rw_meson use no axiom (134) or `classic` only (64).
Lists `list-rweq.txt`, `list-rwbool.txt`.

- Examples gained: binomial.bin_sub, finset.cards1, finset.setIDA,
  fintype.eq_card (`cardE`, `eq_enum`), path.sorted_filter_in
  (`filter_mask`, `sorted_mask_in`), div.leq_div2l, seq.eq_in_has.
- Lost (meson 0.2 s to 4.5 s, rw_meson over 5 s): bigop.big_mkcondr,
  big_nat, big_seq, fintype.enum_val_nth, leq_image_card, div.leq_divRL,
  ssrnat.leq_exp2r, leq_Sdouble. rw_meson calls meson on the rewritten
  goal first; when that fails it uses up the time before meson is tried
  on the original goal.
- For meson, two files of the bool class (34 lemmas) were killed by the
  wall-clock limit (430 s for 40 lemmas of 5 s): Rocq's `timeout 5` was
  lost (below).

## Rocq's timeout lost

The two killed files were reproduced: the attempt
`timeout 5 (meson [expn_gt0; is_true_true; lognE])` on
prime.pfactor_dvdnn, repeated 30 times in one file, stopped at 5 s 23
times and then ran on (over 300 s, killed). With gdb, a breakpoint on
Rocq's timeout handler (`Control.timeout_handler`, lib/control.ml) shows
where the alarm fell in that run: in `Evarconv.check_conv_record`, called
by `check_key` inside `get_cs` (pretyping/evarconv.ml, Rocq 9.1.1, lines
973-1005), whose `try ... with _ -> Inr false` catches every exception,
`Control.Timeout` included. Rocq's unification of canonical structures
(called by `coq.unify-eq` in meson's search) then just fails, the
exception is gone, and meson goes on with all its remaining searches.
The same `with _` is in Rocq 9.2.0 and in a master of October 2026; it
should be `with e when CErrors.noncritical e`. It is not in meson, nor in
Elpi or rocq-elpi (their handlers re-raise `Timeout`). The timing decides
whether the alarm falls there, hence the runs that could not be repeated.

In meson: the tag `time N` makes the searches fail after N seconds
(checked every 256 steps, [deadline], Meson.v); it is not lost. And the
searches whose budget is used up now stop at once (Repair, below), so
a lost timeout costs a few seconds, not minutes.

## Repair of the regressions (commit 7850819)

Profile: with the environment variable `MESON_PROFILE=1`, meson runs
every search of its list, each with the whole budget, and prints for
each one its name, success, counter steps and time (`TRY plain/m1/g1/r1
fail 9030 2088.9`: without equality, mode 1, goal 1, reading 1). From
the profiles of the 41 view lemmas, the 30 equation lemmas, the 164 of
the solved sample and the 254 solved problems of BENCH2, the time of
any order of the searches can be computed exactly (the sum of the
failures before the first success; profiles in `results/profile-*.txt`,
taken before causes 2 and 3 were repaired, two runs at a time). Three causes:

1. The order. With Brand's method before the equality axioms, every
   problem proved by the equality axioms (as before the boot scan) first
   paid a failing search with Brand's method, the slowest one (1.7 s on
   average against 1.4 s with the equality axioms and 0.7 s without
   equality). Computed: BENCH2 1.29 times the time before, 19 problems
   more than twice slower. The order is now: the goal and the statements
   as they are, without then with the equality axioms (the two searches
   of meson before the boot scan); then the other goals, readings and
   modes, without then with the equality axioms; then Brand's method.
   Computed: 0.80 times the time before, 3 problems more than twice
   slower, the 30 equation lemmas still under 5 s, 32 of the 34 view
   lemmas solved by the first-order search.
2. A duplicated mode. The mode keeping the shared heads folded
   (`shared-modes`) was added whenever two statements share an atom
   head, also when that head never unfolds: both modes were then the
   same search (fintype.image_f: two plain searches of 2.1 s, two Brand
   searches of 6.6 s). Only heads that unfold to a connective count now.
3. The deepening after the budget. A search whose budget is used up went
   on deepening to depth 100: at each level, the start clauses and the
   first extensions are still tried (Rocq's unification) and each fails
   at the first `step`. A failing search with Brand's method on
   div.edivnB took 13.5 s at budget 1000; it now stops at the first level
   after the budget (`deepen`), in 1.0 s. Nothing changes in what is
   found: past the budget, no search can succeed.

rw_meson now first tries meson on the goal as it is, so that it proves
all that meson proves; the time it then takes when meson fails is
smaller since the third cause is repaired.

Measured after the repair (one run at a time, started under a 1-minute
load of 10, `ulimit -v 4000000`; results `results/repair-*`):

- view: 41 of 239, as at 84430b3 (20 before the repair); lost
  finset.eq_setXn (its search with the boolean equations read as
  equivalences succeeds in 1.9 s, after 2.8 s of failures without and
  with the equality axioms: 5 s in all) and path.sorted_ltn_nth_in;
  gained fingraph.root_connect and fintype.subset_all.
- equation: 32 of 211; the 30 of Brand's method kept, fintype.enum_val_nth
  and nth_image gained.
- solved sample: 164 of 164 (161 before the repair).
- Axioms: none or `Classical_Prop.classic` only.
- BENCH2 (392 problems, one run): 257 solved, against 246 before the
  boot scan (7557c8e) and 252 before the repair; none lost; gained
  eqtype.contra_eqF, invariant_inj, val_eqE, finset.bigcup_disjoint,
  setXnS, fintype.disjoint0, subset_all, subset_trans, seq.allss,
  perm_refl, size_eq0. On the 246 problems solved by both, 61.5 s in all
  against 54.3 s before the boot scan (1.13 times; 2.17 times before the
  repair); two problems more than twice slower and above 0.3 s:
  finset.trivIsetS (0.41 s to 2.11 s: its first search itself, with the
  atoms unfolded to connectives of fix 1) and ssrnat.subnSK (0.21 s to
  0.46 s). Per-problem times: `results/base-bench2.txt`,
  `results/repair-bench2.txt`.
- BENCH (level 1, 82 problems, 3 runs): all solved; total of the
  attempts 3.78 s against 3.84 s before the boot scan (Pelletier 1.00 s
  against 0.73 s, mathcomp 0.50 against 0.32, Metis 1.37 against 1.51,
  bool 0.74 against 1.21).

## The runaway attempts of the steps run

The steps run (branch meson-steps, meson of 2bcd3f2) had 8 attempts under
`timeout 5` that ran on for 89 s to over 600 s (bigop.telescope_sumn_in,
fingraph.intro_adjunction, div.modnB, coprimeMr, coprimeP,
fintype.card_le1_eqP, seq.rotD, perm_allpairs_dep). Rerun alone in the
same context with the current meson (one job), all their attempts end
within 5 s, most by the budget in under 3 s: the searches now stop when
the budget is used up (repair above), where they went on through the
deeper levels, long enough for the alarm of `timeout` to be lost in
Rocq's unification.

## After the repair and the cleaning

Same protocol, one job, load below 10, `ulimit -v 4000000`; results
`results/repair-*` (commit 7850819) and `results/clean-solved-sample.res`
(commit 5bd73c9, the cleaning: no behaviour change).

| list | meson | rw_meson | lost by rw_meson |
|---|---|---|---|
| equation, lemmas of the proof (304) | 47 | 94 | 1 |
| bool, lemmas of the proof (324) | 114 | 141 | 1 |

rw_meson tries meson first, so it loses only lemmas that meson proves
close to the 5 s limit: bigop.big_mkcondr (meson 4.86 s) and
finset.proper0 (4.96 s). hidden_forall: 52 of 542 (43 before the repair).
The axioms of all the proofs found: `Classical_Prop.classic` or none.
After the cleaning, the solved sample is again 164 of 164 and BENCH
level 1 82 of 82 (3.48 s for the attempts, against 3.78 s at 7850819).

# Fixes after the boot scan

The boot scan (branch meson-bootscan, `bench/boot/results.txt` there)
sorted the failures of meson on the mathcomp boot lemmas by cause. This
file gives, for the three causes treated, the lemmas solved again with
the scan's protocol: the scan's attempts (`meson`, `meson []`, `meson
[lemmas of the proof]`), 5 s timeout, rerun by `bench/boostfix/rerun.sh`.
The lists are `bench/boostfix/list-*.txt`, the results
`bench/boostfix/results/*.res` (one line per lemma: name, attempt that
succeeded or FAIL, time) and `.ax` (axioms of the proofs found).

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
| current (57d84a4) | | 20 of 216 (one file killed) | | |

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

## Costs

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
  0.56 s to 3.5 s, fintype.image_f 1.85 s to 10 s). Not repaired yet.

## rw_meson

See the README (Usage). Measured on the scan's failures of the classes
equation and bool, with the attempts that cite lemmas only (`ONLY=' lemmas"'`,
`TAC=rw_meson` in rerun.sh): see below.

# How much of mathcomp boot does meson prove?

Measured on 2026-12-22 (branch meson-bootscan, meson of commit 7557c8e,
Rocq 9.1.1, rocq-elpi 3.4.0, mathcomp 2.5.0, native switch), laptop shared
with other jobs. Every lemma of the 20 modules of mathcomp boot and of
Corelib's `ssrbool` and `ssrfun` (which boot exports; both `ssrbool`s are
counted under `ssrbool`, both `ssrfun`s under `ssrfun`) whose statement is
a proposition: 4021 lemmas, the same set as `bench/BootScan.v`. The 230
views (statement ending with `reflect P b`, in `Set`) are not goals.

## Method

- `BootCov.v` (Elpi) lists the lemmas (`lemmas.txt`) and, for each, the
  lemmas and views its proof term cites directly (`coq.env.dependencies`;
  without the logic of `Corelib.Init` such as `eq_ind`, the tactic lemmas
  of `ssreflect`, the view-interpretation lemmas `introT`, `elimTF`, ...,
  and recursors). The proof uses induction when it cites the recursor of
  a recursive type.
- Three attempts per lemma (`C_<file>_<k>.v`, `timeout 5`, default tags,
  budget 5000): `meson` (propositional), `meson []` (first order, nothing
  given), `meson [c1; ..; cn]` with the cited lemmas (what HOL Light's
  MESON would be given). Solved lemmas are replayed with `Qed` and `Print
  Assumptions` (`P_<file>.v`); failures get a coarse reason from
  `bench/MesonWhy.v` (`W_<file>_<k>.v`).
- **In scope**: the proof uses no induction and cites at least one lemma
  (2962 lemmas). It is an over-approximation: 114 of them cite only
  trivial facts (`is_true_true`, `inPhantom`: proofs by computation),
  and 169 cite more than 8 lemmas.
- Scripts: `sh bench/boot/run.sh gen | run FILE | pass2 FILE | report`
  (header of `run.sh`); runs under `nice -n 19`, `ulimit -v 8000000`,
  `bench/limited.sh`. `results.txt`: one line per lemma.

## Results

"solved alone": by `meson` or `meson []`; "solved, lemmas given": by any
of the three attempts; time: median of the first successful attempt.

| file | lemmas | views | in scope | solved alone | solved, lemmas given | solved in scope | axioms none / classic | median time |
|---|---|---|---|---|---|---|---|---|
| ssrbool | 293 | 24 | 143 | 90 | 99 | 59 | 21 / 78 | 0.058 |
| ssrfun | 65 | 0 | 12 | 25 | 26 | 3 | 0 / 26 | 0.092 |
| eqtype | 100 | 16 | 88 | 9 | 47 | 40 | 1 / 46 | 0.073 |
| ssrnat | 460 | 20 | 330 | 37 | 135 | 99 | 8 / 127 | 0.1 |
| seq | 761 | 43 | 429 | 30 | 156 | 127 | 29 / 127 | 0.089 |
| choice | 31 | 0 | 15 | 1 | 6 | 5 | 0 / 6 | 0.048 |
| path | 204 | 7 | 162 | 3 | 30 | 29 | 0 / 30 | 0.169 |
| div | 203 | 6 | 189 | 3 | 42 | 39 | 0 / 42 | 0.264 |
| fintype | 274 | 41 | 253 | 6 | 73 | 68 | 6 / 67 | 0.117 |
| fingraph | 128 | 7 | 115 | 0 | 33 | 33 | 1 / 32 | 0.074 |
| tuple | 92 | 4 | 77 | 8 | 49 | 41 | 14 / 35 | 0.14 |
| finfun | 42 | 5 | 30 | 4 | 7 | 4 | 0 / 7 | 0.081 |
| bigop | 322 | 5 | 258 | 5 | 83 | 78 | 4 / 79 | 0.061 |
| monoid | 208 | 2 | 139 | 14 | 55 | 41 | 3 / 52 | 0.063 |
| nmodule | 161 | 0 | 123 | 6 | 35 | 29 | 1 / 34 | 0.053 |
| finset | 391 | 36 | 379 | 2 | 68 | 67 | 10 / 58 | 0.135 |
| prime | 176 | 9 | 162 | 2 | 20 | 18 | 5 / 15 | 0.055 |
| binomial | 57 | 0 | 28 | 5 | 9 | 4 | 0 / 9 | 0.052 |
| generic_quotient | 44 | 5 | 29 | 0 | 12 | 12 | 1 / 11 | 0.052 |
| ssrAC | 9 | 0 | 1 | 0 | 0 | 0 | 0 / 0 | - |
| total | 4021 | 230 | 2962 | 250 | 985 | 796 | 104 / 881 | 0.082 |

- 985 of 4021 lemmas (24 %) are proved: 30 by `meson`, 220 by `meson []`,
  735 only with the cited lemmas. In scope: 796 of 2962 (27 %).
- The success rate falls with the size of the proof: 756 of 2093 (36 %)
  when the proof cites 1 to 3 lemmas, 40 of 700 (6 %) for 4 to 8, 0 of
  169 above 8.
- By the conclusion of the statement (`Shape.v`), in scope: equation
  between booleans 129 of 515, other equation 235 of 1021, definition
  unfolding to an equation (`=1`, `cancel`, ...) 170 of 427, `<->` 1 of
  20, other propositions 261 of 979.
- Axioms: 881 proofs use `Classical_Prop.classic`, 104 none.
- Time of the solved attempts: median 0.08 s, 90 % under 0.45 s, max 3.9 s
  (`div.lcmnAC`). 11 failures reach the 5 s timeout; the others stop on
  the budget or the depth.

## Why meson fails (in scope: 2166 failures)

Out of scope: 490 proofs by induction (`ssrnat.addn0`), 380 that cite no
lemma (computation, case analysis: `ssrbool.prop_congr`). In scope, the
first matching cause (MesonWhy's classes are computed from the atoms of the
goal and of the cited lemmas):

| cause | failures | example |
|---|---|---|
| hidden forall: an atom is a definition whose body is a universal (`=1`, `{in ..}`, `cancel`) and the proof needs it inside another atom or with conversion | 759 | `eqtype.invariant_inj` from `inj_eq`: proved in 0.02 s once `invariant` is unfolded by hand; meson does not match `invariant f (h \o k) x` with `(?f ?x == ?f ?y) = ..` |
| view: a cited `reflect` is needed on an atom it does not match | 366 | `eqtype.eq_sym : (x == y) = (y == x)` from `eqP`: proved in 0.7 s after `apply/idP/idP` |
| bool: the proof rewrites with an equation between booleans | 324 | `div.coprime_dvdr` from `coprime_dvdl`, `coprime_sym`: needs budget 50000 (4.2 s); 0.1 s when `coprime_sym` is also given as `coprime m n <-> coprime n m` |
| equation: the proof rewrites with another equation | 304 | `ssrbool.canLR_in` |
| more than 8 cited lemmas | 141 | `binomial.Wilson` (93) |
| existential under a universal in a premise or cited lemma (meson refuses) | 84 | `seq.zip_uniql` (cites `uniqPn`) |
| connected: all atoms match, the search fails | 65 | `eqtype.contra_neqN`: `meson [eq_refl]` proves it in 0.2 s, but with `contraNN` (cited) the budget is exhausted: its atoms are variables and match everything |
| other (an atom with no partner: a fact is missing) | 63 | `ssrbool.negbFE` |
| conversion (all atoms match up to conversion) | 25 | `ssrnat.leq0n` (computation) |
| meson_why itself stopped (anomaly, 16) or timed out | 22 | `seq.eq_allpairs` |
| timeout (5 s) | 11 | `div.lcmnA` |
| anomaly in meson (below) | 2 | `finset.subset_le_big_cond` |

## Second pass: what four changes would gain

`Pass2.v` retries the failures without induction with what meson would do
after a change, emulated from outside (meson's code is unchanged):

| change | emulated by | lemmas gained |
|---|---|---|
| read an equation between booleans as an equivalence: given lemmas `.. -> b1 = b2` get the reading `b1 <-> b2` (as views do), a goal `b1 = b2` is split | the iff version `fun x.. => meson_beq_iff (L x..)` given too; `apply/idP/idP` | 164 (beqiff 131, idP 39) |
| read the views of the hypotheses (`reflect P b` hypotheses are in `Set`, meson keeps only those in `Prop`) | `move/meson_view` on them first | 9 (all in ssrbool) |
| leave out given lemmas that are propositional schemas (all atoms are variables: `contraNN`, `isT`) | drop them | 3 |

Total gained: 176 (151 in scope), median 0.12 s, max 2.7 s: with them
meson would prove 1161 lemmas (29 %), 947 of 2962 in scope (32 %).

## Suggested improvements (by measured gain)

1. Boolean equations as equivalences (lemmas and goal): +164.
2. Views of hypotheses (`reflect` in the context, like the lemmas given):
   +9 here, more where hypotheses are views. Minimal example:
   `Goal forall (T : eqType) (x y : T), reflect (x = y) (x == y) -> (x = y
   <-> x == y).` fails with `meson []` (budget), while `intros T x y H;
   meson [H]` proves it. The README says hypotheses are read as views.
3. Fix the anomaly `in retyping: Not a sort.`, which `Fail` does not catch
   (it stopped two test files): `Goal ltac:(let t := type of
   @finset.subset_le_big_cond in exact t). Proof. Fail meson [@in_set;
   @sub_le_big].` (same with `bigop.sub_le_big_seq` and its 11 cited
   lemmas; `bench/MesonWhy.v` hits the same anomaly on 16 lemmas).
4. Not measured, but the largest classes: rewriting with equations
   under definitions (hidden forall 759, equation 304, view 366). They
   need an equational strategy (rewriting, as `metis` or demodulation)
   more than first-order search: one meson call rarely replaces a proof
   of 4 or more steps (6 %).
5. Drop propositional schemas from the lemmas given: +3.

Notes: the main runs of several files overlapped with early second-pass
runs (one other job at a time); results depend on the budget, not on the
speed, except for the 11 timeouts. The final second pass ran alone.

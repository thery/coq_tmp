# meson level 2 benchmark

Measured on 2026-12-14 with `sh bench/run2.sh` (from `meson/`), Rocq 9.1.1,
rocq-elpi 3.4.0, mathcomp 2.5.0, on an Intel Core Ultra 7 165U laptop that
was running other jobs (load average 11 to 18). Times are in seconds,
medians of 3 runs, timeout 5 s per attempt; they are noisy.

Since 2026-12-22 the global options `Meson Unfold`, `Meson Views`, `Meson
Conversion`, `Meson Budget`, `Meson Term Size` and `Meson Equality` are
replaced by tags of each call (`nounfold`, `unfold c1 .. cn`, `noviews`,
`noconv`, `budget N`, `size N`, `noeq`; README, Tags). Every run with
and without a mechanism in this file was made with the old options (`Set
Meson ...`); `bench/configs2.txt` now writes the same configurations
with tags (section Tags, at the end).

## Problems

The 417 lemmas of mathcomp boot listed in `bench/LEVEL2.md` (proof made
only of cited lemmas, found by `bench/level2.ml`). The generator
`bench/level2bench.ml` (OCaml) resolves the names in Rocq (an Elpi query
per name) and writes, for each lemma, the goal = its statement
(`Goal ltac:(let t := type of @lemma in exact t)`) and the lemmas given =
the cited names that are constants. 24 lemmas are not found (they are in
inner modules: `bigop.SemiGroup.Theory.mulmA`, `nmodule.Algebra...`, the
generator only looks at `file.name` and `name`): 392 problems. Cited
names that are not constants (section variables such as `HP`,
notations such as `'forall_idP`) are dropped.

Tactics: `meson [l1; ..; ln]`; `firstorder using l1, .., ln` with
`Set Firstorder Solver auto with nocore` (no hint databases: same
information as meson); `firstorder+core`, the default solver `auto`,
with the hints of `core`, where mathcomp puts some lemmas (for example
`eq_sym`: `firstorder` then proves `eqtype.eq_sym` with `eq_sym` itself).
CoqHammer (`sauto`) is not installed in the native switch, so it is not
compared.

## Summary

Solved per file, median time of the solved attempts, median number of
instances added by the first-order search and of nodes of the
propositional certificate (`bench/MesonFOInfo.v`):

| file | problems | meson | firstorder | firstorder+core | both | meson only | firstorder only | meson time | firstorder time | meson instances | meson cert size |
|---|---|---|---|---|---|---|---|---|---|---|---|
| bigop | 37 | 2 | 7 | 8 | 1 | 1 | 6 | 0.03 | 0.005 | 1 | 3 |
| binomial | 1 | 0 | 1 | 1 | 0 | 0 | 1 | - | 0.002 | - | - |
| div | 1 | 0 | 1 | 1 | 0 | 0 | 1 | - | 0.006 | - | - |
| eqtype | 35 | 8 | 6 | 9 | 3 | 5 | 3 | 0.028 | 0.003 | 2 | 3 |
| finfun | 5 | 1 | 1 | 1 | 0 | 1 | 1 | 0.033 | 0.002 | 2 | 2 |
| fingraph | 37 | 4 | 0 | 0 | 0 | 4 | 0 | 0.027 | - | 2 | 3 |
| finset | 20 | 7 | 2 | 2 | 2 | 5 | 0 | 0.041 | 0.002 | 2 | 4 |
| fintype | 69 | 10 | 2 | 6 | 0 | 10 | 2 | 0.03 | 0.005 | 2 | 2 |
| generic_quotient | 1 | 0 | 1 | 1 | 0 | 0 | 1 | - | 0.003 | - | - |
| monoid | 20 | 0 | 2 | 2 | 0 | 0 | 2 | - | 0.005 | - | - |
| path | 31 | 6 | 0 | 0 | 0 | 6 | 0 | 0.031 | - | 2 | 4 |
| prime | 12 | 4 | 3 | 5 | 2 | 2 | 1 | 0.024 | 0.081 | 2 | 2 |
| seq | 69 | 14 | 4 | 6 | 0 | 14 | 4 | 0.026 | 0.001 | 2 | 3 |
| ssrnat | 46 | 4 | 4 | 5 | 1 | 3 | 3 | 0.018 | 0.002 | 1 | 2 |
| tuple | 8 | 2 | 0 | 2 | 0 | 2 | 0 | 0.03 | - | 3 | 3 |
| total | 392 | 62 | 34 | 49 | 9 | 53 | 25 | | | | |

- meson solves 62 problems, firstorder 34 (49 with the core hints);
  53 are solved by meson only, 25 by firstorder only, 9 by both.
- Every meson proof has `Classical_Prop.classic` as only axiom; the
  firstorder proofs have none.
- meson, solved problems: attempt 0.029 s (max 0.13 s), Qed 0.001 s (max
  0.004 s), proof term 435 nodes (max 1407), 2 instances (max 3),
  certificate 3 nodes (max 8), 4 clauses (max 6). firstorder: attempt
  0.005 s (max 0.61 s), proof term 226 nodes (max 2037).
- 17 of the 330 failures of meson are timeouts (5 s); 90 % of the others
  stop within 0.04 s (max 3 s): the search runs out of connections.

## Why meson fails

A coarse reason for each failure, computed from the atoms only by
`bench/MesonWhy.v` (criteria in its header): the atoms of the conclusion
and of the cited lemmas should each unify with another atom.

| file | connected | conversion | view | hidden_forall | bool | equation | other | not_Prop | unclassified | of which timeouts |
|---|---|---|---|---|---|---|---|---|---|---|
| bigop | 0 | 13 | 0 | 5 | 0 | 14 | 0 | 3 | 0 | 0 |
| binomial | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| div | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| eqtype | 2 | 2 | 16 | 4 | 0 | 0 | 0 | 3 | 0 | 11 |
| finfun | 0 | 1 | 0 | 1 | 0 | 0 | 0 | 2 | 0 | 0 |
| fingraph | 1 | 10 | 6 | 10 | 1 | 1 | 1 | 0 | 3 | 0 |
| finset | 0 | 7 | 4 | 1 | 0 | 0 | 0 | 1 | 0 | 0 |
| fintype | 2 | 20 | 5 | 15 | 0 | 2 | 7 | 8 | 0 | 3 |
| generic_quotient | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| monoid | 1 | 5 | 5 | 8 | 0 | 1 | 0 | 0 | 0 | 0 |
| path | 0 | 5 | 6 | 11 | 0 | 2 | 1 | 0 | 0 | 0 |
| prime | 0 | 1 | 1 | 6 | 0 | 0 | 0 | 0 | 0 | 0 |
| seq | 3 | 18 | 9 | 18 | 0 | 2 | 3 | 2 | 0 | 1 |
| ssrnat | 3 | 12 | 6 | 15 | 2 | 1 | 1 | 2 | 0 | 2 |
| tuple | 0 | 0 | 1 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| total | 12 | 95 | 59 | 101 | 3 | 23 | 13 | 21 | 3 | 17 |

- **hidden forall** (101): an atom is a definition whose body is a
  `forall` (`cancel f g`, `injective f`, `{in A, ...}`,
  `Equality.axiom`, `involutive`, `{homo ..}`, ...): meson sees an atom,
  the proof needs its instances.
- **conversion** (95): all atoms have partners, but some only modulo
  conversion: unfolding of definitions (`m < n` is `m.+1 <= n`,
  `involutive f` is `cancel f f`), canonical structures
  (`Equality.sort nat_eqType` against `nat`), computation (`0 * n`).
  Example: `bool_irrelevance` from `eq_irrelevance` needs `T := bool_eqType`.
- **view** (59): a cited lemma is a `reflect` (`eqP`, `andP`, `subsetP`)
  used as a view; `reflect P b` is an atom for meson.
- **equation** (23), **bool** (3): the proof rewrites with an equation,
  or reasons on boolean connectives (`~~`, `&&`, `b = false`): no
  equality reasoning, no boolean reflection in v1.
- **connected** (12): all atoms match syntactically; the failure comes
  from the search (timeouts) or from the logic needed (several are
  `contra*` lemmas where the view `eqP` is needed for another atom).
- **not Prop** (21): the statement is not a proposition (`K : .. -> Type`
  in `big_ind3`, `{x | ..}`, ...).
- **other** (13), **unclassified** (3, MesonWhy stops on a
  higher-order unification problem).

Of the 25 problems solved by firstorder only, 10 are hidden forall, 6
conversion, 4 connected, 3 not Prop, 2 equation: firstorder's `auto`
applies lemmas modulo conversion and unfolds the goal.

## Options: unfolding, conversion, views (2026-12-15)

Measured on 2026-12-15 with `sh bench/run2.sh`, same problems, same
timeout (5 s), 3 runs, on the same laptop (load average 3 to 7). A problem
counts as solved when meson succeeds in the 3 runs. Each configuration is
set by `MESON_OPTS` (Rocq commands put at the top of every bench file);
`sh bench/compare2.sh OLD NEW` lists the problems gained and lost. The
firstorder columns do not depend on the options (34 and 49 in every run).

"base" is every mechanism off (`Set Meson Unfold "none". Unset Meson
Views.`, conversion syntactic): it solves the same 62 problems as on
2026-12-14. It includes the first-order unification of curried
applications (`?f x` against `rot n x`), which is needed by the unfolding
(the unfolded `injective f` has `f x1`) and changes nothing on its own.

| configuration | solved | gained | lost | mean time of solved attempts | timeouts among failures |
|---|---|---|---|---|---|
| base | 62 | - | - | 0.058 s | 19 |
| Unfold "all" (views off, syntactic) | 75 | 13 | 0 | 0.059 s | 31 |
| Views on (unfold none, syntactic) | 76 | 14 | 0 | 0.056 s | 22 |
| Conversion "unification" (unfold none, views off) | 129 | 67 | 0 | 0.061 s | 19 |

After step 4 (budget, term size; reruns with commit 0eb2f93, 3 runs each):

| configuration | solved | gained | lost | mean time of solved attempts | timeouts | longest attempt | files killed |
|---|---|---|---|---|---|---|---|
| base | 62 | - | - | 0.068 s | 0 | 1.5 s | 0 |
| Unfold "all" | 75 | 13 | 0 | 0.070 s | 0 | 1.9 s | 0 |
| Views on | 76 | 14 | 0 | 0.063 s | 0 | 2.0 s | 0 |
| Conversion "unification" | 129 | 67 | 0 | 0.074 s | 0 | 2.6 s | 0 |
| all defaults | 191 | 129 | 0 | 0.098 s | 0 | 3.9 s | 0 |

With all defaults: firstorder 34, firstorder+core 49; solved by both
meson and firstorder+core 28, by meson only 163, by firstorder only 6.
The failures by MesonWhy's class: hidden_forall 68, view 36, conversion
32, equation 23, not_Prop 21, other 13, connected 6, bool 2.

### Step 1: `Meson Unfold "all"`

Gained (13): eqtype.eq_axiomK, fingraph.same_connect1,
fingraph.same_connect1r, finset.pblock_inj, monoid.divIg, monoid.mulgI,
seq.catl_infix, seq.cons_subseq, seq.infix_catl, seq.perm_all,
seq.perm_has, seq.prefix_infix_trans, seq.suffix_infix_trans. Lost: none.
The hidden-forall failures go from 101 to 91 (MesonWhy's class, computed
from the atoms before unfolding). Example of a remaining one, looked at by
hand: `can_inj`-like goals where the unfolded `cancel f g` (`g (f x) = x`)
must be used to rewrite: equality reasoning. More
failures end in the timeout (31 instead of 19): the readings add clauses,
and a variable-headed literal such as `?f ?x1 = ?f ?x2` connects with
every equation.

### Step 2: `Meson Views` on

Gained (14): eqtype.insubN, fingraph.root_root, fingraph.subset_closure,
finset.trivIsetS, path.mem_sort, path.sort_uniq, seq.filter_id,
seq.mem_allpairs_catr, seq.mem_allpairs_consr, seq.mem_allpairs_rconsr,
ssrnat.maxKn, ssrnat.maxnK, ssrnat.minKn, ssrnat.minnK. Lost: none. The
view failures go from 59 to 45 (MesonWhy's class). Example of a remaining
one, looked at by hand: `eq_refl` (`x == x` from `eqP`) needs `x = x`,
that is equality reasoning.

### Step 3: `Meson Conversion "unification"`

Gained (67): bigop.bigA_distr_big, bigop.big_allpairs,
bigop.big_allpairs_idem, bigop.big_ltn, bigop.big_map_id, bigop.big_nseq,
bigop.pair_bigA_idem, bigop.pair_big_idem, bigop.reindex_inj, bigop.sumnE,
eqtype.bool_irrelevance, eqtype.inv_eq, eqtype.SubK, finfun.eq_ffun,
fingraph.fconnect_finv, fingraph.same_connect, fingraph.same_connect_r,
fingraph.size_orbit, finset.can2_imset_pre, finset.in_setC,
finset.in_setD, finset.in_setI, finset.in_setU, fintype.bumpS,
fintype.canF_eq, fintype.card_codom, fintype.card_image, fintype.card_sig,
fintype.disjoint_cons, fintype.enum0, fintype.enumT, fintype.neq_lift,
fintype.nth_codom, fintype.ord_inj, fintype.size_codom,
generic_quotient.repr_ofK, monoid.commuteX2, monoid.eqg_invLR,
monoid.gmulf_prod, monoid.valM, path.next_rotr, path.order_path_min,
path.prev_rotr, path.subseq_path, path.subseq_sorted,
prime.sub_pnat_coprime, seq.allpairs1l, seq.allpairs1r, seq.allpairs_f,
seq.allrel_catl, seq.allrel_consr, seq.allrel_mapl, seq.allrel_revl,
seq.eqseq_rot, seq.map_inj_uniq, seq.mem_pmap_sub, seq.perm_rotr,
seq.shape_rev, seq.size_take_min, seq.sub_pairwise, seq.suffix0s,
seq.suffix_refl, ssrnat.iter_succn_0, ssrnat.leqW, ssrnat.ltn_pfact,
ssrnat.mul1n, ssrnat.nat_irrelevance. Lost: none. The conversion
failures go from 95 to 33. 15 problems are now solved by firstorder only
(25 before).

Rocq's unification is only called when one of the two atoms is ground. A
first version called it on any two atoms: a single run, stopped in the
middle of fintype, had 135 problems solved (3 losses, in fingraph), but on `fintype.lshift_subproof`
(`i < m + n` from `leq_trans`, `valP`, `leq_addr`) the unification of
`\val ?e16 <= m + n` with `\val ?e12 <= \val ?e16` ran for more than 20
minutes, and the `timeout 5` of the bench did not stop it (killed by
hand). With the restriction, every attempt stops within the timeout.

### Step 4: `Meson Budget` and `Meson Term Size`

Rocq's `timeout` could not stop some searches (the interrupt can be lost
in Rocq's unification, see README): `monoid.commgg` looped for more than
10 min with all options on. Every search now has a budget of inference
steps (`Meson Budget`, default 5000: attempts to close a literal and calls
to Rocq's unification), atoms grown past `Meson Term Size` nodes (default
2000) are not used, and a failed Rocq unification is remembered for the
rest of the search. The bench also kills a file after 10 s per goal
(`bench/limited.sh`) and lists the killed files. Results in the second
table above: same problems solved, no loss, no attempt reaches the 5 s
timeout (19 to 31 before), no file killed, longest attempt 3.9 s.

A first version of the failure cache recorded a problem as failed when
the search backtracked after a successful unification: the conversion
configuration fell to 106. Fixed in 0eb2f93; the table is with the fix.

## Held-out test (2026-12-15)

The options above were designed while looking at the 392 problems. To
check that they are not tuned to them, the same measures are made on
problems not seen before, chosen as follows before any run.

- Code frozen at commit 0eb2f93 (Meson*.v, options and defaults): no
  change during the test.
- Problems: the candidates of `bench/level2.ml` (same selection rule) in
  the mathcomp files that are not in the bench: the 8 files of fingroup
  (fingroup, perm, morphism, automorphism, action, quotient, gproduct,
  presentation) and algebra/ssralg.v, algebra/poly.v, from the sources of
  rocq-mathcomp-algebra 2.5.0. That gives 469 candidates (fingroup 81,
  perm 5, morphism 38, automorphism 8, action 27, quotient 47, gproduct
  31, presentation 0, ssralg 133, poly 99), listed in
  `bench/LEVEL2H.md` (`ocaml bench/level2.ml DIR fingroup.v perm.v
  morphism.v automorphism.v action.v quotient.v gproduct.v presentation.v
  ssralg.v poly.v`, DIR holding copies of these files, title line edited).
- Same generator (`bench/level2bench.ml`), same lemmas given (the names
  cited by the proof), same limits (5 s per attempt, file killed after
  10 s per goal), same configurations as above, and firstorder and
  firstorder+core as before. The only change is the library loaded
  (`all_boot all_fingroup all_algebra` instead of `all_boot`): `MD=bench/LEVEL2H.md
  MC_REQUIRE="all_boot all_fingroup all_algebra" sh bench/run2.sh`.

### Held-out results

Of the 469 candidates, 333 are found by the generator (136 not found: the
133 of ssralg.v are in module `GRing`, which `all_algebra` does not
import, and most of them are copies of boot lemmas of `nmodule.v`; 3
others). The 333 problems: fingroup 81, perm 5, morphism 38,
automorphism 8, action 27, quotient 47, gproduct 29, poly 98.

Changes of the bench needed on the way (code of meson unchanged, frozen
at 0eb2f93):

- the generator and `run2.sh` take the library (`MC_REQUIRE`) and the
  table (`MD`); the files of the 392-problem bench are the same as before;
- a first run with all defaults took 60 min (3 runs, replay of the
  proofs, MesonWhy: each file loads all of algebra) and showed a bug of
  meson: on `morphism.mem_morphpre` and `perm.cast_perm_sym` meson stops
  with the Elpi error "Unification problem outside the pattern fragment",
  which `try` does not catch, so the rest of the file was lost (37 of 38
  morphism problems). Each attempt is now `Fail (match goal with |- ?G =>
  assert G by (time ..) end; fail)` (later replaced, see the correction
  below), and an attempt with no result counts
  as a failure. Rerun of the 392-problem bench with all defaults and this
  form: the same 191 problems, firstorder 34 and 49, no file killed.
  The bug is not fixed (code frozen);
- to stay within the time asked, the held-out runs are a single run
  (the bench: 3 runs), without the replay of the proofs and MesonWhy, and
  firstorder runs only with the defaults (it does not depend on the
  options).

| configuration | bench: solved (of 392) | held-out: solved (of 333) | held-out: gained over base | held-out: timeouts (5 s) | held-out: no result (Elpi error) |
|---|---|---|---|---|---|
| base | 62 (16 %) | 36 (11 %) | - | 0 | 0 |
| Unfold "all" | 75 (19 %) | 36 (11 %) | 0 | 0 | 0 |
| Views on | 76 (19 %) | 37 (11 %) | 1 | 0 | 0 |
| Conversion "unification" | 129 (33 %) | 157 (47 %) | 121 | 1 | 1 |
| Conversion + Unfold (views off) | - | 172 (52 %) | 136 | 0 | 1 |
| Conversion + Views (unfold none) | - | 171 (51 %) | 135 | 0 | 2 |
| all defaults | 191 (49 %) | 196 (59 %) | 160 | 6 | 2 |
| firstorder | 34 (9 %) | 4 (1 %) | | | |
| firstorder+core | 49 (13 %) | 8 (2 %) | | | |

No file was killed, no problem lost by an option, longest attempt 5 s
(the timeout, `gproduct.sdprodmE` with conversion). Mean time of the
solved attempts with all defaults: 0.088 s (bench 0.098 s).

Conclusion. The gain carries over: with all defaults meson solves 59 %
of the held-out problems against 11 % with every option off (bench: 49 %
against 16 %), and firstorder does much worse on these files than on the
bench (2 % with hints). Conversion carries over and more (+121 here, +67
on the bench): group and polynomial statements are full of notations and
coercions. Unfolding and views do not help alone on the held-out set (0
and +1, against +13 and +14 on the bench), but they do on top of
conversion (+15 and +14 over conversion alone, +39 together): their
problems here also need conversion. The bench numbers of the two combined
lines were not measured.

### Fix of the Elpi errors (after the held-out test)

The held-out run showed meson and bench/MesonWhy.v stopping with Elpi
errors instead of succeeding or failing. Cause and fix are in README.md
(option `Meson Conversion`) and in the commit message: Rocq's unification
can give back an unknown applied to a term (`?e@{x := u}`), which Elpi's
unification does not handle (it stops with an error, it does not fail).
meson now keeps a match by Rocq's unification only when it leaves both
atoms ground; MesonWhy computes the atoms of a statement under its
variables and puts the unification variables in at the end.

**The held-out set is no longer strictly held out**: its failures were
used to find and debug this bug (morphism.mem_morphpre,
perm.cast_perm_sym, poly.coef_map and the 9 goals with no MesonWhy line).
The numbers below compare the code before and after the fix on both sets,
one run each (`RUNS=1 sh bench/run2multi.sh`, outputs
bench/_out2m_ho, _out2m_ho2 for the held-out set and bench/_out2m_b,
_out2m_b2 for the 392 problems; the "before" of the 392 problems was run
at commit cef86d8 just before the change). "No result" is an attempt that
printed nothing (Elpi error caught by `Fail`), "timeouts" the attempts
stopped by `timeout 5`.

| configuration | 392: solved before → after | 392: gained / lost | held-out: solved before → after | held-out: gained / lost | held-out: no result before → after | held-out: timeouts before → after |
|---|---|---|---|---|---|---|
| base | 60 → 60 | 0 / 0 | 36 → 36 | 0 / 0 | 0 → 0 | 0 → 0 |
| unfold | 73 → 73 | 0 / 0 | 36 → 36 | 0 / 0 | 0 → 0 | 0 → 0 |
| views | 74 → 74 | 0 / 0 | 37 → 37 | 0 / 0 | 0 → 0 | 0 → 0 |
| conv | 128 → 128 | 0 / 0 | 157 → 157 | 0 / 0 | 1 → 0 | 2 → 0 |
| all | 191 → 191 | 0 / 0 | 196 → 197 | +1 (morphism.mem_morphpre) / 0 | 2 → 0 | 5 → 0 |

The 392 problems had no error and no timeout before and after. On the
held-out set the timeouts were 5 problems of gproduct (sdprodmE,
sdprodmEr, cprodmE(l/r), dprodmE): they now fail in 1 to 2 s, the matches
that left unknowns being dropped. Mean time of the solved attempts, all
defaults: 0.080 → 0.087 s (held-out), 0.095 → 0.101 s (392); with conv:
0.080 → 0.085 s and 0.077 → 0.086 s (one run each, at different times:
not measured precisely enough to call it a slowdown or noise).

Correction (2026-12-15): the 392-problem numbers of these runs are 1 or 2
below the 3-run table above (60 for base, 128 for conv) because of the
form of the attempts, not of meson: `assert G` rebuilds the goal, and Rocq
drops a cast from the statement of `eqtype.val_inj` (and
`finset.le_fix_order`), which syntactic matching then misses. Each attempt
is now `Fail (cut True; [intros _; once (time ..) | ]; fail)`: the goal is
kept as it is (`once`: one result line per attempt, no backtracking into
meson). Rerun at d0e9c09 with this form (bench/_out2m_b3, one run): 62, 75,
76, 129, 191, the same problems as the 3-run table, none gained or lost.
The before/after comparison above is not affected (same form on both
sides).

Grouped MesonWhy run on the held-out set (the W2 files of
bench/_out2/ho_why_grouped rerun in bench/_out2/ho_why_grouped2): 333 WHY
lines of 333 (before: 324, 9 goals printed nothing); the 324 lines of
before are unchanged, the 9 new ones are view (injm_autm, injm_conj,
injm_sgval), conversion (memJ_class_support), equation (coef_map,
lead_coef_map_eq, map_Poly, map_poly_comp) and bool (size_map_poly_id0).

## Diagnosis of the hidden-forall failures (2026-12-16)

The 68 problems that meson fails with all defaults (bench/_out2m_b3/all,
commit 4a4d51a) and that MesonWhy classes as hidden forall. Each one was
rerun alone, with the error message (`Fail meson [..]` in `rocq repl`, files
made from the bench files), under three settings: the defaults,
`Set Meson Unfold "none"` and `Set Meson Budget 50000` (10 times the
default). Then the statements of the goal and of the cited lemmas were read
by hand, with the mathcomp proof, and some cases were replayed by hand.

Search. None is a timeout. With the defaults, 41 stop with "no
first-order proof found up to depth 100" (the clauses seen by the search
have no refutation) and 27 with "search budget exhausted"; with 10 times
the budget, none is solved, and 60 stop with "no proof up to depth 100"
(8 still exhaust the budget, the search space being larger). So the search
does not blow up on these problems: what the search sees is not enough.

Why. The class of MesonWhy is computed on the atoms only: a goal is
"hidden forall" as soon as one unmatched atom unfolds to a product, even if
another reason makes it fail. By hand:

| reason | count | examples |
|---|---|---|
| a universal in a premise of a cited lemma (negative position), hidden (`{in P & &, transitive leT}`, `A =i B`, `{morph ..}`) or explicit (`forall i, P i -> 0 < F i`): not unfolded by the policy (only conclusions and the goal are), and a universal there needs Skolemization | 23 | path.path_filter from path_filter_in (premise `{in ?P & &, transitive ?leT}`, proved from the hypothesis `transitive leT`) and all_predT; finset.cardsE from eq_card (premise `A =i B`) and in_set |
| equality reasoning: rewriting, or reflexivity of `=` modulo computation | 19 | fintype.cast_ord_id from val_inj (`val (cast_ord eq_n i) = val i` holds by computation); eqtype.invariant_inj (rewrite with inj_eq under `invariant`) |
| missing facts: the mathcomp proof uses section `Let`s or hint lemmas that `exact:`/`done` find (leqnn, anti_leq, ltn_neqAle, ...), not cited | 22 | ssrnat.incn_inj from mono_inj (premises `reflexive leq`, `antisymmetric leq`); fingraph.f_finv_cycle from f_finv_in (the section's `Let f_inj`, `Let homo_f`) |
| other: atom true by computation (`x \in T` for a finType), order of Rocq's unification, higher-order unification | 4 | fintype.enum_rankK from enum_rankK_in (premise `x \in T`); ssrnat.subSnn from addnK (`?x + n - n = ?x` against `n.+1 - n = 1`: Rocq unifies the left side first and fails, `?x := 1` from the right side would work); monoid.divg_eq from can2_eq, divgK, mulgK (`?f ?x` against `x / z`: the curried first-order unification takes `?f := mulg x`) |

Lists:

- premise universal (23): bigop.big_andbC, bigop.exchange_big_dep,
  bigop.prodn_gt0, finset.cardsE, fintype.eq_existsb_in,
  fintype.seq_sub_axiom (also needs `b1 = b2` from `b1` and `b2`: bool),
  path.path_filter, path.path_mask, path.path_pairwise,
  path.path_sortedE, path.sorted_filter, path.sorted_leq_nth,
  path.sorted_ltn_nth, path.sorted_mask, path.sorted_pairwise,
  prime.eq_partn, prime.eq_pnat, prime.primes_uniq, seq.eq_allrel,
  seq.eq_pairwise, seq.mem_allpairs, seq.perm_allpairs, ssrnat.leq_pfact;
- equality (19): bigop.eq_big_nat, bigop.expn_sum, eqtype.invariant_inj,
  fingraph.eq_froot, fingraph.eq_froots, fintype.cast_ord_comp,
  fintype.cast_ord_id, fintype.cast_ordK, fintype.cast_ordKV,
  fintype.nth_ord_enum, path.merge_map, path.sort_map, seq.rcons_injl,
  seq.rcons_injr (injectivity of pairs), tuple.bseq_tagged_tupleK,
  tuple.widen_bseq_id, tuple.widen_bseq_in_bseq, tuple.widen_bseqK,
  tuple.widen_bseq_trans;
- missing facts (22): 8 fingraph problems (cycle_orbit_cycle,
  f_finv_cycle, finv_f_cycle, finv_inj_cycle, fpath_f_finv_cycle,
  fpath_finv_cycle, fpath_finv_f_cycle, iter_finv_cycle), the 12 ssrnat
  problems decn_inj, decn_inj_in, incn_inj, incn_inj_in, leq_mono,
  leq_mono_in, leq_nmono, leq_nmono_in, leqW_mono, leqW_mono_in,
  leqW_nmono, leqW_nmono_in, prime.part_gt0, fintype.fintype0 (also
  computation and equation); most
  of their missing facts are premises like `reflexive leq`, so they would
  also need the Skolemization of the first class;
- other (4): fintype.enum_rankK, fintype.nth_enum_rank, ssrnat.subSnn,
  monoid.divg_eq.

So the unfolding policy (premises not unfolded) is the cause for the first
class only: a universal in a premise, hidden or not, is an atom for the
search. Example replayed by hand (path_filter): a case split on the premise
`{in predT & &, transitive leT}` (`classic`), and in the branch where it
fails three uses of `not_all_ex_not`, give two goals that `meson
[@path_filter_in; @all_predT]` proves.

## Universals in premises: before / after (2026-12-16)

Change (MesonFO.v only; the checker MesonCore.v and `meson_sound` are not
changed, no new option). Rule, as in the README ("Universals in
premises"): a premise A of a lemma or hypothesis that is a universal, or
an atom that unfolds to one, gets the definition `forall ps, B -> A`
(B: A unfolded), proved by `fun ps h => h`; only these definitions are
Skolemized (universals in negative position of B become Skolem terms
`sk ps`; Harrison, Handbook of Practical Logic and Automated Reasoning,
section 3.6; HOL Light's MESON Skolemizes every statement, and gets the
same clauses when the definition is given, `MESON[defn]`). No choice
axiom: the instances found are ground, and each Skolem term is replaced by
a variable from a case split, `meson_skolem : ((forall y, P y) -> G) ->
(forall y, ~ P y -> G) -> G` (from `classic`). A Skolem term facing a
different variable, constructor or inductive type is not given to Rocq's
unification. Commits 9dd6250, 442930f (the new goal at the leaves is given
through `@id`: with a cast, Rocq kept the β-redexes of the proofs' types,
which lost 4 problems under `Meson Unfold`).

Runs: `RUNS=1 sh bench/run2multi.sh` (5 configurations of
bench/configs2.txt, timeout 5 s), before = 6ce7453, after = 442930f.
"Timeouts" are attempts at 5 s (all failures). Median: time of the solved
attempts. One run each, so times are noisy.

The 392 problems of bench/LEVEL2.md (before: 3m39s, load 1.11 → 3.41;
after: 4m25s, load 1.62 → 2.09):

| configuration | solved | gained | lost | timeouts | median time (s) |
|---|---|---|---|---|---|
| base | 62 → 63 | 1 | 0 | 0 → 0 | 0.057 → 0.061 |
| unfold | 75 → 98 | 23 | 0 | 0 → 0 | 0.049 → 0.072 |
| views | 76 → 77 | 1 | 0 | 0 → 0 | 0.053 → 0.048 |
| conv | 129 → 130 | 1 | 0 | 0 → 0 | 0.055 → 0.057 |
| all (defaults) | 191 → 214 | 23 | 0 | 0 → 2 | 0.064 → 0.066 |

Gained with the defaults: bigop.big_andbC, bigop.big_condT,
bigop.prodn_gt0, finset.cardsE, finset.setC_inj, fintype.eq_existsb_in,
fintype.leq_card, fintype.negb_exists, fintype.seq_sub_axiom,
path.path_filter, path.path_mask, path.path_pairwise, path.path_sortedE,
path.sorted_filter, path.sorted_mask, path.sorted_pairwise,
prime.eq_partn, prime.eq_pnat, seq.eq_allrel, seq.eq_pairwise,
seq.mem_allpairs, seq.perm_allpairs, seq.sub_allrel. Gained with unfold:
bigop.prodn_gt0, eqtype.inv_eq, fingraph.same_connect,
fingraph.same_connect_r, finset.can2_imset_pre, finset.setC_inj,
fintype.card_image, the 7 path problems above, path.subseq_path,
path.subseq_sorted, prime.eq_partn, prime.eq_pnat,
prime.sub_pnat_coprime, seq.eq_allrel, seq.map_inj_uniq, seq.sub_allrel,
seq.sub_pairwise. The 2 new timeouts (ssrnat.inj_homo_ltn_in,
ssrnat.inj_nhomo_ltn_in) failed before in 1.1 s; the failures take longer
on average (0.67 s → 1.09 s with the defaults): the definitions give the
search more clauses.

The 333 problems of bench/LEVEL2H.md (fingroup, algebra). They are no
longer strictly held out: they were run (before/after) while this change
was made, though the change was designed on the 392 only. Before: 12m40s,
load 2.63 → 2.04; after: 12m44s, load 2.04 → 1.76.

| configuration | solved | gained | lost | timeouts | median time (s) |
|---|---|---|---|---|---|
| base | 36 → 36 | 0 | 0 | 0 → 0 | 0.066 → 0.068 |
| unfold | 36 → 37 | 1 (fingroup.lcoset_inj) | 0 | 0 → 0 | 0.066 → 0.076 |
| views | 37 → 37 | 0 | 0 | 0 → 0 | 0.067 → 0.067 |
| conv | 157 → 158 | 1 (poly.monic_prod_XsubC) | 0 | 0 → 0 | 0.058 → 0.059 |
| all (defaults) | 197 → 199 | 2 (poly.lead_coef_prod, poly.monic_prod_XsubC) | 0 | 0 → 0 | 0.061 → 0.063 |

Proof terms and MesonWhy, `RUNS=1 sh bench/run2.sh` with the defaults on the
392 (replay of the solved proofs; before: 2m30s, load 3.21 → 4.15;
after: 3m18s, load 3.02 → 3.66; this run solves 192 → 215, one more than
above each time): meson proof terms, median 482 → 525 nodes, max 4276 →
14952 (the 7 path problems, 8 to 15 thousand nodes: one case split per
Skolem term, each case with its own propositional proof); instances
added, median 1 → 1, max 4 → 4 (bench/MesonFOInfo.v now also finds the
instances under the `@id` of the leaves). Failures by MesonWhy class:
hidden forall 69 → 50, conversion 32 → 28, view 36 → 36, equation 23 →
23, connected 6 → 6, bool 2 → 2, other 12 → 12, not_Prop 21 → 21.

What remains of the 68 hidden-forall failures of the diagnosis above: 18
of its 23 "premise universal" problems are solved (also 5 problems outside
the 68). Left: path.sorted_ltn_nth and ssrnat.leq_pfact (solved with
`Set Meson Budget 50000`), bigop.exchange_big_dep, prime.primes_uniq,
path.sorted_leq_nth (budget 50000 not enough); equality 19 and missing
facts 22 (not addressed: equality reasoning is out of scope here, missing
facts are not cited by the bench); other 4.

## Regressions of universals in premises, fixed (2026-12-17)

Runs: `RUNS=1 sh bench/run2.sh` with the defaults on the 392 (replay of
the proofs), before = 442930f (bench/_out2_after), after = commits
5657194 and 1415366; the machine was shared (load average 2 at the start,
about 10 during the runs), so times are noisy.

| | before | after |
|---|---|---|
| solved | 214 | 214 (the same problems) |
| proof term, median / max nodes | 525 / 14952 | 525 / 7400 |
| attempts at the 5 s timeout | 2 | 0 |
| mean time of the failed attempts (s) | 1.10 | 0.53 |

Proof size. Each Skolem term was replaced by a variable from a case split
(`meson_skolem`), and the propositional proof was copied in each case:
2 to 4 copies on the 7 path problems. Now, when the type of the Skolem
term has a variable in the context, there is one case
(`meson_skolem_in`, the drinker's paradox, from `classic`): a new y with
the hypothesis `P y -> Formula`, which is exactly the instance of the
Skolemized definition that the search used. The 7 path problems go from
8 to 15 thousand nodes to 3 to 4 thousand. The case split stays when the
type has no variable (it may be empty): the largest proofs are now
finset.can2_imset_pre (7400) and seq.mem_allpairs (7327), whose Skolem
terms have types without variables (`aT : finType`, `S : eqType`); they
were not solved before. A case split on the type (empty or not, for all
its Skolem terms at once) was tried and gave larger proofs (8783 and 8221
for these two). The checker and `meson_sound` are unchanged, `classic` is
still the only axiom.

Failure time. The failures of Rocq's unification were remembered with the
printing of the two atoms (Printing All) as key, computed before each
call: 5.6 ms per call, 7 s of the 7.3 s of ssrnat.inj_homo_ltn_in (the
definitions give more candidate clauses, so more calls). An Elpi key (the
atoms with numbered marks for the unification variables) still costs
about 1 ms, more than most calls to Rocq's unification (0.2 to 1 ms). So
only the slow failures (more than 5 ms) are kept, with a skeleton of the
two atoms (head constants) compared before the key is computed. This
changes the time only, not the result: a problem kept fails anyway and the
budget step is counted before. ssrnat.inj_homo_ltn_in and
ssrnat.inj_nhomo_ltn_in now fail in about 1 s (5 s timeouts before),
finset.bigcup_disjoint (the reason for the memory) in 0.8 s (1.2 s).

## Budget cases (2026-12-17)

The five problems of the "premise universal" class left after universals
in premises. Steps counted with an instrumented copy of MesonFO.v.

Where the budget goes, on path.sorted_ltn_nth (proof found at depth 12
after 13031 steps with `Set Meson Budget 50000`): 8673 steps (67%) are
tries of candidate clauses whose atom does not unify with Elpi's
unification and goes to the conversion test, 3085 (24%) calls to Rocq's
unification, 1254 (10%) the inferences themselves (484 extensions, 770
reductions). HOL Light's meson.ml never tries such candidates: its rules
are indexed by predicate symbol and only the rules of the right predicate
are tried. Here any two atoms may be convertible, so the index has to be
modulo conversion:

- rigid skeletons (commit 2f89b21, MesonFO.v): each literal of a clause
  carries the weak head normal form of its atom (Rocq's `lazy.whd`) as far
  as the head is rigid (variable of the context, Skolem function,
  inductive type, constructor, product), to depth 3, computed once when
  the clauses are made. Reduction commutes with substitution, so two
  atoms whose skeletons have different rigid heads at the same place are
  not convertible, and no unification is tried between them. On
  sorted_ltn_nth this removes the calls between `is_true b` (an equation
  `b = true`) and `{in D & &, R}` (a product): 3085 → 1952 calls. The
  boolean atoms of mathcomp all have the skeleton `eq bool _ true` with a
  hole (their head constants, `leq`, `sorted`, `in_mem`, reduce to a
  `match` on a variable), so most pairs cannot be told apart.
- A pruned try still counts one step: with the step not counted, the
  search goes further in the same budget, the failures got slower (mean
  0.53 → 0.67 s on the 392) and no problem was gained. Counted, the search
  is the same as before (214 solved, the same), with fewer calls to Rocq's
  unification; mean failure 0.53 → 0.52 s (noise level).
- Not counting the failed candidate tries at all (only inferences and
  calls to Rocq's unification, as HOL Light counts inferences) solves
  sorted_ltn_nth and leq_pfact with the default budget (2.1 s and 1.6 s)
  but the failures take 2 to 3 times longer (fingraph.fpath_finv_f_cycle
  1.6 → 3.1 s): not kept.
- HOL Light's skew (`meson_skew = 3`: the first half of a list of
  subgoals gets a third of the budget, not a half): no change on
  sorted_ltn_nth (budget still exhausted), not kept.

Result per problem (defaults, then what it would take):

| problem | result | why |
|---|---|---|
| path.sorted_ltn_nth | budget exhausted | proof at depth 12 after 11899 steps (2.4 times the default budget, 2.1 s with `Set Meson Budget 12000`): the Skolemized `{in P & &, transitive leT}` needs 3 Skolem terms and the transitivity chain |
| ssrnat.leq_pfact | budget exhausted | proof at depth 9 after about 10450 steps (2.1 times the budget, 1.5 s) |
| path.sorted_leq_nth | out of reach | also `{in P, reflexive leT}`: one more definition and the reflexive literal `leT x x` that the transitivity clause matches; not found with a budget of 200000 (37 s) |
| prime.primes_uniq | out of reach | no proof up to depth 100 even with a budget of 200000 (7.7 s): `sorted ?leT (primes n)` from `sorted_uniq` (type `Equality.sort ?T`) must meet `sorted ltn (primes ?n)` (type `nat`) while both atoms are open, and Rocq's unification is only called when one atom is ground (README, Meson Conversion); `?leT` is bound only by this very atom. Each part alone is proved by meson (`transitive ltn` from ltn_trans, `irreflexive ltn` from ltnn, the conclusion from the two as hypotheses) |
| bigop.exchange_big_dep | out of reach | missing fact: the mathcomp proof is `exchange_big_dep_idem` applied to `mul1m` (idempotence of the unit), which the bench does not give |

So the two first ones need a larger budget (about 12000), which we do not
make the default: the failures would take 2.4 times longer.

## Equality: design (2026-12-17, before the implementation)

Method: HOL Light's MESON (meson.ml, `create_equality_axioms`, used by
`SIMPLE_MESON_REFUTE` unless `meson_brand` is set): when the predicate `=`
occurs in the clauses, add as ordinary clauses
- reflexivity `x = x` and the axiom `~(x = y) \/ ~(x = z) \/ (y = z)`
  (symmetry and transitivity in one clause: symmetry with z := x and
  reflexivity);
- a congruence axiom for each function symbol and each predicate symbol
  that occurs (`create_congruence_axiom`): `x1 = y1 -> .. -> xn = yn ->
  f x1 .. xn = f y1 .. yn`, and `x1 = y1 -> .. -> P x1 .. xn -> P y1 ..
  yn`.

Here they are ordinary lemmas given to `meson [..]` (MesonFO.v only), each
with a Rocq proof term (`eq_refl`, `eq_ind`), so their instances are
type-checked like the others, and the checker (MesonCore.v),
`meson_sound` and the axiom (`classic` only) are unchanged. Rocq's
symbols have dependent arguments (types, structures: `@nth T x0 s i`,
`@eq_op T x y`): only the arguments that can be abstracted (Rocq
type-checks the statement) become variables, the others stay as they
occur; one axiom per symbol, per instance of its dependent arguments, with
one equation per argument position (HOL Light's form, all positions at
once, would make clauses of n + 1 literals for n arguments; with one
position at a time a rewrite inside a term is a chain of steps, as in
Harrison's Handbook, section 4.3; we take one position per clause, 2 or 3
literals, and compare on the bench if needed). The heads are the head
constants and variables of the subterms of the atoms; `is_true` is a
predicate like the others (a boolean atom `is_true b` gets
`b1 = b2 -> is_true b1 -> is_true b2`).

Not chosen: Brand's modification (HOL Light's `meson_brand`, off by
default there) flattens the terms and needs only reflexivity, but changes
all the clauses (the instances would no longer be instances of the
lemmas, so the proof reconstruction would change); paramodulation is a
different calculus, outside model elimination.

Expected cost: 2 axioms plus one clause per argument position of each
symbol (tens of clauses on a mathcomp goal); the variable atom `x = y` of
the symmetry/transitivity axiom and of each congruence premise connects
with every equation, the blow-up noted above (variable-headed literals).
The budget bounds it. Option `Meson Equality` (bool); it is on by default
only if it loses no problem on the two benches (losses and timeouts will
be measured).

Estimate: generation of the axioms and option, 1 session of work; bench
runs on the 392 and the 333 (about 20 min); tuning (one position at a
time or all, which symbols) 1 more session if the first measure shows
blow-ups.

## Equality: results (2026-12-17)

Implementation as in the design above (MesonFO.v: `eq-axioms`,
`cong-axioms`, commits f68720f and 3ee373a, option in Meson.v). The option `Meson
Equality` became a string with a third value, `"retry"`: a second search
with the equality axioms, only when the first one, without them, fails
(the first search's failure is then an Elpi failure, not an error, and the
choice points before it are cut). The checker and `meson_sound` are not
changed; FOExamples q1 (e1 of the conversion examples, which needs the
symmetry of `=`) and q2 are proved, `Print Assumptions` shows `classic`
only.

Runs: `RUNS=1 sh bench/run2multi.sh` with bench/configs2eq.txt (removed since; the
defaults, with `Meson Equality` "off", "on", "retry"), timeout 5 s.
The machine was shared (load average about 11 during both runs: 4 min for
the 392, 14 min for the 333; bench/_dbg/_out2m_eq392.time and
_out2m_eqho.time, not in git, like all the run outputs).

| bench | Meson Equality | solved | gained | lost | timeouts | mean failure (s) | median success (s) |
|---|---|---|---|---|---|---|---|
| 392 | off | 214 | | | 0 | 0.50 | 0.074 |
| 392 | on | 229 | 30 | 15 | 0 | 0.68 | 0.109 |
| 392 | retry | 244 | 30 | 0 | 0 | 1.08 | 0.084 |
| 333 | off | 200 | | | 0 | 0.35 | 0.077 |
| 333 | on | 203 | 5 | 2 | 0 | 0.81 | 0.117 |
| 333 | retry | 205 | 5 | 0 | 0 | 1.10 | 0.084 |

Lost with "on" (budget exhausted: the axioms add clauses whose atom
`x = y` matches every equation; for example eqtype.contraTeq is proved
with a budget of 50000 in 2.5 s): on the 392 eqtype.contraFeq,
contraFneq, contraNeq, contra_not_neq, contraPneq, contraTeq,
finset.pblock_inj, fintype.canF_sym, eq_existsb_in, leq_card,
path.mem2lf, mem2rf, path_pairwise, path_sortedE, sorted_pairwise; on the
333 morphism.eq_morphim, ker_rcoset.

Gained (the same 30 with "on" and "retry" on the 392): of the 19
equality problems of the diagnosis, bigop.expn_sum,
fintype.cast_ord_comp, cast_ord_id, cast_ordK, cast_ordKV, path.merge_map,
sort_map, tuple.bseq_tagged_tupleK, widen_bseq_id, widen_bseq_in_bseq,
widen_bseqK, widen_bseq_trans (12); of the 4 "other",
fintype.enum_rankK, nth_enum_rank, ssrnat.subSnn (3); and
eqtype.contra_not_eq, eq_refl, fintype.eq_card0, eq_card1, eq_card_prod,
eq_card_sub, eq_cardT, eq_codom, monoid.commgg, commgVg, commgXg,
seq.mem_head, ssrnat.sqrn_gt0, sqrn_inj, subnSK. On the 333:
action.acts_sum_card_orbit, fingroup.norm_joinEr, morphism.restr_isom,
perm.cast_perm_sym, poly.size_map_polyC.

Default. "on" loses problems on both benches, so it is an option.
"retry" loses none (a problem solved without the axioms is solved by the
first search, unchanged) and gains 30 and 5, at the price of the time of
the failures, which run two searches: mean 0.50 → 1.08 s and 0.35 → 1.10 s,
no attempt at the 5 s timeout. The default is "retry"; `Set Meson
Equality "off"` gives back the previous behaviour. (Later the same day,
in the cleanliness pass, the mode "on" was removed: the option is now a
flag, set = "retry", unset = "off".)

The 7 equality problems left fail with "on" even with a budget of 50000
(6 to 11 s): rcons_injl, rcons_injr need the injectivity of pairs (a
property of constructors, not given by the equality axioms);
bigop.eq_big_nat, fingraph.eq_froot, eq_froots rewrite inside functions
given as arguments (`\big[op/x]_(i < n) F i`, `froot f`), which the
first-order congruence axioms cannot do (it would need extensionality);
eqtype.invariant_inj, fintype.nth_ord_enum: the search does not find the
chain of rewrites within the budget.

## Final measurement (2026-12-17)

`RUNS=1 sh bench/run2multi.sh` with bench/configs2.txt (the four partial
configurations now with `Meson Equality` unset, "all" = the defaults,
second search with the equality axioms), timeout 5 s, commit 6c59d74 (after the cleanliness pass of README.md). The machine was
shared: load average 2 to 6 (392: 3 min 50 s; 333: 13 min 20 s).

| configuration | 392: solved (2026-12-16 → now) | 333: solved (2026-12-16 → now) |
|---|---|---|
| base | 63 → 63 | 36 → 36 |
| unfold | 98 → 98 | 37 → 37 |
| views | 77 → 77 | 37 → 37 |
| conv | 130 → 130 | 158 → 158 |
| all (defaults) | 214 → 244 | 199 → 204 |

With the defaults: no attempt at the 5 s timeout (392: 2 → 0; 333:
0), mean time of a failed attempt 1.04 s on the 392 and 0.94 s on the
333 (two searches when the first fails), median time of a solved attempt
0.068 s and 0.064 s. Before the cleanliness pass (rigid skeletons, same
day, load about 11) the 333 gave 205: morphism.eq_morphim is lost without
the skeletons (budget exhausted in the second search; solved in 0.7 s with
them); the 392 gives the same 244 problems.

Limits, in plain words:
- missing facts (22 of the 68 hidden-forall failures): the mathcomp proof
  uses facts that the bench does not give (it gives only the lemmas the
  proof cites); meson cannot invent them;
- equality (7 of 19 left): injectivity of constructors (pairs) is not
  given by the equality axioms; rewriting inside a function given as an
  argument (big operators, `froot f`) would need extensionality; some
  rewriting chains are longer than the budget allows;
- budget (2): path.sorted_ltn_nth and ssrnat.leq_pfact need about 12000
  steps, more than the default 5000;
- out of reach (3): path.sorted_leq_nth (search too large),
  prime.primes_uniq (two open atoms that only Rocq's unification could
  match), bigop.exchange_big_dep (missing fact `mul1m`);
- other (1 of 4 left): monoid.divg_eq (the curried first-order unification
  takes `?f := mulg x` for `?f ?x` against `x / z`);
- failures take about twice as long as without the equality axioms.

## Second cleaning pass: measurement (2026-12-17, evening)

The second cleaning pass (README.md, Design and cleanliness) changed one
thing that can be seen on the bench: with `Meson Equality` set, a failing
goal where `=` does not occur is no longer searched twice. Same command
and configurations as the final measurement above (`RUNS=1 sh
bench/run2multi.sh`, bench/configs2.txt, timeout 5 s, one run), at
commit aad3ca1; compared with the final measurement (commit 6c59d74,
bench/_out2m_c392 and _out2m_cho) by bench/compare2.sh. Outputs in
bench/_out2m_e392 and _out2m_eho (not in git). Machine shared, load
average 2 to 4 (392: 3 min 30 s; 333: 13 min 10 s).

| configuration | 392: solved (before → after) | 333: solved (before → after) |
|---|---|---|
| base | 63 → 63 | 36 → 36 |
| unfold | 98 → 98 | 37 → 37 |
| views | 77 → 77 | 37 → 37 |
| conv | 130 → 130 | 158 → 158 |
| all (defaults) | 244 → 244 | 204 → 204 |

The same problems are solved in every configuration (no problem gained
or lost), no attempt at the 5 s timeout, no file killed.

Times with the defaults (one run each, so differences of 10 to 20 % are
within the noise of a shared machine; the attempt that failed in 1.1 s
before took 3.1 s once in this run, fintype.nth_ord_enum, and 1.55 s
when run alone three times, against 1.48 s with the code before the
pass):

| bench | mean failure (s): before → after | median success (s): before → after |
|---|---|---|
| 392 | 1.03 → 0.96 | 0.068 → 0.074 |
| 333 | 0.94 → 0.88 | 0.064 → 0.063 |

Failures that took less than 0.7 times as long as before: 31 of 148 on
the 392 and 29 of 129 on the 333, the cheap failures of goals without
`=` (for example fingraph.fconnect1 0.35 → 0.13 s, seq.perm_refl 0.39 →
0.16 s); the mean failure time drops by only 6 %, since the failures
with `=` dominate it.

A first version of the pass (commit 079d20c, bench/_out2m_d392 and
_out2m_dho) built the equality axioms before the first search: same
solved problems, but median success 0.068 → 0.081 s on the 392 and 0.064
→ 0.085 s on the 333, while the configurations without equality did not
move. Fixed in aad3ca1 (the axioms are built only for the second search),
measured above.

Not measured: the attempts with several runs (RUNS=3), the replay of
the proofs (Qed time, term sizes) and MesonWhy (bench/run2.sh), which
run2multi.sh does not do; the cleaning does not change the proofs found.

## Third cleaning pass: measurement (2026-12-22)

The third cleaning pass (branch meson-clean) shares the search between
the two levels: one Elpi database `meson.db` (Meson.v) with the options,
the reification, the clausal form and model elimination; level 2 adds
unification to it by clauses grafted with `:before`, and takes its
clauses from `cnf` of MesonCore.v instead of its own copy in Elpi (so the
boolean connectives under `is_true` are now read by the first-order
search too). The Skolem clash became the general clash rule (any rigid
heads). Command: `sh bench/run2.sh` (3 runs, timeout 5 s, replay of the
proofs and MesonWhy), before at 158dddd (bench/_out2_base3) and after at
the end of the pass (bench/_out2_final; not in git). Machine shared, load
average 2 to 4.

| | before (158dddd) | after |
|---|---|---|
| solved (of 392) | 239 + 1 mixed | 245 + 1 mixed |
| lost | | none |
| gained | | eqtype.contra_eq, contra_eqN, contra_eq_neq, contra_eqT, contraNneq, contraTneq |
| mean time of a success (s) | 0.201 | 0.193 |
| mean time of a failure (s) | 1.10 | 1.14 |
| attempts at the 5 s timeout | 0 | 0 |
| median / max proof term (nodes) | 554 / 7276 | 535 / 7276 |

The mixed one is monoid.val1 (solved in 2 runs of 3) in both. The 6
problems gained need the boolean connectives in the first-order search
(for example `contra_eq : (c -> x == y) -> x != y -> ~~ c`, where
`x != y` is `~~ (x == y)`); this comes from using the clausal form of
level 1, not from a new mechanism. Each intermediate step was also run
once (`RUNS=1`): the solved problems changed only at that step. The 244
of the README (run2multi.sh, one run) were not reproduced by run2.sh
before the pass (239 + 1): the difference is older than this pass.

## Tags (2026-12-22)

The global options `Meson Unfold`, `Meson Views`, `Meson Conversion` and
`Meson Budget` were replaced by tags of each call (`nounfold`,
`unfold c1 .. cn`, `noviews`, `noconv`, `budget N`, defaults unchanged:
every mechanism on, budget 5000). `sh bench/run2.sh` (3 runs) gives the
same result as the third cleaning pass: 245 + 1 mixed (monoid.val1), the
same problems, no timeout, no file killed; mean success time 0.169 s,
mean failure time 0.98 s (0.193 s and 1.14 s before, load noise); run
486 s. The runs with mechanisms off in the sections above used the old
options; `bench/configs2.txt` gives the same configurations as tags (not
rerun).

Then `Meson Term Size` and `Meson Equality` became the tags `size N`
(default 2000) and `noeq` (equality on by default): no global option is
left. `sh bench/run2.sh` (3 runs): again 245 + 1 mixed (monoid.val1), the
same problems, no timeout, no file killed; mean success time 0.168 s,
mean failure time 0.95 s; run 508 s.
## Head variables given instantiated (2026-12-18)

Rule of the generator (bench/level2bench.ml, phase `insts`, Elpi query of
bench/Level2Inst.v): a cited lemma with a head variable (a universally
quantified variable that is the head of an atom after unfolding, `leT` in
`path.sorted_uniq`: `transitive leT`, `sorted leT s`) is given with the
values of its head variables read in the proof term of the problem, one
instance per distinct value; the variables that occur in the types of
the head variables are left `_`, the others are abstracted
(`fun meson_x2 => @homoW _ _ meson_x2 leq ..`), so that nothing is left
to guess. Example: prime.primes_uniq is now `meson
[(@sorted_uniq _ (fun m : nat => [eta leq m.+1])); ltn_trans; ltnn;
sorted_primes]` (the value is `ltn` unfolded, as in the proof term).
When no value can be read the lemma is given as before. Function
variables inside terms (`f` in `injective f`) are not head variables.

| bench | problems with a head variable | instantiated | not read: goal variable / other | solved before → after |
|---|---|---|---|---|
| 392 | 76 | 21 | 52 / 3 | 244 → 245 |
| 333 | 8 | 0 | 8 / 0 | 204 (files unchanged, not rerun) |

"Goal variable": the value is a variable of the problem itself (for
example path.eq_in_path gives `leT := e`, its own relation). On the 392
(`RUNS=1 sh bench/run2multi.sh`, outputs in bench/_out2m_j392, compared
with bench/_out2m_e392): gained prime.primes_uniq (0.50 s), nothing
lost, the other configurations unchanged; the 20 ssrnat problems
instantiated (`homoW`, `mono_inj`, `total_homo_mono`, ...) still fail.
With the defaults: median success 0.074 → 0.079 s, mean failure 0.96 →
1.05 s (one run, a counting job ran at the same time). The generated
files of the 333 are byte-identical to those of the reference run, so it
was not rerun.

## Metis' first-order problems (2026-12-22)

**Problems.** The 154 problems of Metis' `src/problems.sml` (J. Hurd,
https://github.com/gilith/metis commit d03cc2e, LITERATURE.md) that are
not propositional (the 25 others are `bench/Metis.v`): Pelletier 18-60,
Gilmore, Los, Steamroller, model completeness, the equality problems
(group, ring and set theory, congruence closure, ...), 25 TPTP problems
and the 27 HOL Light subgoals sent to MESON_TAC. `ocaml bench/metis2rocq.ml
fo problems.sml bench/MetisFO.v` translates them all (Metis' own lexer,
infix table and parser, so `(x)` is the constant x even under a binder of
x, as in Metis): one sort `U : Type`, the constants, functions and
predicates are variables of the statement (`f : U -> U`, `p : U -> U ->
Prop`, `r : Prop`), infix symbols get word names (`+` `plus_`, `*`
`times_`, `.` `apply_`, `==` `equiv_`, `<=` `le_`, `{t}` `holds_ t`, `~ x`
in a term `neg_ x`, ...), numerals `num0_`, `num1_`; a variable `u0_ : U`
is added when no constant of sort U occurs (first-order logic has a
non-empty domain: P18, the drinker, is false on an empty type). Metis' goal
`A1 /\ .. /\ An ==> C` (the antecedents of the top-level implications,
split at their conjunctions) becomes `forall U symbols, A1 -> .. -> An ->
C`; nothing else is changed (no Skolemization, no other rewriting). Names
and comments are kept, the Metis text is in the comment of each
definition.

The hypotheses are premises of the goal, so meson reads them as context
hypotheses (`meson []`), which is the same as giving them as lemmas,
except for `exists`: a lemma `exists x, P x` is an atom for meson, a
context hypothesis is eliminated. They are not section hypotheses: with
`Hypothesis h : exists x, p x` in a section, `meson []` and `meson [h2]`
loop (timeout of 10 s on a 2-line problem): `meson_ex_goal` does `repeat
destruct` on h, which cannot be cleared from the section. firstorder:
`intros; firstorder` with `Set Firstorder Solver auto with nocore`.

**Classes** (`metis2rocq.ml fo` prints them; they follow the reading of
MesonFO.v: `quant`, `defs-of`, `sk-neg`, `meson_ex_goal`):

| class | problems | |
|---|---|---|
| a: in the scope of level 2 | 100 | nonequality 13, equality 35, tptp 25, hol 27 |
| b: a hypothesis `forall x, .. exists y, ..` | 21 | MICHAEL_NORRISH_BUG, RELATION_COMPOSITION, SLEDGEHAMMER, P20, P36, P37, P38, P40, P41, P42, P44, GILMORE_5, GILMORE_7, GILMORE_8, GILMORE_9, GILMORE_9a, STEAM_ROLLER, EWD_2, AGATHA, DIVIDES_9_1, DIVIDES_9_2 |
| c: other | 33 | below |

Class c, with the reason (the first one met):
- not a theorem (3): LOGICPROOF_1999 and GILMORE_2 (problems.sml says
  so), SPLITTING_UNSOUNDNESS (`!x. p x ==> !x. q x ==> F`: the second x
  shadows the first, U = {a, b}, p = {a}, q = {b} is a countermodel;
  Metis checks that it is not proved);
- a quantifier inside an existential premise (12): the goal `exists x,
  forall y, ..` is refuted into the hypothesis `~ exists x, forall y,
  ..`; `quant` reads `x` as a variable but `defs-of` gives no definition
  to a universal under an existential premise, so `forall y, ..` stays
  an atom: P18 (the drinker), P19, P24, P35, P58, GILMORE_1, GILMORE_3,
  GILMORE_4, GILMORE_6, P51, P52, UNSKOLEMIZED_MELHAM (P18 written as the
  hypothesis `forall x, (forall y, d x -> d y) -> False` is proved);
- a quantifier under `~`, `/\`, `\/` or `<->` in the conclusion (11): P22,
  P23, P29, P33, P34, P39, P60, LOS, MODEL_COMPLETENESS, WISHNU,
  REVERSE_REVERSE (`intros` does not go through `~`: P39 `~ exists x, ..`
  fails, and is proved after `intros [x H]`);
- a quantifier under `/\`, `\/`, `<->` or `~` in a hypothesis or a
  premise (6): P25, P26, P43, P45, P46, P50;
- an existential in the conclusion of a hypothesis, not under a universal
  (1): P28 (in the hypothesis `(!x. q x \/ r x) ==> ?x. q x /\ r x`,
  the `exists` is an atom).

**Measure.** `METIS=problems.sml JOBS=2 sh bench/run2.sh` (new option
METIS: the files come from `metis2rocq.ml gen`, class a by default,
`CLASSES=bc` for the others; no firstorder+core, no MesonWhy), commit
d916458, timeout 5 s, medians of 3 runs, 2 files at a time, load
average 2 to 7; 14 min. Outputs in bench/_mfo (not in git).

| collection | problems (class a) | meson | firstorder | both | meson only | firstorder only | meson time | firstorder time | meson instances | meson cert size |
|---|---|---|---|---|---|---|---|---|---|---|
| nonequality | 13 | 11 | 7 | 7 | 4 | 0 | 0.08 | 0.001 | 2 | 4 |
| equality | 35 | 14 | 4 | 4 | 10 | 0 | 0.148 | 0. | 2 | 3 |
| tptp | 25 | 3 | 3 | 1 | 2 | 2 | 0.207 | 0.053 | 3 | 5 |
| hol | 27 | 1 | 1 | 1 | 0 | 0 | 0.14 | 1.687 | 2 | 1 |
| total | 100 | 29 | 15 | 13 | 16 | 2 | | | | |

- meson solves 29 of the 100, firstorder 15; 16 by meson only (mostly
  equality: SYMMETRY, TRANSITIVITY, INJECTIVITY_2, JUDITA_1/3/4,
  SELF_REWRITE, EWD_1, ...; P21, P30, P59, SIMPLE; LCL187-1, NUM014-1), 2
  by firstorder only (PUZ001-1 2.7 s, PUZ020-1 0.05 s).
- meson, solved: attempt 0.13 s (max 0.47 s, SELF_REWRITE), Qed 0.001 s
  (max 0.006 s), proof term 560 nodes (max 3043), 2 instances (max 7),
  certificate 4 nodes (max 7), 7 clauses (max 28); only axiom
  `Classical_Prop.classic`. firstorder, solved: 0.001 s (max 2.7 s),
  term 299 nodes (max 2438), no axiom.
- The largest meson proofs: JUDITA_1 (7 instances, certificate 7 nodes, 9
  clauses), JUDITA_3 (6, 7, 9), LCL187-1 (6, 6, 15; 0.41 s), P32 (3, 7,
  10), PUZ011-1 (1 instance, 5 nodes, 28 clauses, term 3043), Encode_28
  (2, 1, 20; term 2814).
- The 71 failures of meson are all `search budget exhausted` (Meson Budget
  5000; messages read with an Ltac2 catch, bench/_mfo/why), median 1.06 s,
  max 3.9 s, no timeout. firstorder: 35 of its 85 failures are timeouts.
- Notable failures: the group, ring and lattice problems
  (GROUP_INVERSE_INVERSE, KLEIN_GROUP_COMMUTATIVE, JACOBSON_2, the TPTP
  GRP/LAT/ROB/ALG/BOO/COL problems: equational reasoning by the equality
  axioms only), P48/P49 (case analysis on equalities), P55 and PUZ001-1
  (Agatha), 26 of the 27 HOL subgoals.

With `Set Meson Budget 50000` (one run, `MESON_OPTS`): 36 solved (+7:
CONGRUENCE_CLOSURE_EXAMPLE 1.1 s, UNION_2 1.7 s, UNION_2_SUBSET 0.7 s,
int_arith_139 2.8 s, TOBIAS_NIPKOW 0.6 s, PUZ001-1 1.2 s, PUZ020-1 0.9 s;
firstorder solves nothing that meson does not), and 48 of the 64
failures then reach the 5 s timeout.

Classes b and c, once (`CLASSES=bc RUNS=1`): meson solves 3 of the 54
(SLEDGEHAMMER, P25, GILMORE_6: the quantified atoms are not needed, for
example SLEDGEHAMMER is `A ==> A`), firstorder 16 (P22, P26, P28, P29,
P33, P34, P39-P42, P44, P60, GILMORE_6, GILMORE_7, MICHAEL_NORRISH_BUG,
P25); none of the 3 non-theorems is proved.

## Log

- 2026-12-17, part 1 done: largest proof 14952 → 7400 nodes (path
  problems 3 to 4 thousand), timeouts 2 → 0, mean failure 1.10 → 0.53 s,
  214 solved as before (bench/_out2_p1b).
- 2026-12-17, part 3 design written (section Equality: design): HOL Light's
  equality axioms as ordinary lemmas, option Meson Equality, checker
  unchanged; estimate 1 to 2 sessions plus 20 min of bench.
- 2026-12-17, part 2 done (section Budget cases): rigid skeletons index the
  candidates (calls to Rocq's unification 3085 → 1952 on sorted_ltn_nth); no
  new problem: 2 need about 12000 steps, 3 are out of reach (reasons listed).
- 2026-12-17, part 3 done (section Equality: results): Meson Equality "retry"
  (default) gains 30 on the 392 and 5 on the 333, loses none; mean failure
  about 1.1 s (two searches); "on" loses 15 and 2.
- 2026-12-17, cleanliness pass and part 4: rigid skeletons removed (333:
  205 → 204), Meson Equality a flag; final runs 244/392 and 204/333, no
  timeout; README section "Design and cleanliness".
- 2026-12-17, second cleaning pass (079d20c, aad3ca1): no second search
  when `=` does not occur, option readers in meson.options, dead code and
  stale comments; reran: 244/392 and 204/333 as before, same problems,
  no timeout (section Second cleaning pass).
- 2026-12-22, third cleaning pass (branch meson-clean): one search for both
  levels, level-2 clauses from cnf, general clash rule; 245 + 1 mixed
  against 239 + 1 (6 gained, none lost; section Third cleaning pass).
- 2026-12-22, tags replace the options Unfold, Views, Conversion, Budget:
  same 245 + 1 (section Tags).
- 2026-12-22, tags size N and noeq replace Meson Term Size and Meson
  Equality, no global option left: same 245 + 1 (section Tags).
- 2026-12-22, Metis' first-order problems (section Metis' first-order
  problems): 154 translated (bench/MetisFO.v), classes a 100, b 21, c 33;
  on class a meson 29, firstorder 15 (36 with Meson Budget 50000); every
  meson failure is the budget.

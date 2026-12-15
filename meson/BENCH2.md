# meson level 2 benchmark

Measured on 2026-12-14 with `sh bench/run2.sh` (from `meson/`), Rocq 9.1.1,
rocq-elpi 3.4.0, mathcomp 2.5.0, on an Intel Core Ultra 7 165U laptop that
was running other jobs (load average 11 to 18). Times are in seconds,
medians of 3 runs, timeout 5 s per attempt; they are noisy.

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

### Step 1: `Meson Unfold "all"`

Gained (13): eqtype.eq_axiomK, fingraph.same_connect1,
fingraph.same_connect1r, finset.pblock_inj, monoid.divIg, monoid.mulgI,
seq.catl_infix, seq.cons_subseq, seq.infix_catl, seq.perm_all,
seq.perm_has, seq.prefix_infix_trans, seq.suffix_infix_trans. Lost: none.
The hidden-forall failures go from 101 to 91. The other 91 are mostly
equation reasoning after unfolding (`cancel f g` gives `g (f x) = x`,
the proof rewrites with it) or atoms equal by conversion only. More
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

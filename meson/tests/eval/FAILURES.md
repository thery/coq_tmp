# Why the open set fails (nano with the preprocessor, after M5)

26 December 2026, tree 5be166d4.  nano proves 22 of the 48 lemmas of
Eval.v with the preprocessor (baseline/README.md, "With and without");
the 26 others are classified here, one cause each.  Evidence: the
problem given to nano (`EVAL_SHOW=1 EVAL_STOP=1 sh tests/eval/run.sh
nano 20000 DIR NAMES`, the Prep Show output in DIR/NAME.log), the error
message, and for some lemmas a check in Rocq or a run with the budget
multiplied by 4 (80000).  Columns: the result of nanoi_kripke and meson
on the same lemma (with the preprocessor).

| cause | lemma | nano | nanoi_kripke | meson | evidence |
|---|---|---|---|---|---|
| A. equal up to conversion, not syntactically | enumT | failed | failed | proved | the goal unfolds to a filter over `mem T`, the fact `filter_predT` is about `predT`: convertible predicates, different symbols |
| A | enum0 | failed | failed | proved | same with `mem pred0` / `pred0` |
| A | card1 | failed | failed | failed | `cardE` is stated for `A : {pred T}`, the goal's `#|pred1 x|` reads `pred1 x` through another `mem` instance (simpl_pred); failed at 80000 too |
| A | cardUI | failed | failed | failed | same, `[predU A & B]`, `[predI A & B]` |
| A | cardC | failed | failed | failed | same, `[predC A]`; failed at 80000 too |
| A | size_merge | failed | failed | failed | the library proof is `exact: (count_merge predT)`: `count predT s` and `size s` are convertible (checked: `erefl`) but different terms |
| A | size_sort | failed | failed | failed | same with `count_sort` |
| B. a parameter that is a value, found by unification only | addmA | failed | failed | proved | the fact quantifies over a law `SemiGroup.Law.type T`; the goal's `add : Monoid.AddLaw.type idm mul` is one only through the structures |
| B | addmC | failed | failed | proved | same, `SemiGroup.ComLaw.type T` |
| B | addmCA | failed | failed | proved | same |
| B | addmAC | failed | failed | proved | same |
| B | add0m | error | error | proved | "no instance found for the parameter idm : T" |
| B | addm0 | error | error | proved | same |
| B | cardE | error | error | failed | `unlock` at the locked value: "no instance found for the parameter x" |
| B | subsetE | error | error | failed | same |
| C. a function written as a lambda inside a term | card2 | error | error | failed | "not a first-order term: [in A]" |
| C | cardC1 | error | error | failed | same |
| C | max_card | error | error | proved | same |
| C | gtn_sorted_uniq_geq | error | error | failed | "not a first-order term: fun z x => .." (`geq`) |
| D. a hypothesis of the context not given | next_rotr | failed | failed | proved | the proof needs `Up : uniq p` (premise of `next_rot`); nano reads the goal and the given facts only |
| D | prev_rotr | failed | failed | proved | same |
| E. type parameter not at the head of a fact | mem2_seq1 | error | error | failed | "the fact inE quantifies over T : eqType" |
| F. fact missing from the set | subset_all | failed | failed | failed | the library proof uses `subsetP` and `allP`, the set gives only `sameP` (its premises stay unproved) |
| G. all facts present, not found | rot_cycle | failed | failed | failed | `cycle_catC`, `cat_take_drop` and the equation of `rot` are in the problem (a three-step rewrite); failed at 80000 too |
| G | iota_ltn_sorted | failed | failed | proved | `ltn_sorted_uniq_leq`, `iota_sorted`, `iota_uniq` are in the problem; failed at 80000 too; not yet explained |
| H. internal error | card0 | error | error | failed | "nano failed without giving a specific error" |

Counts: A 7, B 8, C 4, D 2, E 1, F 1, G 2, H 1.  A and B (15 lemmas)
are one family: the problem needs a term identified with another one up
to Rocq's conversion or unification, which the first-order reading does
not do; meson, whose atoms are compared by Rocq's unification, proves 8
of these 15.

**After the step match** (baseline/README.md, "The step match"): nano
proves enumT, enum0, card1 (A), addmA, addmC, addmCA, addmAC, add0m,
addm0 (B) and rot_cycle (G); 16 failures are left: A cardUI, cardC,
size_merge, size_sort (a match across different heads: `count predT s`
and `size s`, or a `mem` instance under a set operation); B cardE,
subsetE; C, D, E, F, H unchanged; G iota_ltn_sorted.

**After the hypotheses of the context** (prep-ctx-facts): next_rotr and
prev_rotr still fail with `Up` among the facts (Prep Show: `uniq p =
true` given, the equation of `rotr` in the second slice; the search fails
in 4.5 s, also with every fact in one slice), so their cause is now G (a
three-step rewrite: the equation of `rotr`, the instance of `next_rot`,
transitivity).  meson proves both.  The test prep_ctx_next
(tests/NanoPrep.v, with `rot`) shows the hypothesis is used.

**After the step lift** (lambda-lifting): nano proves card2, max_card,
gtn_sorted_uniq_geq (C); cardC1 fails in the search.  13 failures are
left for nano.

nanoi and nanoi_kripke also fail on 8 lemmas that nano proves (divnAC,
modnDr, modnMr, modnDmr, eqn_modDr, modnMmr, gcdnDr, gcdnMr): the
preprocessor gives them the same slices as nano (prep-problems is shared),
so the limit there is their intuitionistic search, not the preprocessor.

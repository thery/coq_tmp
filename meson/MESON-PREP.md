# meson and the preprocessor (prep/)

How `meson [lem1; ..; lemn]` (MesonFO.v) uses the preprocessor of nano
and nanoi (README, "The preprocessor (prep/)").

## Where

One place: the `solve` clause of the Elpi tactic `meson_fo` in
[MesonFO.v](MesonFO.v), with its two helpers `meson-prep` and
`meson-slice`. It calls `prep-problems` and `prep-first-slice` of
[prep/ho.elpi](prep/ho.elpi), the entry point that nano, nanoi and
nanoi_kripke call; on a slice that is not the last one (`prep-soft`)
meson's searches fail quietly (`quiet-failure :- prep-soft`).

## Order of the problems

1. The problem as given: the goal and the lemmas as written. This is
   exactly the search meson made before, so every goal meson proved is
   proved the same way, with the same proof term.
2. Only if meson finds no proof of it, `prep-problems` is called (a goal
   meson proves pays nothing for the preprocessor), and its slices that differ
   from the problem as given are tried, in order:
   - the goal with its definitions of formulas unfolded, the lemmas with
     type parameters replaced by their instances (step 1);
   - the same with the helper facts of the booleans and the equations of
     the definitions of the symbols (step 2).
3. The failure message is the one of the last problem tried (when no
   slice differs from the problem as given, that problem is tried again
   for its message).

The tag `noprep` keeps only the problem as given (the old behaviour,
for measurements). The tag `mono` is gone: its search is the first slice.

## Which steps, and why

- **Step 1, monomorphisation (prep/mono.elpi): used.** meson unifies type
  parameters itself, but giving the instances can shorten the search.
  A lemma without an instance is kept as it is: `prep-problems` runs
  under `prep-mono-keep`, which turns the errors of `prep-mono-facts`
  (made for nano, which cannot read type parameters) into "keep the
  lemma".
- **Step 2, higher-order parts (prep/ho.elpi): used.** Unfolding of
  definitions of formulas under connectives and in premises (meson only
  unfolds at the head of a conclusion or of the goal), helper facts for
  the booleans, and above all the equations of the definitions of the
  symbols (`size (x :: s) = (size s).+1`), which meson did not have.
  The explicit application `prep_app` comes with it; meson does not need
  it (its terms are Rocq terms, `a x` with `a` a variable unifies as it
  is) but it does no harm: Rocq's unification reads `prep_app a x` as
  `a x`.
- **Step 3, the type encoding (prep/types.elpi): not used.** meson's
  first-order level is many-sorted already: its variables are Elpi
  variables standing for Rocq terms, the instances it finds are Rocq
  terms typechecked by Rocq. The guard encoding (one domain `{i & S i}`,
  predicates "of sort i") is for nano and nanoi, which read one untyped
  domain; for meson it would only add guard literals to every clause and
  a second, heavier checker (`relf`, `relm`) in place of the plain Rocq
  instances.

## Proof reconstruction

Nothing changes in the checker. A slice changes:
- the goal, only up to conversion (unfolding, `prep_app`): the proof term
  is elaborated against the new goal and the kernel checks the
  conversion at `Qed` (as nano does);
- the lemmas: instances of the given lemmas (Rocq terms), lemmas of
  prep/Prep.v (no axiom) and equations proved by `erefl`.
The instances meson finds are then added to the context and the
propositional `meson` closes the goal with `meson_dec` or `meson_sound`
as before. `Print Assumptions` is unchanged (`classic` when
`meson_sound` is used, as before).

Not preprocessed: the hypotheses of the context (meson reads them as
they are; `meson [..]` introduces the premises of the goal first, so
these are not preprocessed either).

# prep: from Rocq goals to first-order problems

prep is the preprocessor of the first-order provers of
[meson/](../meson/README.md) (`nano`, `nanoi`, `nanoi_kripke` and `meson`): it turns a Rocq goal and its facts (lemmas with type
parameters, booleans, definitions, functions as arguments, several
types) into problems that an untyped first-order prover reads, and gives
the provers what they need to check their proofs in Rocq.  No step is
trusted: Rocq checks every change it makes (section "What Rocq checks, and what it does not").

It is being made a tool of its own, with a generic core, hooks and
profiles, following [DESIGN-TOOL.md](DESIGN-TOOL.md) (steps M1 to M7 of
its section 6).  Done so far:

- **M1**: the files moved from meson/prep/ to this directory, logical
  name `Prep`; no code change.
- **M2** (with the origins of M4): the database of the hooks `prep.hooks`
  ([elpi/hooks.elpi](elpi/hooks.elpi)), the steps of `prep-problems` run
  by one driver with a hook after each step, the command `Prep Show`;
  the helper facts of the booleans are now the table `prep-helper` of the
  mathcomp profile ([profiles/PrepMathcomp.v](profiles/PrepMathcomp.v)),
  their statements computed (the types of the lemmas).
- **M3**: one walk of the formulas, `prep-symbols`
  ([elpi/mono.elpi](elpi/mono.elpi)), gives the symbols of the steps
  mono, equations and facts (it replaces three walks: `mono-types`,
  `ho-syms`, `ho-subterms`); the step facts walks the problem once for
  its helper facts and its equations.  Checked: the three old walks and
  the new one gave the same lists on every lemma of the open and dev
  sets before the old ones were removed.
- **M4** (facts with their origins, slices by origin) came with M2: the
  hooks need the problem with its origins.
- **M5**: one element finder, `prep-element` (and `prep-ctx-element`,
  the context only) in [elpi/types.elpi](elpi/types.elpi), with one list
  of candidates (`prep-element-candidate`: the context, the section, the
  constants of the goal); it replaces nano's `element`, `rq-ctx-element`
  (nanoi, nanoi_kripke) and `ts-sort-element`.  The reader was already
  one (`rq-rf`, meson/nanocheck/rocq-terms.elpi).  Checked: a check
  build ran the old and the new finders at every call on the open and
  dev sets (three tactics) and found the same element every time.

## Layout and build

- [theories/Prep.v](theories/Prep.v) (`From Prep Require Import Prep`):
  the explicit application `prep_app`, the database of the hooks
  `prep.hooks` (from [elpi/hooks.elpi](elpi/hooks.elpi)) and the command
  `Prep Show`.
- [profiles/PrepMathcomp.v](profiles/PrepMathcomp.v) (`From Prep Require
  Import PrepMathcomp`): the mathcomp profile, the helper facts of the
  booleans (section "Hooks and profiles").
- [elpi/mono.elpi](elpi/mono.elpi), [elpi/ho.elpi](elpi/ho.elpi),
  [elpi/types.elpi](elpi/types.elpi): the steps, in Elpi.  They are not
  compiled here: the tactics of meson/ load them (meson/Makefile puts
  them in its Elpi files; meson/MesonFO.v reads elpi/mono.elpi with
  `From Prep.elpi Extra Dependency`).
  The tactics accumulate the database `prep.hooks` before them.

`make` here compiles the Rocq files (Rocq 9.2, rocq-elpi 3.7.0,
mathcomp 2.6); `make` in meson/ runs it first.  A project that uses
prep declares `-R ../prep Prep` (meson/_RocqProject).

## How it works

nano and nanoi are untyped first-order provers: one domain, no type
parameters. The preprocessor turns a Rocq goal and its facts into such a
problem, in three steps, each an Elpi file loaded by the tactics (`make` in meson/
puts them in `meson/nanocheck/nano_rocq.elpi`, `nanoi_rocq.elpi`,
`nanoi_kripke_rocq.elpi`); the interface of each file is written at its
top. No file of prep/ has code of a prover.

    goal + facts
      -> elpi/mono.elpi   facts with type parameters -> their instances
      -> elpi/ho.elpi     higher-order parts         -> first-order formulas,
                                                     helper facts, slices
      -> elpi/types.elpi  several types (sorts)      -> one domain, guards
      -> the prover       nano, nanoi, nanoi_kripke

Each prover calls the first two steps from one place, its `solve`
clause: `prep-problems` (elpi/ho.elpi) gives one or two *slices* (a goal
convertible to the given one, facts and their statements), and
`prep-first-slice` tries the prover on each in order. The third step is
called by the prover's reading of the goal (meson/MesonNano.v,
meson/nanocheck/nanoi-sorts.elpi), which gives it its terms (`ts-mk-term`).
`meson` gets the slices of `prep-problems` (`meson-prep`, meson/MesonFO.v,
setting `meson-prep-mode`); its first-order level is many-sorted already
(Elpi variables typed by Rocq).

**Where the provers call it.** The three tactics share one first-order
reification, `rq-rf` in
[meson/nanocheck/rocq-terms.elpi](../meson/nanocheck/rocq-terms.elpi) (each tactic
gives its terms, `rq-mk-term`); with several sorts it asks
elpi/types.elpi for the guards of the quantifiers (`ts-guard-all`,
`ts-guard-ex`). Apart from these guards, each prover calls the
preprocessor in one place:
(nano, nanoi and nanoi_kripke give it the facts of the user and the
hypotheses of the context whose type is a proposition, `prep-ctx-facts`)
- `meson`: `meson-prep` (meson/MesonFO.v), the slices of all the steps;
- `nano`: the section "the preprocessor" of meson/MesonNano.v: `nano-prep`
  (step 1 and the sorts of the goal) and `nano-prove-sorted` (step 2);
- `nanoi`: `solve` (step 1) and, for several sorts, `ni-fo` with
  [meson/nanocheck/nanoi-sorts.elpi](../meson/nanocheck/nanoi-sorts.elpi) and
  [meson/nanocheck/nanoi-sorts-rebuild.elpi](../meson/nanocheck/nanoi-sorts-rebuild.elpi);
- `nanoi_kripke`: `solve` (step 1) and the section "the preprocessor" of
  meson/MesonNanoIKripke.v (`kr-prove-sorted`, with nanoi-sorts.elpi).

The cleaning of this code, and what is left (helpers of prep/ that
the provers use), is in [meson/CLEANING.md](../meson/CLEANING.md).

**Step 1, monomorphisation** ([elpi/mono.elpi](elpi/mono.elpi),
`prep-mono`, `prep-mono-facts`). A fact `forall (T : Type) .., B` or
`forall (T : eqType) (x : T) .., B` (binders of its prefix are sorts or
are used in the types of the binders after them; other binders may come
first: `cat_take_drop : forall (n0 : nat) (T : Type) (s : seq T), ..`,
instance `fun n0 => cat_take_drop n0 nat`) is replaced by its
instances, the Rocq terms `(H t1 .. tk)`, at the types of the goal and of
the other facts, as Sledgehammer does (Blanchette, Böhme, Popescu,
Smallbone, "Encoding monomorphic and polymorphic types", LMCS 12(4),
2016, §7.1): the constants of the fact applied to their parameters
(`@cat ?T`, `@eq_op ?T`) and its binder types (`seq ?T`) are unified with
those of the goal and of the other facts that have the same head
(Sledgehammer's "mono-symbols"); a structure instance (`nat`'s eqType)
comes from Rocq's unification through the canonical structures; an
instance is kept if it typechecks. The symbols of the instances are used
again, at most 3 rounds (setting `prep-mono-rounds`, Sledgehammer's K)
and 200 instances (`prep-mono-max`, Sledgehammer's Δ); to change them for
a file: `Elpi Accumulate nano lp:{{ :before "prep-mono-rounds"
prep-mono-rounds 5 :- !. }}`. Sniper's `instantiate_state.v` does the
same for `Type`/`Set` parameters only, in one round. For nano, nanoi and
nanoi_kripke, a fact with parameters and no instance, and a type
parameter that is not at the head of a fact (or one in the goal under a
connective), are refused with a message naming the parameter; `meson`
keeps such a lemma as it is.

**Step 2, the higher-order parts** ([elpi/ho.elpi](elpi/ho.elpi),
`prep-problems`; Rocq lemmas in the profile). A Rocq goal
is not first order in four ways, each translated as in Sledgehammer
(Meng, Paulson, "Translating higher-order clauses to first-order
clauses", JAR 40(1), 2008; Blanchette et al. LMCS 2016, §7.1):
- Definitions of formulas (`prep-unfold`): `commutative addn`, `cancel
  rev rev`, `s1 =i s2`, `injective f`, `{subset s1 <= s2}`, at the head
  of the goal, of a fact or of a premise, or under a connective or a
  quantifier, are unfolded (Rocq's weak head reduction, kept only when it
  gives a product, a connective or an equality); `is_true b` is so read
  as `b = true`, and `x \in s` as `in_mem x (mem s) = true`; local
  definitions (`let`, as in `(b == 0 :> nat)`) are replaced by their
  values. Conversions: the kernel checks them.
- Variables of function type applied to arguments (`a x` with `a : pred
  T` bound in `has_seq1`, or a variable of the context also used
  unapplied, `has a s`): the explicit application `prep_app a x`
  (`prep_app f x := f x`, Meng and Paulson's hAPP), a function symbol
  of two arguments, so that `a` is a term of the sort `pred T`; the
  applications whose value is a proposition (`P x`, `P : T -> Prop`)
  stay atoms. A conversion (delta of `prep_app`).
- Booleans: `bool` is a sort and `is_true b` the atom `b = true` (Meng
  and Paulson's hBOOL), so the equality axioms of step 3 apply to the
  booleans; the helper facts relate the boolean symbols of the problem
  to the logical ones: `is_true true`, `~ is_true false`, `andP`, `orP`,
  `negP`, `implyP`, `eqP` at each eqType of an `==` of the problem, and
  `a = b <-> (is_true a <-> is_true b)` (lemmas `prep_true` ..
  `prep_bool_ext` of the mathcomp profile, no axiom; their statements,
  the types of the lemmas, are unfolded as the others). These are the
  table `prep-helper` of the profile (section "Hooks and profiles"): the
  core knows no boolean.
- Definitions of functions: for each constant of the goal and of the
  facts (applied to its parameters: `@rot T`, `@size T`, `addn`), its
  equations as facts, proved by `erefl` (Rocq checks the conversion):
  a definition gives `rot n s = drop n s ++ take n s`; a fixpoint gives
  one equation per constructor of its decreasing argument, its
  recursive calls read as the constant (`size (x :: s) = (size s).+1`,
  `size [::] = 0`, `0 + n = n`, `m.+1 + n = (m + n).+1`; aliases as
  `addn := nosimpl addn_rec` are followed). Only first-order
  right-hand sides are kept (no `match`, `fun`, `fix`); projections of
  structures (`eq_op`) give none. Isabelle's provers get the same
  equations as `_def` and `simps` facts. The equations of the goal and
  of the monomorphic facts are given to step 1 as monomorphic facts, so
  their symbols (`take`, `drop` from `rot`) suggest instances.

- Instances found by Rocq's unification (step `match`, part 6 of
  elpi/ho.elpi): step 1 matches symbols syntactically, so it misses a
  fact whose terms are those of the goal only up to conversion or
  canonical structures (`enum T` is a `filter` over `mem T`, convertible
  to `predT`; `associative add` for an `add` of a monoid law), and a
  parameter that is a value (`idm` of `mul1m`). This step finds them as
  ssreflect's tactics do (Gonthier, Tassi, "A language of patterns for
  subterm selection", ITP 2012): `exact` (the conclusion of the fact,
  its parameters and premises as holes, is unified with the goal under
  its binders, `coq.unify-eq`) and `rewrite` (a side of an equation
  fact is a pattern; each of its subterms with a constant at the head is
  unified with the terms of the problem with the same head, argument
  by argument: a keyed matching, the key not unfolded). An instance is proved by `@id S H` (Rocq checks the
  conversion). Each term of the instances is then written as the first
  term of the problem with the same head that is convertible to it, so
  that the prover sees one symbol per term. A fact with type parameters
  that this step instantiates is replaced by its instances. Bounds of
  step 1 (`prep-mono-rounds`, `prep-mono-max`).

- Functions written as lambdas (step `lift`, part 7 of elpi/ho.elpi): a
  lambda that mentions variables ys bound in its formula (`[in A]` in
  `cardU1`, `[predC A]`, `fun x y => leT y x` in `rev_sorted`) is not a
  first-order term; it is written `(fun ys => lambda) ys`, a closed head
  (a symbol) applied to ys: Sledgehammer's lambda-lifting (Meng and
  Paulson, JAR 40(1), 2008; Blanchette et al. LMCS 2016, §7.1), without
  a new constant.  A conversion (beta), checked by the kernel; the
  reader of the provers applies such a head without reducing it
  (`rq-app`, meson/nanocheck/rocq-terms.elpi).

Slices: as Sledgehammer runs a prover on several slices of the facts,
`prep-problems` gives two problems when step 2 adds facts: the facts and
their instances alone, then with the helper facts and the equations.
Every prover tries them in order (`prep-first-slice`): in the first
slice, a search that finds no proof (within the step budget
`nano-budget` or `rb-budget`) fails without error (`prep-soft`), and the
next slice is tried.
When no symbol of the problem has a definition or is boolean (as in
the first-order problems of TPTP), step 2 has nothing to add, and a
quick test skips its walks of the formulas (`ho-nothing-to-add`).

**Step 3, the type encoding** ([elpi/types.elpi](elpi/types.elpi),
prefix `ts-`; each prover gives its terms, `ts-mk-term`). In order:

1. *The sorts* (`ts-domains-of`): the types of the quantifiers and of the
   equalities, then the type of every argument of an atom that has a
   bound variable or a subterm of a sort already found (`size s` gives
   the sort `nat` as soon as `seq T` is a sort), until no sort is added.
   A sort may be a function type (`pred T`) and may be in any universe
   (`mem_pred T`): the table of the sorts is a match on the number of
   the sort, not a list of seq.v.
2. *The equality axioms* (`ts-eq-axioms`, for nano, nanoi and
   nanoi_kripke): reflexivity, `x = y -> x = z -> y = z` and the
   congruences, for the sorts whose equality occurs, and for the sorts
   of the values of the functions from these (the congruence of `leq` in
   `nat` gives an equality in `bool`, used in `leq m n = true`). They are
   Rocq lemmas with their proofs.
3. *The guards*. The goal is read in one domain, the sum `{i & S i}` of
   its sorts; a quantifier over a sort without element known is guarded
   by "of sort i", and the functions into such a sort have their typing
   axioms (premises proved by `erefl`): the guard encoding of Blanchette
   et al. (§4). A sort with an element known has no guard: its symbols
   read their arguments through a cast to the sort (`cast`, `relm`,
   `relm_agree` in [meson/MesonPrep.v](../meson/MesonPrep.v), for well-sorted formulas,
   `wsf`, computed). An element is known when it is in the context, a
   constant of the goal, a constructor without argument, or a function
   of the goal applied to elements of the sorts of its arguments
   (`ts-inhabit`, a fixpoint: the inference of nonempty sorts). This is
   the "lightweight" encoding of Blanchette et al. (§5) with the
   monotonicity of Claessen, Lillieström and Smallbone (CADE 2011):
   their inference looks for variables "naked" in positive equalities,
   and nano and nanoi do not build equality in (it is a predicate with
   its axioms), so it finds none and every sort is monotone; what is
   left to decide is the emptiness of a sort, which their models exclude
   and Rocq's types allow. nano, nanoi and nanoi_kripke use the same
   reading (`relm`); the proof of `relm_agree` has no axiom, so nanoi
   keeps no axiom. Only the sum needs an element (one of a sort, or the
   sort `unit` added); the sorts may be empty. Two symbols equal up to
   conversion are one symbol (an instance writes `in_mem (Equality.sort
   T)` where the goal writes `in_mem nat`).

The meaning of the encoded formulas (`xform`, `sholds`, `relm`, `Fw`,
`Pw`) is in [meson/MesonPrep.v](../meson/MesonPrep.v), shared by nano and nanoi: nanoi
does not load nano's checker.

## Hooks and profiles

`prep-problems` runs eight steps, in order (`prep-steps`,
[elpi/hooks.elpi](elpi/hooks.elpi)): `unfold`, `equations`, `mono`,
`facts`, `match`, `lift`, `apply`, `slices`.  After the last one, a fact still
with type parameters is an error (`prep-mono-check`), so that `match`
can instantiate what `mono` could not. They rewrite one problem, `prep-pb Goal
Facts`, each fact `prep-fact Origin Proof Statement` with its origin:
`given`, `instance` (of a fact with type parameters), `equation` (of a
definition), `helper` (a lemma of a profile). The first slice is the
`given` and `instance` facts, the second all of them.

The database `prep.hooks` ([theories/Prep.v](theories/Prep.v)), which the
tactics accumulate, holds the hooks; a profile is a Rocq file that adds
clauses to it, seen by the tactics at run time even when the profile is
required after them:

- `prep-helper Sym P` (step `facts`): when the symbol `Sym` (a global,
  or a constant applied to its parameters as step 1 reads symbols:
  `@eq_op E`; it may be a pattern) is in the problem, the proof `P` is a
  helper fact; its statement is the type of `P`. Helpers come in the
  order of the clauses, each proof once.
- `prep-keep C` (steps `unfold`, `equations`, `facts`): the constant
  `C` is never unfolded and gives no equation (the core keeps `not` and
  `iff`).
- `prep-hook S N` and `prep-hook-run N S P0 P`: after the step `S`, the
  hook `N` rewrites the problem `P0` into `P` (the hooks of a step run
  in the order of their declarations). Each statement must stay
  convertible to the type of its proof: Rocq checks it with the proof of
  the goal.

The mathcomp profile, [profiles/PrepMathcomp.v](profiles/PrepMathcomp.v),
is the lemmas `prep_true` .. `prep_bool_ext` and nine `prep-helper`
clauses (`==` at an eqType `E` gives `prep_eqP E` and, as a boolean,
`prep_bool_ext`). The tactics of meson/ export it. Without a profile,
a goal with booleans gets no helper fact.

`Prep Show.` prints, until the end of the current section or module,
the problem after each step of every call of the preprocessor (the hook
`show`); [meson/tests/PrepShow.v](../meson/tests/PrepShow.v) shows it on
an example.

## What Rocq checks, and what it does not

No step is trusted. The
instances are Rocq terms, typechecked by Rocq with the proof that uses
them. Step 2 changes the goal and the statements only up to conversion
(unfolding, `prep_app`; Rocq checks the conversion at `Qed`), and its
helper facts and equations are Rocq proofs: lemmas of the profile (no
axiom) and `erefl`. The hooks of a profile are not trusted either: a
fact they add or change is a proof term, and its statement must be
convertible to the type of that proof; Rocq checks both with the proof
of the goal. The type encoding is checked by the soundness
lemmas: for nano, `nanom_sound`; for nanoi, `nanois_sound`; for
nanoi_kripke, `nanoiks_sound` (all by `relm_agree`, with the
well-sortedness `wsf` of the encoded formula computed by `vm_compute`,
no axiom). The equality axioms and the typing axioms are Rocq proofs
(`eq_ind`, `f_equal`, `erefl`). `Print Assumptions` is the same as
without the preprocessor: `classic` for nano and nanoi_kripke, closed
for nanoi. Not checked: that the preprocessor finds the instances, the
sorts or the facts a proof needs (a miss is a failure, never a wrong
proof).

## Limits

- Monomorphisation is incomplete (Bobot, Paskevich, "Expressing
  polymorphic types in a many-sorted language", FroCoS 2011; Blanchette
  et al. §5.6): an instance at a type that no symbol of the problem
  suggests is not tried, nor one that needs more rounds than
  `prep-mono-rounds`; a type parameter under a connective is not
  instantiated.
- A closed term none of whose subterms is of a sort is a constant (its
  type is not made a sort): enough for the facts that only pass it
  along, not for the ones about its parts.
- No computation beyond the equations of the definitions: a goal that
  needs a step of evaluation of a symbol that is not in the problem
  (`behead (x :: s) = s` in `mem_belast`) is not proved.
- Long rewriting chains are beyond the step budget (`size_rcons`,
  `map_rcons`, `rev_rcons`: the equations of `rcons` and `size` are
  given, but the proof is too long a chain of rewrites); lambdas inside
  terms are not lifted (`fun` stays a constant term).
- An element known only through a function of the context that does
  not occur in the goal does not remove the guard of a sort.
- A symbol has a non-dependent type: an argument on which the types of
  the next ones depend (`idm` in `Monoid.Law.sort T idm mul x y`, the
  type of `mul` depending on `idm`) stays in the symbol, so a fact that
  still quantifies over it after the instantiation is not first order
  and is refused.

What was tried and dropped while building the preprocessor is in
[meson/TRIED.md](../meson/TRIED.md).

## Tests and results

Tests: [meson/tests/NanoMono.v](../meson/tests/NanoMono.v) (nano, meson),
[meson/tests/NanoHO.v](../meson/tests/NanoHO.v) (step 2, nano and nanoi),
[meson/tests/NanoTypes.v](../meson/tests/NanoTypes.v) (nano),
[meson/tests/NanoITypes.v](../meson/tests/NanoITypes.v) (nanoi, nanoi_kripke),
[meson/tests/NanoPrep.v](../meson/tests/NanoPrep.v) (the steps together: a polymorphic
fact used at two element types in one goal, by nano and by nanoi).

Development sets (the code was tuned on them, so these counts are not an
evaluation; frozen on 25 December 2026 before the work on the
preprocessor; step budget 20000, one process per lemma):
- [meson/tests/NanoDev.v](../meson/tests/NanoDev.v): 42 lemmas of mathcomp's seq.v and
  ssrnat.v, with the lemmas of their library proofs as polymorphic facts
  (`@cats1`); it measures the monomorphisation and step 2. Its file
  states the result of nano on each lemma (`Qed` or `Fail .. Abort`).
- [meson/tests/dev/PrepDev.v](../meson/tests/dev/PrepDev.v): 35 lemmas (29 of seq.v, 6
  of ssrnat.v), with monomorphic facts (`(@cats1 T)`); it measures the
  type encoding. `tests/dev/run.sh TACTIC BUDGET` compiles each lemma
  alone (nano: the budget counts the calls of close; nanoi and
  nanoi_kripke: the calls of close and of the T-string unification),
  and prints the number of atoms of the formula given to the prover and
  the number of nodes of the proof term.

| set | tactic | main (0cc883c0) | prep-mono2 | prep-types2 | merged |
|---|---|---|---|---|---|
| NanoDev.v (42) | nano | 8 | 33 | 32 | 37 |
| PrepDev.v (35) | nano | 7 | 26 | 34 | 34 |
| PrepDev.v (35) | nanoi | 5 | 5 | 7 | 5 of 30 run (stopped at 30 min) |
| PrepDev.v (35) | nanoi_kripke | 5 | 5 | 7 | 7 |

nanoi reads all 35 lemmas of PrepDev.v, but its search gives up on most
of them within the budget, where nano needs fewer than 20000 steps: the
limit is the intuitionistic search, not the encoding.

Evaluation set: [meson/tests/eval/Eval.v](../meson/tests/eval/Eval.v), 48 lemmas of
mathcomp boot (path.v, div.v, fintype.v, bigop.v) that the development
of nano, nanoi and prep has not used, chosen by a mechanical rule
(proofs that are one rewrite chain or one `exact:`; facts: the lemmas
named in the library proof, at the type parameters of the proof term),
written down and frozen before any run
([meson/tests/eval/README.md](../meson/tests/eval/README.md)).  `sh tests/eval/run.sh
TACTIC 20000 WORKDIR`, prover code of e8661a1f (one run each,
[meson/tests/eval/RESULTS.md](../meson/tests/eval/RESULTS.md)): nano 16 proved, 13
failed within the budget, 19 errors; nanoi 8, 17, 23; nanoi_kripke 8,
21, 19.  The errors: facts left polymorphic by the rule (5), terms not
first order (4), no instance for a parameter (4), one context without
an element, and internal errors of elpi/types.elpi on the monoid-law
lemmas of bigop.v (5 for nano and nanoi_kripke, 9 for nanoi).


# prep as a separate tool: design

Status: written on branch prep2 at 15f3a643 (the paths below are those
of that commit, before step M1 moved prep/ out of meson/); the steps
done are listed in README.md.
Every line count below is measured on that commit ("code" = lines that
are neither blank nor comments, counted with grep).

## 0. The idea in five lines

- prep is a directory of its own, `coq_tmp/prep/` (next to `meson/`,
  `radcan/`), with the logical name `Prep`, its own README, tutorial,
  page and Typst document.
- A generic **core**: one numbered pipeline that turns a Rocq goal with
  facts into first-order problems. It knows only Rocq's logic (`and`,
  `or`, `ex`, `eq`, `not`, `iff`, products) and nothing of any library.
- **Hooks**: every step ends with the same generic hook, empty by
  default; two steps also read a table (a data hook). The hooks live in
  one Rocq-Elpi database, `prep.hooks`.
- **Profiles**: a profile is a Rocq file that adds clauses to
  `prep.hooks` (and proves the lemmas they use). Loading a profile is
  `Require Import`. The first profile is `PrepMathcomp`.
- The provers (nano, nanoi, nanoi_kripke, meson) call the core through a
  small API and give it two things of their own: how to build one of
  their terms, and what to do with the sizes of a problem.

Checked with the rocq-meson92-evolve server (Rocq 9.2, rocq-elpi 3.7.0):
a clause added to a Db *after* a tactic that accumulates the Db is
declared is seen by that tactic at run time. So a profile can be
required after the provers are compiled and still be used by them.

## 1. The pipeline

Today the steps are spread over prep/ho.elpi (steps 1, 2, 4, 5, 6),
prep/mono.elpi (step 3), prep/types.elpi (steps 7 to 9) and the glue of
each prover (steps 7 to 9 are called from MesonNano.v and
nanocheck/nanoi-sorts.elpi, in two different orders). In the new
layout every step is one predicate of the core, called by one driver.

The problem that flows through steps 1 to 6:

```elpi
% A fact: where it comes from, its proof, its statement.
kind origin type.
type given, instance, equation, helper origin.
kind prep-fact type.
type prep-fact origin -> term -> term -> prep-fact.

% A problem: a goal (convertible to the goal given) and facts.
kind prep-pb type.
type prep-pb term -> list prep-fact -> prep-pb.
```

The origin replaces today's lists of booleans (`Keep`, `ho-select`,
`std.split-at`) that remember which facts go in which slice.

After each step S the driver runs the generic hook of S (section 2).

| # | step | input | output | what Rocq checks | hooks |
|---|---|---|---|---|---|
| 1 | unfold | goal, facts as given | goal and statements with the definitions of formulas unfolded and the `let`s replaced (`commutative addn`, `is_true b` read `b = true`) | the conversion of the new goal with the old one (kernel, at Qed) and of each new statement with the type of its proof | `prep-keep` (data: constants never unfolded; the core puts `not`, `iff`), `prep-after "unfold"` |
| 2 | equations I | the goal and the monomorphic facts | equations of the definitions of their symbols (`rot n s = drop n s ++ take n s`, `size (x :: s) = (size s).+1`), origin `equation` | each proof is `erefl`: the kernel checks the conversion | `prep-keep` (no equation either), `prep-after "equations"` |
| 3 | mono | facts with type parameters | their instances `H t1 .. tk` at the types of the problem, origin `instance` (Sledgehammer's procedure, K = 3 rounds, 200 instances) | the instances are Rocq terms: typechecked by Elpi and again by the kernel with the proof | settings `prep-mono-rounds`, `prep-mono-max`, `prep-after "mono"` |
| 4 | symbol facts | all facts after step 3 | equations of the new symbols (as step 2) and **helper facts** of the symbols of the problem (`andP` for `&&`, `eqP` at each eqType), origin `equation` / `helper` | equations: `erefl`; helpers: lemmas of the profile, closed by Qed, no axiom | `prep-helper` (data), `prep-keep`, `prep-after "facts"` |
| 5 | apply | all formulas | the applications of variables of function type written `prep_app f x` (Meng and Paulson's hAPP) | conversion (delta of `prep_app`) | `prep-after "apply"` |
| 6 | slices | the problem | one or two problems: the `given` and `instance` facts alone, then all | nothing (a choice of facts) | `prep-after "slices"` |
| 7 | sorts | one slice, the goal context | the sorts (types of the quantifiers, of the equalities, of the arguments that hold a bound variable), an element of each sort when one is known, the sorts that need guards | nothing directly: a wrong choice gives a formula that is not well sorted, and `wsf` (computed by `vm_compute`) fails; never a wrong proof | `prep-after "sorts"` |
| 8 | equality axioms | the sorts, the symbols | reflexivity, `x = y -> x = z -> y = z`, the congruences, as facts | each axiom is a Rocq proof (`eq_refl`, `eq_ind`, `f_equal`) | `prep-after "equality"` |
| 9 | reading | the slice, the sorts, the axioms | the prover's formula (guards on the sorts without element, typing axioms as premises), the symbol tables, the Rocq tables for the certificate | the conversion of the goal with the meaning (`xholds`, `sholds`) of the formula, `relm_agree` (proved, no axiom), `wsf` and the typing axioms (`erefl`) by `vm_compute` | none (a translation, no choice to make) |

Steps 1 to 6 work on Rocq terms only. Steps 7 to 9 run on each slice
when the prover asks for it (`prep-encode`, below); step 9 builds the
prover's own formulas.

Step 9 has no hook on purpose: its output is in the prover's types
(`form`, `ind`), which the hook database cannot mention (the database is
loaded before any prover), and it makes no choice a library could
change. A profile can still change its input with the hooks of steps 7
and 8.

## 2. The interface

### 2.1 What a prover calls (Elpi)

```elpi
% Steps 1-6.  Who prefixes the error messages ("nano:").
pred prep-problems i:string, i:term, i:list term, o:list prep-slice.
% A slice: a goal, the facts (proofs) and their statements.
type prep-slice term -> list term -> list term -> prep-slice.

% The prover P on each slice in order; in all but the last, prep-soft
% holds (a search that finds no proof then fails quietly).
pred prep-first-slice i:list prep-slice, i:(prep-slice -> prop).
pred prep-soft.

% Steps 7-9 on one slice, in the goal context Ctx.
pred prep-encode i:goal-ctx, i:prep-slice, o:prep-enc.
% plain: one sort D with an element D0 (no sum, no guard);
% sorted: the sorts, their table, the sum, its element, the guarded
% formula G, the formula F for the prover (G without the guards of the
% sorts with an element), the symbols, the proofs of the premises,
% the sorts with an element.
type prep-plain  term -> term -> term -> list term -> prep-enc.
type prep-sorted list term -> term -> term -> term -> int -> form -> form
                 -> list rsym -> list rsym -> list term -> list (pair int term) -> prep-enc.

% After the search: the Rocq tables and the many-sorted formula for the
% soundness lemma (today ts-xrs, ts-rtable-s, ts-arg-sorts, ts-out-sorts,
% ts-elements, gathered as nanoi-sorts.elpi's ts-tables does).
pred prep-tables i:prep-enc, i:list string, i:list string, o:prep-tables.

% Step 3 alone (meson, tag mono): Ms the facts left without instance.
pred prep-mono i:term, i:list term, o:list term, o:list term.

% The reader of step 9, also used alone by a prover on a plain slice.
pred prep-read i:term, i:rsyms, o:form, o:rsyms.
```

What the prover gives the core (in its own tactic, not in the database):

```elpi
% K applied to Ts is the term T of the prover; used both ways
% (today two predicates, ts-mk-term and rq-term-sym).
pred prep-term i:int, i:list ind, o:ind.      % and the inverse mode
% Called with the formula and the proof term (default: nothing;
% the evaluation prints the sizes).  Today ts-report.
pred prep-report i:form, i:term.
```

and the types `ind`, `form` with the constructors `top bot neg and or
imp iff all ex pa`, which nano-core.elpi and nanoi-core.elpi both
declare today.

A prover's glue then reads (nano, sketch):

```elpi
solve (goal Ctx _ Ty _ Args as G) GL :-
  std.map Args (a\ h\ a = trm h) Hs,
  prep-problems "nano:" Ty Hs Slices,
  prep-first-slice Slices (s\ prep-encode Ctx s E, nano-prove E G GL).
```

with one `nano-prove` clause per kind of `prep-enc`: the search, the
translation of the certificate and the soundness lemma, nothing else.

### 2.2 The hooks (Db `prep.hooks`)

```elpi
% Data hook, step 4: when the symbol Sym (a constant applied to its
% parameters, as step 3 sees symbols) is in the problem, the proof P is
% a helper fact.  Its statement is the type of P (not written twice).
pred prep-helper o:term, o:term.

% Data hook, steps 1, 2, 4: the constant C is never unfolded and gives
% no equation.  The core puts not and iff.
pred prep-keep o:constant.

% Generic hook, every step 1-8: the step S runs the hooks named N, in
% the order of their declarations; each one rewrites the problem.
pred prep-hook o:string, o:string.              % step, name
pred prep-hook-run i:string, i:prep-pb, o:prep-pb.   % name, in, out

% Settings (named clauses, changed with :before, as today).
pred prep-mono-rounds o:int.   % 3
pred prep-mono-max o:int.      % 200
```

Why a name between the step and the code: two profiles may both act
after the same step; the driver folds over all the names of the step,
so they compose. A single `prep-after S P0 P1` predicate would make
them alternatives, not a sequence.

The driver (sketch):

```elpi
pred prep-step i:string, i:prep-pb, o:prep-pb.
prep-run-step S P0 P :-
  prep-step S P0 P1,
  std.findall (prep-hook S _) Hs,              % ground strings only
  std.fold Hs P1 (h\ p\ q\ sigma N\ h = prep-hook S N, prep-hook-run N p q) P.
```

`findall` only collects ground names: it never copies a problem (Rocq
evars inside a problem would not be copied, prep/mono.elpi already
avoids findall for that reason).

The generic hook has a user from the start: the command `Prep Show`
(below, for the tutorial, the page and the tests) declares a hook at
every step that prints the problem.

### 2.3 Profiles

A profile is one Rocq file:

```coq
(* prep/profiles/PrepMathcomp.v *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype.
From Prep Require Import Prep.

Lemma prep_andb a b : is_true a /\ is_true b <-> is_true (a && b).
Proof. exact: rwP andP. Qed.
(* .. prep_true, prep_false, prep_orb, prep_negb, prep_implb,
   prep_eqP, prep_bool_ext, as in today's prep/Prep.v *)

Elpi Accumulate prep.hooks lp:{{
  prep-helper {{ true }}  {{ prep_true }}.
  prep-helper {{ false }} {{ prep_false }}.
  prep-helper {{ andb }}  {{ prep_andb }}.
  prep-helper {{ orb }}   {{ prep_orb }}.
  prep-helper {{ negb }}  {{ prep_negb }}.
  prep-helper {{ implb }} {{ prep_implb }}.
  prep-helper {{ bool }}  {{ prep_bool_ext }}.
  prep-helper (app [{{ @eq_op }}, E]) {{ @prep_eqP lp:E }}.
  prep-helper (app [{{ @eq_op }}, _]) {{ prep_bool_ext }}.
}}.
```

The last line keeps today's rule that `==` brings the extensionality of
the booleans (ho-subterms adds `bool` when it meets `eq_op`).

Loading: `From Prep Require Import PrepMathcomp.` The tactic files of
meson (MesonNano.v, MesonNanoI.v, MesonNanoIKripke.v) export it, so
nothing changes for their users; a user of the core without it gets no
helper facts.

### 2.4 The Rocq side

Core (`prep/theories/`):

- `Prep.v`: `prep_app` (today prep/Prep.v), the database `prep.hooks`
  (declarations of section 2.2), the command `Prep Show`.
- `PrepForm.v`: today's MesonPrep.v (xform, xholds, sholds, guardP,
  sbind, cast, relm, wsf, relm_agree; 275 lines) with the first-order
  terms `term` and `teval` it needs, taken out of MesonFTerm.v
  (MesonFTerm.v keeps what only meson's checkers use: `tenc`,
  `witness`, and imports PrepForm.v).

The core uses mathcomp's `seq` and `eqtype` as a programming library
(lists, `has`, `find`, `all2`), as MesonPrep.v does today. That is not a
profile matter: the profile is about the mathcomp notions that appear
in the *goals*.

Profile (`prep/profiles/`): `PrepMathcomp.v`, the 8 lemmas of today's
prep/Prep.v (all but `prep_app`) and the clauses above.

Soundness lemmas of the provers (`nanom_sound`, `nanois_sound`,
`nanoiks_sound`) stay in meson: they are about each checker.

## 3. From today's files to the new layout

Elpi files of the core (`prep/elpi/`), one per step group:

| new file | from today | what changes |
|---|---|---|
| `hooks.elpi` (loaded into the Db) | new; `ho-kept-const` (ho.elpi), settings (mono.elpi) | declarations of section 2.2, `prep-fact`, `prep-pb`, `prep-slice` |
| `base.elpi` | `prep-is-prop`, `prep-sort?`, `prep-beta`, `mono-npars` (mono.elpi); the **one symbol walk** | the three walks that collect symbols today (`mono-types`, 32 code lines; `ho-syms`, 9; `ho-subterms` with `ho-add`, 15) become one `prep-symbols`; the one **element finder** `prep-element` replaces five (`element` in MesonNano.v, 7; `rb-element`, 5; `ts-ctx-element`, 4; `ts-sorted-element`, 14; `ts-sort-element`, 8) |
| `unfold.elpi` (step 1) | `prep-unfold`, `prep-zeta`, `ho-unfold`, `ho-formula?` (ho.elpi) | `ho-kept-const` becomes the hook `prep-keep` |
| `mono.elpi` (step 3) | mono.elpi | its walk is `prep-symbols`; the error messages stay |
| `facts.elpi` (steps 2, 4) | equations (ho.elpi section 4); helpers (ho.elpi section 2) | the helper table moves to the profile; statements from `coq.typecheck` (today written twice: in Prep.v and by hand in ho.elpi, 48 code lines for section 2); the quick test `ho-nothing-to-add` asks the table (`prep-helper`) instead of naming `bool`, `true`, `false` |
| `apply.elpi` (step 5) | ho.elpi section 3 | none |
| `problems.elpi` (driver, step 6) | `prep-problems`, `prep-first-slice`, `prep-soft` (ho.elpi) | slices by origin; the hooks after each step |
| `sorts.elpi` (steps 7, 8) | types.elpi: sorts, equality axioms, monotone sorts, elements | none in the code; called by `prep-encode` |
| `read.elpi` (step 9, tables) | types.elpi: guards, typing axioms, `ts-erase`, `ts-xrs`, tables; nanocheck/rocq-terms.elpi; nanocheck/rocq-xform.elpi; nanocheck/nanoi-sorts.elpi (`ts-reify`, `ts-tables`, `ts-sorted-goal`); the readers `rf` (MesonNano.v) and `rb-rf` (nanocheck/nanoi-reify.elpi) | the two readers, 29 code lines each and the same but for one test, become one `prep-read`; `nano-solve` + the head of `nano-prove-sorted` (14 + 26 code lines) and `ts-reify` / `ts-tables` / `ts-sorted-goal` (39) become one `prep-encode` |

What leaves meson:

- prep/mono.elpi, prep/ho.elpi, prep/types.elpi, prep/Prep.v (moved and
  split as above);
- MesonPrep.v (moved: `PrepForm.v`);
- nanocheck/rocq-terms.elpi, rocq-xform.elpi, nanoi-sorts.elpi (merged
  into `read.elpi`);
- `rf`, `rt`, `rts`, `in-domain`, `element` (MesonNano.v), `rb-rf`,
  `rb-rts`, `rb-rterm`, `rb-in-domain`, `rb-element`
  (nanocheck/nanoi-reify.elpi): replaced by `prep-read`, `prep-element`.

What stays in meson: the searches, the certificate translations, the
soundness lemmas, nanoi's propositional route (`ni-rf`) and its rebuild
of first-order proofs (nanocheck/nanoi-sorts-rebuild.elpi: it is about
nanoi's proof terms, not about the problem).

How the tactics load the core: the core files are accumulated with
`Elpi Accumulate Db prep.hooks` and `Elpi Accumulate File`, as
MesonFO.v already does for prep/mono.elpi; they leave the three `cat`
rules of meson/Makefile. `read.elpi` comes after the prover's files,
because it builds the prover's formulas.

Size, as secondary information. Today, the preprocessor and the pieces
of the provers that do its work: prep/*.elpi 1416 lines (705 code),
prep/Prep.v 37, MesonPrep.v 275, nanocheck/rocq-terms.elpi,
rocq-xform.elpi, nanoi-sorts.elpi 245 (118 code), plus the duplicated
readers and glue counted above. The pieces that go because they are
duplicates (code lines; the sizes of the pieces are measured, the parts
marked "about" are my estimate of what goes): one of the two readers,
29; four of the five element finders, 31 of 38; symbol walks, about 40
of 56; hand-written helper statements, about 35 of 48; encoding glue,
79; slice bookkeeping, about 10. About 220 code lines, against the 823
code lines of prep/*.elpi and the three nanocheck files plus the glue
of the provers. New
pieces: the hook database and driver, and `Prep Show`, a few tens of
lines (not written, so not measured). The new layout is smaller; how
much will be measured when it is written.

## 4. The mathcomp profile

Today's mathcomp-specific pieces, and where they go:

| today | where | in the profile |
|---|---|---|
| `ho-bool-helpers` (`true`, `false`, `andb`, `orb`, `negb`, `implb`) and their lemmas `prep_true` .. `prep_implb` | ho.elpi section 2, prep/Prep.v | `prep-helper` clauses, step 4 |
| `ho-eqP`, `ho-eq-types`, the `eq_op` case of `ho-subterms`, lemma `prep_eqP` | ho.elpi section 2, prep/Prep.v | one `prep-helper` clause with a pattern (`@eq_op E`), step 4 |
| `ho-bool-ext`, lemma `prep_bool_ext` | ho.elpi section 2, prep/Prep.v | two `prep-helper` clauses (`bool`, `@eq_op _`), step 4 |
| `bool`, `true`, `false` named in the quick test `ho-inert` | ho.elpi | nothing: the test asks `prep-helper` |

Said plainly: today the mathcomp-specific code is all at step 4. The
other mathcomp-looking behaviours are generic Rocq and stay in the core:
`is_true b` read `b = true` (a definition of Rocq's prelude, unfolded by
step 1), aliases such as `addn := nosimpl addn_rec` (followed by weak
head reduction), structure instances such as `nat`'s eqType (found by
unification through canonical structures in step 3), `in_mem
(Equality.sort T)` against `in_mem nat` (symbols equal up to
conversion, step 9), dependent arguments such as `idm` of the monoid
laws (step 9). The design lets mathcomp parts act at other steps (the
generic hook of each step), but no such part is needed by today's
features, so none is written.

## 5. Documents, in order

1. **README** (`prep/README.md`): what prep does, the pipeline figure,
   the API (2.1), the hooks and how to write a profile (2.2, 2.3), what
   Rocq checks and what it does not (per step, table of section 1), the
   limits (today's list from meson/README.md), references (Meng and
   Paulson JAR 2008; Blanchette et al. LMCS 2016; Claessen, Lillieström
   and Smallbone CADE 2011; Bobot and Paskevich FroCoS 2011), tests and
   the results on the open set (naming the set). meson/README.md keeps a
   one-paragraph summary and a link; the top README gets an entry.
   Written with the first code step and updated with every later one.
2. **Tutorial** (`prep/tutorial/TUTORIAL.md` with compiled scripts
   `prep/tutorial/*.v` and `tutorial/check.sh`, as radcan's): one lesson
   per step, each a small goal run through `Prep Show` (the problem
   printed after each step), the printed output pasted in the text and
   checked by `check.sh` against the compiled output. Lessons: 0 the
   problem a first-order prover reads; 1 unfold; 2 and 4 equations and
   helpers; 3 monomorphisation; 5 explicit application; 6 slices; 7 to 9
   sorts, guards and the meaning in Rocq; 10 writing a profile (a
   two-clause profile for a toy library, used by nano in the same file).
3. **github.io page** (`thery.github.io/coq_tmp/prep/`, rules of
   ~/claudeExp/DEMO-PAGE-RULES.md): one column; the pipeline as a
   drawing; the steps as cards (2 columns, one on phones), each with a
   symbol, a title, two sentences and its example; one example picker
   (‹ Previous · Example X / Y: name ▾ · Next ›) over the tutorial's
   examples, the box showing the problem after each step. Live runs
   need Rocq, rocq-elpi and mathcomp in the browser; whether rocq-web
   loads rocq-elpi is not known yet and is checked first. If it does
   not, the answers are the recorded outputs of the tutorial's compiled
   scripts, and the page says so. Checked in headless Chrome, published
   to gh-pages in its own folder.
4. **Typst document** (`prep/doc/prep.typ`): for readers of a paper:
   the problem, the pipeline with the references step by step, what is
   checked (the statements of `relm_agree` and of the soundness lemmas),
   the hooks and the profile, the results on the open set with the set
   and the protocol named, the limits. Figures shared with the page
   (SVG).

## 6. Migration, risks and tests

### 6.1 The test protocol for every step

The open set is meson/tests/eval (48 lemmas of path.v, div.v,
fintype.v, bigop.v, frozen; `run.sh TACTIC BUDGET WORKDIR`). It is on
branch prep-eval (52bda4bf), not yet in prep2: it is brought in first.
Its RESULTS.md was measured on e8661a1f, before the merge, so the first
task is a **baseline** on the head the work starts from: the three
tactics at budget 20000, one process per lemma, pinned (one job per
physical core), `ulimit -v`, load checked below 10 before starting, no
time limit deciding anything. The baseline records per lemma: the
result, the steps (EVAL-START / EVAL-END, deterministic) and the sizes
(PREP-SIZE: atoms of the formula, nodes of the proof term).

The full nanoi run time is not in RESULTS.md (27.8 to 192 s per proved
lemma; the failures are not timed). It is timed once at the baseline;
if a run is over an hour, the user is asked before going on.

For each migration step:

- all of meson's tests (`make` in meson/: tests/*.v) compile;
- the open set, the three tactics: **the same result for each lemma**
  (not only the same count); for a step that should not change the
  problems (M1, M2, M4, M7), also the same steps and sizes per lemma;
- the development sets tests/NanoDev.v (42) and tests/dev/PrepDev.v
  (35), as before;
- for steps that change a walk over the formulas (M3, M5, M6): the one
  large problem of TRIED.md (ILTP AGT002+2 with nanoi: 32.8 s and 614 MB
  at prep2), same core, same pinning;
- a lemma lost, or a size or step count changed where none should: the
  step stops; the behaviour (or the speed-up) that the old route had is
  first moved into the general route, then measured again; a loss is
  never accepted silently, it goes to the user.

### 6.2 The steps, each committed with its test results and docs

| step | what | risk | how it is tested |
|---|---|---|---|
| M1 | move the files to `coq_tmp/prep/` (logical name `Prep`), meson loads them from there; no code change | load paths: the rocq-mcp server of the agents needs `-R ../prep Prep` (declared in meson/_RocqProject), checked with the server before anything else | same per lemma, same steps and sizes |
| M2 | Db `prep.hooks`, the driver with the generic hooks, `Prep Show`; helper table in `PrepMathcomp.v`, statements from typecheck | a helper whose computed statement differs from the hand-written one (e.g. `Equality.sort E` printed another way): the unfolded statements must be the same terms | same per lemma, same steps and sizes; `Prep Show` output of the tutorial examples compared with the old helper lists |
| M3 | one symbol walk for steps 2 to 4 | the three walks do not collect exactly the same symbols (`ho-subterms` takes inductives too, `mono-types` the binder types): a change of instances or helpers | first: the three old walks and the new one run side by side on every open-set and dev-set lemma, and the sets compared; then the per-lemma results; then AGT002+2 |
| M4 | facts with origins, slices by origin | none expected | same per lemma, steps, sizes |
| M5 | one reader `prep-read`, one element finder `prep-element` | `rb-rf` reads `A -> B` as an implication only when B is a proposition too, `rf` only checks A; `rb-element` accepts only the context, `element` also constants and constructors | same per lemma; the differences of the two readers are listed by a run of both on every goal of the sets before the switch |
| M6 | `prep-encode`: steps 7-9 in one place; nano, nanoi, nanoi_kripke glue reduced to search + certificate + lemma | the route rules differ today: nanoi goes to the sorted reading when the goal has an equality (its plain route has no equality axioms) or when no element is in the context; with one rule (plain = one sort with an element known, equality axioms in both routes) nanoi's plain route gets equality axioms and elements that are constants, and `rb-prove` must take the element from the encoding | the only step expected to change results: per-lemma table before/after for nanoi and nanoi_kripke; if a lemma is lost, nanoi keeps its rule as a prover-side choice between the two encodings (the core offers both) |
| M7 | Rocq side: `PrepForm.v` (from MesonPrep.v and part of MesonFTerm.v), profile file | the imports of meson's checkers change (MesonFTerm.v users) | `make` of meson; `Print Assumptions` of the tests unchanged (`classic` for nano and nanoi_kripke, none for nanoi) |

Then the documents of section 5, in order.

### 6.3 Other risks

- **Hooks and findall.** Hooks are looked up by ground names and ground
  symbols only, never by copying a problem with `findall` (Rocq evars).
- **Order of hooks.** Two profiles acting after the same step run in
  the order the files were required. The README says so; nothing in
  today's features depends on it.
- **A profile that is not loaded.** Without `PrepMathcomp`, goals with
  booleans lose their helper facts silently. The meson tactics export
  the profile, and `Prep Show` lists the profiles in use.
- **Universe and typing issues moved with the code** (the table of the
  sorts as a match, `rq-non-dependent`): moved unchanged in M1, so any
  difference shows at M1, where nothing should change.

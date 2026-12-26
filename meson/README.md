# meson: MESON-style tactics checked by reflection

Tactics in classical logic; the first two after the MESON procedure of
HOL Light (model elimination on the clausal form of the negated goal,
with iterative deepening), the third after nanoCoP:

- `meson` (level 1, [Meson.v](Meson.v)) proves propositional goals;
- `meson [lem1; ...; lemn]` (level 2, [MesonFO.v](MesonFO.v)) proves
  first-order goals from the given lemmas and the hypotheses, like HOL
  Light's `MESON[th1; th2]`.
- `nano` and `nano [h1; ...; hn]` ([MesonNano.v](MesonNano.v)) prove
  first-order goals with nanoCoP's non-clausal search, checked by the
  first-order checker of [FO-CHECK.md](FO-CHECK.md) (section "The tactic
  nano" below).

Built with Rocq 9.2.1, rocq-elpi 3.7.0 on Elpi 4.1.1 and mathcomp 2.6
(switch rocq92-tofix); the Elpi code is in Elpi 4 syntax
([PORT92-UNIFIED.md](PORT92-UNIFIED.md)).

The search is done in Elpi and produces a certificate; the certificate is
checked in Rocq by computation, so nothing in the search has to be
trusted. Level 2 reduces to level 1: it finds ground instances of the
lemmas, and level 1 proves the goal from them.

## What it does

- Propositional logic (both levels): the connectives of `Prop` are `/\`,
  `\/`, `->`, `~`, `<->`, `True`, `False`; inside `is_true` (a boolean
  used as a proposition) the boolean connectives `&&`, `||`, `==>`, `~~`,
  `true`, `false` are read too. Every other subterm is an opaque atom: a
  proposition (`P`, `a = b`, `forall x, P x`, ...) or a boolean (`b`,
  `x \in s`, `m < n`, `x == y`, ...); two atoms are the same when they are
  syntactically equal or convertible (tag `noconv`, below).
- First-order logic (level 2): the lemmas and hypotheses may be
  quantified; their variables are found by unification. Premises that
  are universals (or definitions that unfold to one) are Skolemized,
  definitions are unfolded, `reflect` views and boolean equations are
  read as equivalences, and equality is handled by equality axioms, then
  by Brand's method, when needed (Tags, below). `rw_meson [..]` first
  rewrites with the given equations (Usage, below).
- Classical logic. When all the atoms of the propositional step are
  decidable (booleans, `x = y` in an `eqType`, bounded or finite
  quantifiers over decidable bodies, connectives of those, and any `P`
  with a `MesonDec P` instance, [MesonDec.v](MesonDec.v)) the proof uses
  no axiom (`Print Assumptions` says `Closed under the global context`):
  the atoms are decided. Otherwise it uses the axiom
  `Classical_Prop.classic : forall P : Prop, P \/ ~ P` and nothing else
  (level 2 always uses it).
- Every proof is checked by computation in Rocq: the search is not
  trusted.

## Limits

- `meson` (level 1): no quantifier reasoning (a quantified formula is an
  atom), no equality reasoning, no unfolding of definitions.
- Booleans: `^^` and `==` between booleans are atoms (reading them would
  need connectives the checker does not have).
- Goals that need many clauses after distribution (negated equivalences
  nested deeply) can be slow: `meson_split` helps there (BENCH.md).
- `meson_split` always uses `classic` (it starts with `NNPP`), even when
  all the atoms are booleans.
- `meson [..]` (level 2): no existential under a universal in a
  hypothesis (`forall x, exists y, ..`: Skolemization would need choice);
  quantifiers elsewhere are atoms, except for the unfolding below.
  An existential section hypothesis (`Hypothesis H : exists x, p x`) is
  destructed and cleared, but meson then fails when a later hypothesis
  gets the name `H` again (even level 1: `clear H; intro H; meson` fails
  in such a section; not investigated, probably the naming of section
  variables in Rocq-Elpi). The failures of the bench are analysed in BENCH2.md (equality inside
  functions, facts not given, budget).

## imeson: intuitionistic, no axiom (level 1-int)

`imeson` ([IMeson.v](IMeson.v), `From Meson Require Import IMeson.`)
proves propositional goals in intuitionistic logic, with classical
reasoning on the decidable atoms, and never uses an axiom (it does not
even load `Classical_Prop`). An atom is decidable when Rocq finds an
instance of `MesonDec P` ([MesonDec.v](MesonDec.v)): booleans, `x = y`
in an `eqType`, `le` on `nat`, the connectives over decidable
propositions, `forall n, n < m -> P n`, `exists2 n, n < m & P n`, and
quantifiers over a `finType` with decidable bodies; users add instances
with `#[export] Instance`. Each decidable atom `P` gives the hypothesis
`P \/ ~ P`, proved by its instance (DESIGN-INT.md, choice (a)). The
reification and the search for these proofs are those of `meson`
([MesonReify.v](MesonReify.v)); `meson` uses them when all the atoms are
decidable (`meson_dec`).

The search (Elpi) builds a sequent proof in a multiple-conclusion LJ
(Dragalin's calculus, the target of the Schmitt-Kreitz conversion of
matrix proofs), checked by reflection by `MesonLJ.ljcheck`; the
soundness theorem, with no axiom:

```
Theorem imeson_sound env benv ds (W : all_dec [seq atom env benv k | k <- ds]) f p :
  ljcheck [seq dec_form k | k <- ds] [:: flat false f] p = true -> fsem env benv f.
```

The search is Dyckhoff's G4ip (contraction-free, invertible rules
first). A connection search (after nanoCoP-i) is the one of `imeson_conn`
below, checked by its own checker, so no conversion of connection proofs
to sequent proofs is needed. A
decidable atom is split only when the invertible rules are exhausted.
The tag `budget N` (default 5000; also `time N`, the tags of `meson`)
counts the non-invertible choices and the splits of disjunctions. Tests: [tests/Int.v](tests/Int.v) (classically valid only
formulas such as `A \/ ~ A` fail when `A` is not decidable).

### imeson_conn: the same goals through the connection checker

`imeson_conn` ([IMesonConn.v](IMesonConn.v),
`From Meson Require Import IMesonConn.`) has the same front end
(reification, decidable atoms) but checks a non-clausal intuitionistic
connection proof (nanoCoP-i) with `MesonIConn.icheck`. The decidable atoms
become one hypothesis, the conjunction of their `P \/ ~ P` (`dec_goal`).
Soundness, with no axiom, through finite Kripke models
([MesonIConn.v](MesonIConn.v)) and the constructive completeness of
intuitionistic propositional logic for them ([IPCFmp.v](IPCFmp.v)):

```
Theorem iconn_sound env benv ds (W : all_dec [seq atom env benv k | k <- ds]) f t :
  icheck (dec_goal ds f) t = true -> fsem env benv f.
```

The search, in Elpi in the same file and not trusted, is a small
nanoCoP-i: iterative deepening on the number of connections along a
branch, prefix variables as Elpi variables bound by prefix unification
(those still free at the end are set to the empty string), regularity,
and restricted backtracking (a literal once proved is not proved again
another way) up to depth 8 before the complete search. Any other
search can be plugged in: it only has to produce an `icert` (the format
is described at the top of IMesonConn.v). The tag `budget N` counts the
connection steps and the deepening steps. On the ILTP propositional
problems (3 s each) it proves 31 of the 128 Theorems, against 72 or 73
for `imeson` in the same runs (BENCH-INT.md, PORT92-UNIFIED.md): the
checker is in place, the search is weak. nanoi (`nano/`), the faithful
port of nanoCoP-i, is not plugged in. Tests:
[tests/IntConn.v](tests/IntConn.v) (tests/Int.v with `imeson_conn`).

## Usage

```
From Meson Require Import Meson.

Lemma peirce (p q : Prop) : ((p -> q) -> p) -> p.
Proof. by meson. Qed.

Lemma ex (x : nat) (s1 s2 : seq nat) :
  (x \in s1 -> x \in s2) -> ~ x \in s2 -> ~ x \in s1.
Proof. meson. Qed.   (* no axiom: the atoms are booleans *)

Lemma contraNN (c b : bool) : (c -> b) -> ~~ b -> ~~ c.
Proof. meson. Qed.   (* no axiom *)
```

`meson` first does `intros`, then uses the goal and all the hypotheses
whose type is in `Prop`. When no proof is found it fails with
`meson: no proof found up to depth 100` (100 is the bound on the number of
subgoals in the iterative deepening), or with `meson: search budget
exhausted, budget N` (tag `budget N`, below).

`meson_split n` first splits the disjunctions of the hypotheses by case
analysis, as HOL Light's SPLIT_TAC does before MESON: it refutes the goal
(`NNPP`), puts the hypotheses in negation normal form at the top
(conjunctions split, implications and negated conjunctions turned into
disjunctions with the lemmas of `Classical_Prop`), splits the first
disjunction, at most `n` times along a branch, and calls `meson` on each
case. `meson_split` is `meson_split 2`: the best total time on Pelletier
and Metis with small proof terms (table `meson_split` of
[BENCH.md](BENCH.md#meson_split)); HOL Light's `meson_split_limit` is 8.
These are ordinary proof steps: the checker is the same.

```
From Meson Require Import MesonFO.

Lemma t3 (m n p : nat) : m <= n -> n <= p -> m <= p.
Proof. meson [leq_trans]. Qed.

Lemma t6 (T : Type) (P Q : T -> Prop) :
  (exists x, P x) -> (forall x, P x -> Q x) -> exists x, Q x.
Proof. meson []. Qed.
```

`meson [lem1; ...; lemn]` proves the goal from the lemmas (any terms) and
the hypotheses in `Prop`. A lemma or hypothesis is read as
`forall x1 .. xn, A1 -> .. -> Am -> B` (variables and premises in any
order), with propositional structure over atoms that may contain the
variables; a premise `exists z, C z` gives a variable z. The goal is first
introduced (`intros`); existential hypotheses at the top are eliminated
(`destruct`); an existential goal `exists x, P x` is refuted (`NNPP`),
giving the hypothesis `~ exists x, P x`, that is `forall x, ~ P x`. A
premise that is a universal, or an atom that unfolds to one (tag
`nounfold` below: `{in D &, P}`, `A =i B`, `transitive R`), is handled
by Skolemization (Design, below). Equality is an atom in the first
search; when it fails, a second search uses the equality axioms; then
come the searches with the other readings (boolean equations read as
equivalences, a goal `b1 = b2` between booleans read as `b1 <-> b2`),
and last one with Brand's method (tag `noeq`, below; Design,
Equality). More examples, one per mechanism, are in
`bench/FOExamples.v`.

`rw_meson [lem1; ...; lemn]` is HOL Light's `REWRITE` then `MESON` (it takes
the tags of `meson [..]`, given to each call of meson). It
first tries `meson [lem1; ...; lemn]` on the goal as it is, by default
without the preprocessor (tag `prep`, below), so that it
proves all that `meson noprep [..]` proves. If this fails, the
given lemmas whose conclusion, after their variables and premises (and
unfolding), is an equation `a = b` rewrite the goal from left to right,
in at most 5 rounds of one `rewrite` per equation, stopping when a round
changes nothing; equations whose right side is the left side with its
variables permuted (`addnC`) are not used, and neither are those whose
left side is a variable. Then `meson [lem1; ...; lemn]` (all the lemmas)
proves the goal and the side goals of conditional equations. Only the goal is
rewritten, not the hypotheses. Examples in `bench/RwMeson.v`. On the
boot scan's failures of the classes equation (304) and bool (324),
with the lemmas of the proof and 5 s, it proves 94 and 141 where
`meson` proves 47 and 114 (bench/BOOSTFIX.md).

Build with `make` (it uses `rocq makefile` and `_RocqProject`).

## Tags

The generic mechanisms and the two bounds are set for one call by tags,
written after `meson` and before the lemma list (read by `read-tags` in
[MesonReify.v](MesonReify.v): each tag is one fact, assumed for the
call; a tag given twice, the last one counts), as CoqHammer's `sauto` takes `unfold: c1 .. cn`:

| tag | effect | default |
|---|---|---|
| `nounfold` | no constant unfolded | every constant may be unfolded |
| `unfold c1 .. cn` | only the constants c1 .. cn unfolded | |
| `noviews` | `reflect P b` not read as `P <-> b` | views on |
| `noconv` | atoms compared up to α (syntactic comparison) | Rocq's unification |
| `noeq` | no search with equality (Brand's method, equality axioms) | searches with equality, when `=` occurs |
| `prep M` | in `meson [..]`, when the preprocessor is called ([MESON-PREP.md](MESON-PREP.md)): `never`; `fallback`: at each call, only if the problem as given fails; `first`: at each call, before the first search; `last`: as `fallback` in the last attempt of a tactic, as `never` in an earlier one (the first attempt of `rw_meson`, tag `early`) | `last` |
| `noprep` | `prep never`: the problem as given only | |
| `early` | the call is an early attempt of a tactic (set by `rw_meson` on its first attempt) | the last attempt |
| `budget N` | N inference steps | 5000 |
| `size N` | atoms of more than N nodes not refuted | 2000 |
| `time N` | the searches fail after N seconds (Rocq's `timeout` can be lost, bench/BOOSTFIX.md) | no limit |

For example `meson nounfold noconv [lem1; lem2].`, `meson budget 10 size
500 []`, `rw_meson prep fallback [addn0; muln1]` or, at level 1, `meson
budget 100.` (level 1 uses only `noconv`
and `budget`). There is no global option. None of these is trusted:
they only change what the search sees, and Rocq checks the result. No
constant of a library is named in the code. Turning the mechanisms off is
for measuring each one alone (`bench/configs2.txt`; the measurements of
BENCH2.md were made with the global options `Meson Unfold`, `Meson
Views`, `Meson Conversion`, `Meson Budget`, `Meson Term Size` and `Meson
Equality` that the tags replaced).

- **Unfolding** (tags `nounfold`, `unfold c1 .. cn`; by default every
  transparent constant may be unfolded). An atom whose head is such a constant and whose δ-head
  unfolding (then β-normalized) is a product is read as this product:
  `injective f`, `cancel f g`, `{subset A <= B}`, `{in D, P}`,
  `involutive f` through `cancel`. With `unfold c1 .. cn` the unfolding
  stops at the first constant not listed. It is used in two places:
  - a hypothesis or lemma whose conclusion (after its variables and
    premises) is such an atom gets a second reading with the conclusion
    unfolded, repeatedly: `can_inj : cancel f g -> injective f` is also
    `forall .. x1 x2, cancel f g -> f x1 = f x2 -> x1 = x2`. The proof
    of the second reading is the same term; Rocq checks the conversion
    when the instance is type-checked. An atom in a premise that unfolds
    to a universal gets a definition (Universals in premises, below);
    other atoms (under connectives) are not unfolded;
  - a goal that is such an atom is unfolded (a cast, checked by Rocq) and
    introduced, repeatedly.

  This is the δ-expansion that `intro` and `firstorder` do on the goal,
  made a parameter. CoqHammer's `sauto` has the same kind of parameter
  (`unfold: c1 .. cn`, "try unfolding the listed definitions", default
  none, `iff` and `not` always unfolded; https://coqhammer.github.io);
  HOL Light's MESON gets the effect when the definitions are given as
  theorems (`MESON[injective]`). Every constant is allowed by default here
  because a reading is added, never substituted: the atom stays available.
  Example (`bench/FOExamples.v`, u1 to u4): `involutive f -> f (f x) = x`
  is proved by `meson []` and by `meson unfold involutive cancel []`, not
  by `meson nounfold []` nor by `meson unfold cancel []`.
- **Conversion** (tag `noconv`; on by default): how atoms are
  compared. With `noconv`: up to α in level 1, first-order unification in
  level 2 (with curried applications: `?f x` unifies with `rot n x`,
  `?f := rot n`). By default, when this fails, Rocq's unification
  (`coq.unify-eq`: conversion, canonical structures): in level 1, two
  convertible atoms get the same number in the environment (the kernel
  checks the conversion when the proof is type-checked); in the level-2
  search, only when one of the two atoms is ground (Rocq's unification of
  two open atoms ran for more than 20 min on one problem of the bench, and
  `timeout` did not stop it). Matching with Rocq's unification has no
  other bound. A match is kept only when it leaves both atoms ground: Rocq
  may leave unknowns of its own in the atom (for `canLR`, the domain `?T`
  of `fun _ : ?T => t`), and Rocq-Elpi gives an unknown whose context was
  extended, `?e@{x := u}`, to Elpi as a unification variable applied to
  the term `u`. That is outside the pattern fragment that Elpi's
  unification handles, and Elpi does not fail then: it stops with an
  error ("Unification problem outside the pattern fragment"), which `try`
  does not catch (without this check, meson stops so on
  `perm.cast_perm_sym` and `morphism.mem_morphpre` of the 333 problems).
  With it, the atoms of the search never hold such unknowns, and the open
  atom given to Rocq holds only the variables of the clauses. A match that
  would leave an unknown counts as no match. Examples e1 to e3 in
  `bench/FOExamples.v`: e2 and e3 are proved, e1 needs the symmetry of `=`
  (the equality axioms). We have not proved that no call to Rocq's
  unification can still give such a term back: none did on the two
  benches. Conversion is on by default from the bench (BENCH2.md: 67
  more problems, none lost, same mean time). Example (c1 to c4): `e1 = e2`
  for `e1 e2 : x = y` on `nat` from `eq_irrelevance` (stated on an
  `eqType`: `T := nat_eqType` is found by canonical structures), and
  `injective (f \o g)` (`(f \o g) x` is `f (g x)` by conversion only) are
  proved by default, not with `noconv`.
- **Views** (tag `noviews`; on by default): a hypothesis or lemma whose
  conclusion is `reflect P b` (the inductive type
  `Corelib.Init.Datatypes.reflect`) gets a second reading with the
  conclusion `P <-> is_true b`; its proof is `meson_view _ _ (lem ..)`
  (`meson_view : reflect P b -> (P <-> is_true b)`, proved in
  [MesonFO.v](MesonFO.v)). Readings combine:
  `Equality.axiom e` unfolds to `forall x y, reflect (x = y) (e x y)`,
  then is read as an equivalence. Example (v1, v2): `x == y -> x = y`
  from `eqP` is proved by `meson [@eqP]`, not by `meson noviews [@eqP]`.
- **Budget** (tag `budget N`, default 5000): the number of inference steps of
  one search (each attempt to close a literal by reduction or extension,
  each candidate clause tried, each call to Rocq's unification, each
  tableau whose instances are checked), in `meson` and in `meson [..]`.
  Past it the search stops and the tactic fails with `meson: search
  budget exhausted, budget N`. So meson stops by itself, whatever the goal; the
  result does not depend on the speed of the machine. On the bench, 5000
  steps take at most about 2.5 s (`fintype.lshift_subproof`,
  `monoid.commgg`). Example (b1): the transitivity chain t7 fails with
  `meson budget 10 []`.

  Rocq's `timeout` is not a bound for meson: we saw `timeout 5` fail to
  stop it for minutes (bench, `monoid.commgg`, `fintype.lshift_subproof`).
  `timeout` raises an exception from a signal handler, and Rocq's
  unifier catches every exception in its canonical structure lookup
  (`pretyping/evarconv.ml`, `with _ -> Inr false`): when the signal comes
  there, the timeout is lost and the search goes on (our reading of the
  code, from a stack of the looping process). The budget is the
  bound; `timeout` is only a safety net.
- **Term size** (tag `size N`, default 2000): in the first-order search, a
  literal whose atom has more nodes (after unification) is not refuted.
  The budget bounds the number of steps, this bounds the cost of one step:
  unification can make terms grow exponentially. On `eqtype.compareP`
  (from `sumboolP : reflect Q decQ` with `Q : Prop` a variable), without
  this bound each depth of the iterative deepening doubles the time (13 s
  at depth 22); with it, the attempt fails in 1.7 s. A slow failure of
  Rocq's unification (more than 5 ms) is also remembered for the rest of
  the search (the same problem comes back at each depth:
  `finset.bigcup_disjoint`, 5 s to 0.9 s); fast ones are not: looking one
  up costs about 1 ms in Elpi. Example (s1): t7 fails with `meson size 5
  []`.
- **Equality** (tag `noeq`; on by default): equality reasoning as in
  HOL Light's MESON (`create_equality_axioms` in meson.ml): when `=`
  occurs in the statements, reflexivity `x = x`, the axiom `x = y -> x =
  z -> y = z` (symmetry and transitivity in one clause) and congruence
  axioms for the symbols that occur are added as ordinary lemmas, with
  their proof terms (`eq_refl`, `eq_ind`, `f_equal`), so the checker and
  `meson_sound` are unchanged. A congruence axiom is for one argument
  position of a symbol (constant, constructor, inductive type or variable
  of the context, with the number of arguments it has in the atoms):
  `forall a1 .. an y, aj = y -> f a1 .. an = f a1 .. y .. an`, or `.. ->
  P a1 .. an -> P a1 .. y .. an` for a predicate (`is_true` included);
  positions whose type is a sort or a proposition, and axioms that Rocq
  does not type-check (dependent positions), are left out. They are added
  only in a second search, when the first one, without them, fails, and
  only when `=` occurs: with them from the start, their clauses (the atom
  `x = y` matches every equation) use up the budget on problems solved
  without them (15 lost on the 392). The second search loses nothing,
  gains 30 on the 392 and 5 on the 333, and doubles the time of the
  failures where `=` occurs (BENCH2.md, Equality). Examples e1 (not
  proved by `meson noeq [@canLR]`), q1, q2.

  Since the boot scan (bench/BOOSTFIX.md), a search with Brand's
  modification method (Brand 1975; Harrison's Handbook, section 4.8,
  eqelim.ml) is the last one, after those with the equality axioms. The goal is
  refuted (`NNPP`); in every statement, an argument s inside an atom (not
  a side of an equation) whose type is the type of an equation is
  replaced by a new variable w with the premise `s = w` (E-modification,
  proof by `eq_ind`; only where the type of the context does not depend
  on s, so that the proof is well typed by construction); a conclusion
  `s = t` gives the two statements `t = w -> s = w` and `s = w -> t = w`
  (S- and T-modifications, proofs by `eq_trans` and `eq_sym`). Then
  reflexivity is the only axiom needed, with transitivity only when an
  equation is left in a positive position that is not a conclusion: no
  congruence axiom. The checker is unchanged. On the boot scan's
  equation class it proves 30 of 211 where the equality axioms prove 9.
  It comes last: its failures are the slowest (1.7 s on average, against
  1.4 s with the equality axioms and 0.7 s without equality), and, tried
  before the equality axioms, it doubled the time of BENCH2
  (bench/BOOSTFIX.md); the equality axioms prove associativity-commutativity problems (`addnCAC`,
  `minnCA`) that Brand's method does not prove within the budget. Examples `t_canLR_in`,
  `t_inj` in `bench/BootFixes.v`.

`Print Assumptions` on these examples shows `Classical_Prop.classic` only.

## The tactic nano (non-clausal first-order proofs)

A third tactic, `nano` ([MesonNano.v](MesonNano.v)), runs nano (Otten's
nanoCoP 2.0 in λProlog, [nano/](nano/)) on a
first-order goal and checks its proof with the first-order checker
`fcheck` ([MesonFCheck.v](MesonFCheck.v), design and status in
[FO-CHECK.md](FO-CHECK.md)):

```
Lemma drinker (T : Type) (t0 : T) (P : T -> Prop) : exists y, forall x, P y -> P x.
Proof. nano. Qed.

Lemma p48 (T : Type) (a b c d : T) :
  (a = b \/ c = d) /\ (a = c \/ b = d) -> a = d \/ b = c.
Proof. nano. Qed.
```

- Goals: `forall`/`exists` over one or several types (the sorts),
  `/\`, `\/`, `->`, `~`,
  `<->`, `True`, `False`; an atom (a term of a sort) is a head applied
  to arguments: those of a sort are terms, at any position (a bound
  variable, or a term of the same form), the head and the others must not
  contain bound variables (`R x 3` is the predicate `fun y => R y 3`
  applied to `x`).  The
  facts `nano [h1; ..; hn]` are added as premises (an application is
  written in parentheses).
- Variables over a sort (`forall P Q : Prop`, `forall T : Type`) at the
  head of the goal are introduced first (mathcomp's `contra_not`).
- Facts with type parameters (`forall T : Type, ..`, `forall (T :
  eqType) (x : T), ..`) are replaced by their instances, and goals over
  several types are read in the sum of the types: see [The preprocessor
  (prep/)](#the-preprocessor-prep) below. Facts are given with `@`
  (`nano [@catA; @cats0]`), as for `meson`, or as functions (`nano [(fun
  (A : Type) (l : seq A) => revK l)]`). Over several types,
  `nanom_sound` gives the goal from a certificate of the encoded formula
  when that formula is well sorted (`wsf`, computed with the certificate
  check; `relm_agree`). On the 6 goals over several types of
  tests/Nano.v, against the guards on every sort (main, 25 December):
  literals given to nano 6, 6, 15, 26 become 4, 2, 9, 12 and certificate
  nodes 8, 7, 17, 13 become 5, 3, 11, 8; the 2 goals with no element
  known are unchanged (5 and 34 literals). Two goals of
  [tests/NanoTypes.v](tests/NanoTypes.v) that the old reading did not
  prove are proved: an existential over a sort with an element of the
  context but not of the goal, and a sort met only as the type of an
  inner term (`h (g x)`). Tests: [tests/NanoMono.v](tests/NanoMono.v)
  (nano and `meson`), [tests/NanoTypes.v](tests/NanoTypes.v),
  [tests/NanoPrep.v](tests/NanoPrep.v).
- The element `d0`: a variable of the context or of the section, a
  constant of the goal, or a constructor without argument (`O`, `true`,
  `nil`).  When none is known, the many-sorted reading is used, where a
  sort may be empty (the sort `unit` gives `d0`).
- Equality: when the goal or the facts have `x = y` on a sort, the tactic
  adds the equality axioms, as `meson` does (HOL Light's
  `create_equality_axioms`): reflexivity, `x = y -> x = z -> y = z` and
  the congruence of every function and predicate symbol in each
  argument, Rocq lemmas with their proofs (Pelletier 48, 51, 52, 54, 56,
  58, 61 with no fact given; 49 and 53: no proof within 10^7 extension
  steps, p48 needs 105,908).  The
  types of the equalities are sorts.
- What Rocq checks: the goal is converted to `xholds d0 F P [::] g`
  (several types: `sholds`) (`g`
  the reified formula, `F`, `P` the tables of the symbols), `fcheck` of
  nano's certificate by `vm_compute`, and the proofs of `nanof_sound`
  (`nanom_sound`, `relm_agree`) and
  `fcheck_sound`.  Axiom: `Classical_Prop.classic`.  The reification,
  nano's search and the translation of its certificate
  (`nanocheck/tofcheck.elpi`) are not trusted.  Every step of nano's
  certificate has its own `fcheck` rule: extensions, reductions, lemmata
  (`FLem`, a reference to the literal closed before, not a copy of its
  proof) and nanoCoP's step into a one-clause matrix (covered by `isibs`,
  and by `FBetaOne` when the matrix is not a whole child of a beta node).
- Ground terms are shared: a certificate comes with a table whose entries
  are Skolem terms and applications of a function symbol to earlier
  entries, and the checker compares terms by their index in the table.
  A term built as `x(k+1) = f(x_k, x_k)` has 2^k nodes as a tree but k
  entries, so neither the translation nor the check walks the tree.
- `make` puts nano's files, the translation and the Rocq-Elpi code
  shared by the three tactics (`nanocheck/rocq-terms.elpi`,
  `nanocheck/rocq-xform.elpi`) and
  the preprocessor (`prep/mono.elpi`, also loaded by `meson`, and
  `prep/types.elpi`) in one Elpi file
  (`nanocheck/nano_rocq.elpi`, NANO: the directory of nano, default
  [nano/](nano/) of this tree).  The tactics load these generated files
  with `From Meson.nanocheck Extra Dependency "nano_rocq.elpi"`: rocqdep
  finds the file only if its name has no directory part and is a Rocq
  identifier (no `-`), so written this way the file is a dependency of
  the .vo, and `make` rebuilds the tactic (and its tests) when a source
  of the Elpi file changes.
- Tests: [tests/Nano.v](tests/Nano.v), Pelletier's problems 1-46
  [tests/NanoPelletier.v](tests/NanoPelletier.v) (generated by
  `nanocheck/pelletier.elpi`; 45 proved, p38 stated without proof: nano
  finds none); certificates: [tests/FCheck.v](tests/FCheck.v),
  `nanocheck/test.sh` (Pelletier 1-46 and the three problems of
  `nanocheck/gaps.elpi` that use the lemma and one-clause steps), `make
  tptp-check`: Rocq accepts the certificates of the 140 problems nano
  proves in a 600-problem FOF sample
  ([nanocheck/tptp-check.txt](nanocheck/tptp-check.txt), FO-CHECK.md).

## The tactic nanoi (intuitionistic non-clausal proofs)

`nanoi` ([MesonNanoI.v](MesonNanoI.v)) runs nanoi (Otten's nanoCoP-i
2.0 in λProlog, `nano/nanoi.elpi`) on an intuitionistic goal and gives
a Rocq proof of it, with no axiom, propositional or first order.

```
Lemma i05 (p q r : Prop) : ((p \/ q) -> r) <-> ((p -> r) /\ (q -> r)).
Proof. nanoi. Qed.

Lemma facts (p q r : Prop) (h1 : p -> q) (h2 : q -> r) : p -> r.
Proof. nanoi [h1; h2]. Qed.

Lemma f02 (T : Type) (t : T) (p : T -> Prop) (h : T -> T) :
  (forall x, p x) -> exists y, p (h y).
Proof. nanoi. Qed.
```

- Goals: `/\`, `\/`, `->`, `~`, `<->`, `True`, `False`, and for first
  order `forall x : D` and `exists x : D` over one inhabited type `D` (an
  element of `D` in the context) or over several types (below), atoms `p t1 .. tn` with terms built
  from variables of type `D` and functions `D -> .. -> D` (as nano). Facts
  `nanoi [h1; ..; hn]` are added as premises. No excluded middle:
  `p \/ ~ p` is refused. `nanoi stage "S"` runs one stage of nanoi's
  schedule (1 to 12) instead of the bounded search.
- The search is bounded (path limit 12, as `nano/testi.sh`): on a
  formula that is not intuitionistically valid the tactic fails.
- Propositional goals: the goal is converted to `fsem env [::] f` (`f`
  the reified formula, `env` its atoms), `icheckp (flat false f) rs t` of
  the translated certificate `t` (`rs`: the positions of its `IBetaS`
  nodes, where the path of the model takes the second child) is checked
  by `vm_compute`, and `nanoi_propp_sound` (`icheckp_sound` in
  MesonIConn.v: `f` is forced in
  every finite Kripke model; `fmp_complete` in IPCFmp.v: then `f` is
  provable in a cut-free sequent calculus, so true in Prop) closes it.
- First-order goals: `nanocheck/nanoi-rebuild.elpi` turns nanoi's
  certificate into a Rocq proof term of the goal itself (an
  intuitionistic sequent search whose quantifier instances are only the
  terms of the certificate and which keeps only the subformulas whose
  literals the certificate uses); the kernel checks the term at `Qed`.
  A reflective first-order checker needs the axiom `classic` in its
  soundness proof (FO-CHECK.md, section 3), hence this route.
- Facts with type parameters, several types (sorts), or one type without
  an element in the context: the preprocessor (see [The preprocessor
  (prep/)](#the-preprocessor-prep) below), as for nano, then the guarded
  formula is stated again over fresh variables (`forall (e : D) (q0 : D
  -> Prop) .. (f0 : D -> D) .., F`, D the sum), proved by the one-type
  route above (proof term rebuilt from nanoi's certificate,
  `nanocheck/nanoi-sorts-rebuild.elpi`), applied to the symbols of the
  goal read in the sum through the casts to the sorts with an element
  known, and `nanois_sound` (`relm_agree`, the formula well sorted,
  `wsf`, by `vm_compute`) gives the goal. The kernel checks the whole
  term, no axiom. `nanoi_kripke` uses the same reading with `ficheck`
  (`nanoiks_sound`). Equality: the equality axioms of the
  preprocessor, as for nano. Tests:
  [tests/NanoITypes.v](tests/NanoITypes.v) (16 proved, 3 goals refused by
  both tactics: false on an empty type, or classical), [tests/NanoPrep.v](tests/NanoPrep.v).
- What Rocq checks: for propositional goals the certificate and the
  soundness lemma; for first-order goals the whole proof term. No axiom:
  `Print Assumptions` is closed. Not trusted (and not needed for
  soundness): the reification, nanoi's search, the translation
  (`nano/toicheck.elpi`) and the rebuild. If one of them is wrong the
  tactic fails, it cannot prove a false goal.
- `make` puts nanoi's files, the translation, the reification
  (`nanocheck/nanoi-reify.elpi`), the rebuild and
  `nanocheck/rocq-terms.elpi` in one Elpi file
  (`nanocheck/nanoi_rocq.elpi`).
- Tests: [tests/NanoI.v](tests/NanoI.v), [tests/NanoIFO.v](tests/NanoIFO.v),
  and the 46 problems of `nano/problems-i.elpi`
  [tests/NanoIProblems.v](tests/NanoIProblems.v) (generated by
  `nanocheck/nanoi-goals.elpi`): the 28 valid ones proved (18
  propositional, 10 first order), the 18 invalid ones refused.
- ILTP v1.1.2, the 153 problems nanoi proves among the 200 of
  `nanobench/lists/iltp-fo-sample.list`
  (`nanobench/results/nanoi-fo-sample.txt`): `nanobench/rocqfo.sh` states
  each one as a Rocq lemma and proves it with `nanoi stage "S"` (S the
  stage nanoi used), 120 s per problem:
  153 of 153 proved, no failure, `Print Assumptions` closed for each of
  the 153 lemmas (25 December, merged branch nano-complete, one run each,
  4 GB, not pinned, load 7 to 13): the 145 first-order ones (proof terms)
  median 1.1 s, at most 27 s (SYJ018+1) and 1.6 GB, 127 under 5 s; the 8
  propositional ones median 1.6 s, at most 19 s (SYJ204+1.010). Times are
  whole `rocq compile` runs (the smallest take 0.6 s), nanoi's search
  at that stage included
  (`nanobench/results/nanoi-rocqfo-sample.txt`).

## The tactic nanoi_kripke (first order, Kripke checker)

`nanoi_kripke` ([MesonNanoIKripke.v](MesonNanoIKripke.v)) proves the
same first-order goals as `nanoi` (same reification,
`nanocheck/nanoi-reify.elpi`, same search) by reflection: nanoi's
certificate is translated by `nano/toficheck.elpi` into a certificate of
the Kripke checker `ficheck` ([MesonFICheck.v](MesonFICheck.v)), checked
by `vm_compute`, and `nanoik_sound` closes the goal.

```
Lemma f02 (T : Type) (t0 : T) (s : T -> T -> Prop) :
  (exists x, forall y, s x y) -> forall y, exists x, s x y.
Proof. nanoi_kripke. Qed.
```

- What Rocq checks: the conversion of the goal with
  `xholds d0 F P [::] g` (`g` the reified formula, `F`, `P` the tables
  of its symbols), `ficheck (fixf g) c` by `vm_compute` (`fixf`: the reading
  of [MesonXRead.v](MesonXRead.v), shared with nano, ⊤ and ⊥ kept), and the proofs
  of `nanoik_sound`, `ficheck_holds`, `ficheck_sound`.  Axiom:
  `classic` (in `ficheck_sound`): `Print Assumptions` shows it alone.
  Not trusted: the reification, nanoi's search and toficheck.
- `make` puts nanoi's files, toficheck, the reification and the Rocq-Elpi
  code shared with the other tactics (`nanocheck/rocq-terms.elpi`,
  `nanocheck/rocq-xform.elpi`) in one Elpi file
  (`nanocheck/nanoi_kripke_rocq.elpi`).
- Unlike `nanoi`, no proof search follows nanoi's: the check is linear in
  the certificate and its table of shared terms (a witness with 2^k
  nodes as a tree is k entries).  `nanoi_kripke [h1; ..; hn]` and
  `nanoi_kripke stage "S"` as for `nanoi`; a goal with no quantifier is
  read over `unit`.
- Tests: [tests/NanoIKripke.v](tests/NanoIKripke.v): f01-f10 of
  `nano/problems-i.elpi` proved, d01-d07 refused ("nanoi_kripke: no proof
  found"), facts, a function symbol, a propositional goal and the
  shared-term witness with k = 12; `Print Assumptions`: `classic` only for
  each of the 13 lemmas.
- ILTP: the 153 problems nanoi proves among the 200 of
  `nanobench/lists/iltp-fo-sample.list` (145 first order, 8
  propositional), each stated as a Rocq lemma and proved by
  `nanoi_kripke stage "S"` (`TACTIC=nanoi_kripke nanobench/rocqfo.sh`,
  `make tptp-kripke`; 25 December, one run, 4 GB, not pinned, load 9 to
  12): 153 of 153 accepted, `Print Assumptions` `classic` alone for each;
  whole `rocq compile` runs (search included) median 1.4 s, at most 31 s
  (SYJ002+1.019), 130 under 5 s, 454 s in all; SYJ018+1 5.5 s (27 s by
  `nanoi` in its run of 25 December)
  ([nanobench/results/nanoi-fo-kripke.txt](nanobench/results/nanoi-fo-kripke.txt)).

## The preprocessor (prep/)

nano and nanoi are untyped first-order provers: one domain, no type
parameters. The preprocessor turns a Rocq goal and its facts into such a
problem, in three steps, each an Elpi file loaded by the tactics (`make`
puts them in `nanocheck/nano_rocq.elpi`, `nanoi_rocq.elpi`,
`nanoi_kripke_rocq.elpi`); the interface of each file is written at its
top. No file of prep/ has code of a prover.

    goal + facts
      -> prep/mono.elpi   facts with type parameters -> their instances
      -> prep/ho.elpi     higher-order parts         -> first-order formulas,
                                                     helper facts, slices
      -> prep/types.elpi  several types (sorts)      -> one domain, guards
      -> the prover       nano, nanoi, nanoi_kripke

Each prover calls the first two steps from one place, its `solve`
clause: `prep-problems` (prep/ho.elpi) gives one or two *slices* (a goal
convertible to the given one, facts and their statements), and
`prep-first-slice` tries the prover on each in order. The third step is
called by the prover's reading of the goal (MesonNano.v,
nanocheck/nanoi-sorts.elpi), which gives it its terms (`ts-mk-term`).
`meson [..]` calls the first two steps in the same way, after the
problem as given and only when meson finds no proof of it, and not the
third: its first-order level is many-sorted already (Elpi variables
typed by Rocq). See [MESON-PREP.md](MESON-PREP.md).

**Where the provers call it.** The three tactics share one first-order
reification, `rq-rf` in
[nanocheck/rocq-terms.elpi](nanocheck/rocq-terms.elpi) (each tactic
gives its terms, `rq-mk-term`); with several sorts it asks
prep/types.elpi for the guards of the quantifiers (`ts-guard-all`,
`ts-guard-ex`). Apart from these guards, each prover calls the
preprocessor in one place:
- `meson`: `solve-goal-mono` (MesonFO.v), step 1 only;
- `nano`: the section "the preprocessor" of MesonNano.v: `nano-prep`
  (step 1 and the sorts of the goal) and `nano-prove-sorted` (step 2);
- `nanoi`: `solve` (step 1) and, for several sorts, `ni-fo` with
  [nanocheck/nanoi-sorts.elpi](nanocheck/nanoi-sorts.elpi) and
  [nanocheck/nanoi-sorts-rebuild.elpi](nanocheck/nanoi-sorts-rebuild.elpi);
- `nanoi_kripke`: `solve` (step 1) and the section "the preprocessor" of
  MesonNanoIKripke.v (`kr-prove-sorted`, with nanoi-sorts.elpi).

The cleaning of this code, and what is left (helpers of prep/ that
the provers use), is in [CLEANING.md](CLEANING.md).

**Step 1, monomorphisation** ([prep/mono.elpi](prep/mono.elpi),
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

**Step 2, the higher-order parts** ([prep/ho.elpi](prep/ho.elpi),
`prep-problems`; Rocq lemmas in [prep/Prep.v](prep/Prep.v)). A Rocq goal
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
  `prep_bool_ext` of prep/Prep.v, no axiom; their statements are
  unfolded as the others).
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

**Step 3, the type encoding** ([prep/types.elpi](prep/types.elpi),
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
   `relm_agree` in [MesonPrep.v](MesonPrep.v), for well-sorted formulas,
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
`Pw`) is in [MesonPrep.v](MesonPrep.v), shared by nano and nanoi: nanoi
does not load nano's checker.

**What Rocq checks, and what it does not.** No step is trusted. The
instances are Rocq terms, typechecked by Rocq with the proof that uses
them. Step 2 changes the goal and the statements only up to conversion
(unfolding, `prep_app`; Rocq checks the conversion at `Qed`), and its
helper facts and equations are Rocq proofs: lemmas of prep/Prep.v (no
axiom) and `erefl`. The type encoding is checked by the soundness
lemmas: for nano, `nanom_sound`; for nanoi, `nanois_sound`; for
nanoi_kripke, `nanoiks_sound` (all by `relm_agree`, with the
well-sortedness `wsf` of the encoded formula computed by `vm_compute`,
no axiom). The equality axioms and the typing axioms are Rocq proofs
(`eq_ind`, `f_equal`, `erefl`). `Print Assumptions` is the same as
without the preprocessor: `classic` for nano and nanoi_kripke, closed
for nanoi. Not checked: that the preprocessor finds the instances, the
sorts or the facts a proof needs (a miss is a failure, never a wrong
proof).
For `meson [..]` the same holds: its slices change the goal only up to
conversion and give Rocq proofs (instances, lemmas of prep/Prep.v,
`erefl`); `meson_dec` or `meson_sound` checks the proof as before
(tests/MesonPrep.v prints the assumptions).

**Limits.**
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
[TRIED.md](TRIED.md).

Tests: [tests/NanoMono.v](tests/NanoMono.v) (nano, `meson`),
[tests/NanoHO.v](tests/NanoHO.v) (step 2, nano and nanoi),
[tests/NanoTypes.v](tests/NanoTypes.v) (nano),
[tests/NanoITypes.v](tests/NanoITypes.v) (nanoi, nanoi_kripke),
[tests/NanoPrep.v](tests/NanoPrep.v) (the steps together: a polymorphic
fact used at two element types in one goal, by nano and by nanoi).

Development sets (the code was tuned on them, so these counts are not an
evaluation; frozen on 25 December 2026 before the work on the
preprocessor; step budget 20000, one process per lemma):
- [tests/NanoDev.v](tests/NanoDev.v): 42 lemmas of mathcomp's seq.v and
  ssrnat.v, with the lemmas of their library proofs as polymorphic facts
  (`@cats1`); it measures the monomorphisation and step 2. Its file
  states the result of nano on each lemma (`Qed` or `Fail .. Abort`).
- [tests/dev/PrepDev.v](tests/dev/PrepDev.v): 35 lemmas (29 of seq.v, 6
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

[tests/MesonPrep.v](tests/MesonPrep.v): `meson [..]` with the first two
steps (three goals it proves only with them). On tests/NanoDev.v with
the same facts, meson proves 23 of the 42 lemmas (22 before the
preprocessor; TRIED.md).

## Benchmarks

Level 1: `sh bench/run.sh` (from this directory) rebuilds and runs
`tauto`, `intuition`, `firstorder`, classical `tauto`, `btauto` and
`meson` on 82 propositional problems: Pelletier's problems 1-17 and 11
goals with mathcomp atoms (`bench/Problems.v`), the 25 propositional
problems of Metis (`bench/Metis.v`, translated by `bench/metis2rocq.ml`),
and the 29 lemmas of mathcomp boot that are tautologies, 2 in `Prop` and
27 with boolean connectives (`bench/Boot.v`, generated by
`bench/BootScan.v`). It runs 3 times (`RUNS=1` for one run,
`TACTICS="meson"` for some tactics only, `splitN` for `meson_split N`)
and prints tables of medians: summary per family, time of each attempt,
time of `Qed`, size of the proof term (`bench/TermSize.v`) and axioms of
each solved problem, and for `meson` the number of clauses and the size
of the certificate (`bench/MesonInfo.v`). The tables are in
[BENCH.md](BENCH.md): `meson` solves the 82 problems, 29 of them with no
axiom. BENCH.md also has the measurements of variants that were not
kept.

Level 2: `sh bench/run2.sh` runs `meson [..]`, `firstorder` (without
hints) and `firstorder` with the core hints on the 392 lemmas of mathcomp
boot of `bench/LEVEL2.md` that are found, each from the lemmas its proof
cites. With the current code (Rocq 9.2.1, one run, 5 s per problem) meson
solves 259 of the 392 (PORT92-UNIFIED.md, section 4). The other figures
of this paragraph are from [BENCH2.md](BENCH2.md), measured before the
fixes of the boot scan (bench/BOOSTFIX.md): with the default settings meson
solved 244 (214 without the equality axioms; 63 with unfolding, views,
conversion and equality off; these counts are from `bench/run2multi.sh`,
one run), firstorder 34 (49 with hints); after the third cleaning pass,
`sh bench/run2.sh` (3 runs) gave 245 plus one solved in 2 runs of
3, against 239 plus the same one before the pass (BENCH2.md, Third
cleaning pass); no attempt reaches the 5 s timeout. On 333 problems of
fingroup and poly (BENCH2.md; first a held-out set, not strictly held
out since they were run while universals in premises were developed)
the defaults solved 204 (200 without the equality axioms; 36 with every
mechanism off), firstorder 4 (8 with hints). On the 100 first-order
problems of Metis in the scope of level 2 (`bench/MetisFO.v`, translated
by `bench/metis2rocq.ml`; setting `METIS` of `bench/run2.sh`) meson
solved 29 and firstorder 15 (BENCH2.md, Metis' first-order problems,
measured on branch meson-inst); every failure of meson there is the
budget. Settings of the script: `MESON_TAGS`, `MD`, `MC_REQUIRE`,
`METIS`, `PROOFS`, `FIRSTORDER`
(header of `bench/run2.sh`). Several configurations in one run:
`sh bench/run2multi.sh` (configurations in `bench/configs2.txt`; the
libraries are loaded once per file instead of once per configuration:
the 5 configurations on the 333 in 13 min, with the same results as 5
separate runs); `bench/compare2.sh` compares two outputs.

## Design

### Level 1

**Trusted part** ([MesonCore.v](MesonCore.v)). A formula `form` has atoms
`FAtom i` and the constructors `FTop`, `FBot`, `FAnd`, `FOr`, `FImp`,
`FBool`; `~ A` and `A <-> B` are reified as `A -> False` and
`(A -> B) /\ (B -> A)`, which are their definitions in Rocq. `FBool a` is
a boolean expression: inside it the atoms are booleans and the
connectives are those of `bool`. Its meaning `fsem env benv f : Prop`
takes two environments: `env : seq Prop` for the atoms outside `FBool`,
`benv : seq bool` for the atoms inside (`bsem benv f : bool`), so that
`fsem` of the reified goal is the goal itself, up to computation.
`cnf b p f` computes clauses (lists of signed atoms) for `f` with
polarity `p` (`b`: inside `FBool`), by negation normal form and
distribution in one pass; the literal of the proposition `i` is `i.*2`,
of the boolean `i` is `i.*2.+1`. The checker `mcheck` takes
`cnf false false f`, the clauses of the negated goal, and a certificate.
The tactic uses one of two theorems:

```
Theorem meson_dec env benv (Henv : all_dec env) f k ts :
  mcheck f k ts = true -> fsem env benv f.
Theorem meson_sound env benv f k ts : mcheck f k ts = true -> fsem env benv f.
```

`meson_dec`, when every atom in `Prop` is decidable (`all_dec env`: a
proof of `P \/ ~ P` for each, built from the `MesonDec` instances of
[MesonDec.v](MesonDec.v)), has no axiom; `meson_sound` uses `classic`.

**Certificate.** A connection tableau, that is a model elimination proof
written as a tree: `k` is the start clause, and each of its literals is
refuted by a `cert`: `Red` (reduction: the complementary literal is on the
path from the root) or `Ext k' ts` (extension with clause `k'`: the other
literals of `k'` are refuted by `ts`, with the current literal added to
the path). The literals of a clause are refuted from left to right and
the complement of each refuted literal is added to the path of the next
ones: it is a lemma, so `Red` also closes a literal refuted before (lemmas
as in Otten's leanCoP). This is the proof object MESON builds anyway, so
the search only has to record its steps, and the checker is a direct
structural recursion. A resolution refutation would need a separate
translation from the tableau.

**Soundness proof.** It is done once, for environments whose atoms are
decided (`atom_dec : forall k, atom k \/ ~ atom k`, `meson_sound_dec`);
`meson_sound` gets `atom_dec` from `classic`, `meson_dec` from the
witnesses and the booleans. The formula is read with one semantics `sem` (the connectives of
`Prop` everywhere), equivalent to `fsem` (`bsemP`, `fsem_sem`); then every
formula is decided (`sem_dec`). Assume the goal does not hold. Then all
clauses of `cnf false false f` hold (`cnf_sound`, by cases on the decided
subformulas for the negated connectives). A tableau node for a literal
that holds, under a path of literals that hold, gives `False`
(`check_sound`, by mutual induction on certificates; for a lemma, a case
on the decided refuted literal). The start clause holds, so one of its
literals holds, hence `False`.

**Untrusted part** ([MesonReify.v](MesonReify.v), [Meson.v](Meson.v), in
Elpi). The Elpi database `meson.db` (MesonReify.v, no axiom loaded) holds
what both levels and `imeson` share: the tags, the reification
(one table of connectives, for `Prop` and for `bool`), the clausal form,
and the search. Reification of the goal and the hypotheses into a
formula and two lists of atoms (propositions, booleans; an atom is
compared with those met before as set by the tag `noconv`); the clauses
are computed by evaluating `cnf false false f` with `vm_compute`, so the
search works on exactly the clauses the checker uses. Tautologies, repeated and subsumed clauses are left out of the
search (as `simpcnf` does in Harrison's book); they stay in the clause
list, the certificate just does not use them. The search is model
elimination as in J. Harrison, *Handbook of Practical Logic and Automated
Reasoning*, section 3.15 (`mexpand`, `mexpands`, `puremeson`), and HOL
Light's `meson.ml`: clauses are used as contrapositive rules, the search
starts from the clauses with negative literals only, reduction is tried
before extension, a contrapositive is not used when one of its new
subgoals is already on the path (`checkan` in `meson.ml`), the bound is
the number of subgoals and is split between the two halves of a list of
subgoals (Harrison's divide and conquer), lemmas are used (a literal
refuted at the left of a subgoal, in the order of the checker, closes it
by reduction), on backtracking a new solution of a list of subgoals is
kept only if it leaves more budget than the previous ones (`cacheconts`
in `meson.ml`), and iterative deepening goes up to 100, within the
inference steps of the budget (tag `budget N`). The search returns a tableau (the same
type at both levels), turned into the certificate `cert`. The tactic
then applies `meson_dec` (every atom in `Prop` decidable, with the
witnesses of its `MesonDec` instances) or `meson_sound` (MesonClassic.v) and closes `mcheck f k ts = true` by
`vm_compute; reflexivity`; the kernel checks it again at `Qed` (VM cast).

### Level 2

By Herbrand's theorem a first-order refutation only uses finitely many
instances of the clauses. The search (Elpi, [MesonFO.v](MesonFO.v)) is
the model elimination of level 1 (the same code, from `meson.db`)
extended with unification by a few clauses added in front of its rules
(Elpi `:before`): a reduction or an extension by unification, and the
bound of the tag `size`. The clauses of each lemma are those of level 1
(`cnf`, computed by Rocq on the reified statement, so the boolean
connectives are read here too); the variables of a
lemma are Elpi unification variables, renamed at each use of one of its
clauses (each clause is asserted as `pi x1 .. xn\ contra ...`). From the
tableau found it collects the instances used, `lem t1 .. tn`, and adds
them to the context as ordinary hypotheses: their proofs are applications
of the lemmas to the terms found (with `fun h => ..` for the premises and
`ex_intro` for the existential premises), type-checked by Rocq; an
instance that does not type-check is rejected and the search goes on.
The propositional `meson` then proves the goal from these ground
instances. So the certificate is the list of instances (terms) plus the
level-1 certificate, the checker is unchanged (`MesonCore.v`, no
unification in Rocq), and the soundness argument is the level-1 one:
`meson_sound`, axiom `Classical_Prop.classic` only.

The propositional search is done again on the ground instances: reusing
the first-order tableau would need the clause numbers and literal order of
`cnf` on the instances, which change when instantiation makes two
literals equal (`undup`). It is cheap: the instances are the ones needed.

Search, as in level 1 and HOL Light's `meson.ml`: start from the clauses
with negative literals only, reduction before extension (a reduction with
an identical literal is final, a reduction by unification can be undone
on backtracking), repetition check (`checkan`, with identity), lemmas,
Harrison's divide and conquer of the budget, iterative deepening up to
100 subgoals. HOL Light's `cacheconts` is not used: it compares the
remaining budget and the instantiations; level 1 compares the budget
only (its clauses are ground), which is not enough with variables. HOL Light indexes the rules by
predicate symbol; atoms are compared up to conversion here, so every
candidate clause is tried (BENCH2.md, Budget cases).

Types may be empty in Rocq: a variable that the search leaves free gets
the value of a variable of the context of the same type; without one, the
instance is rejected (`bench/FOExamples.v`, t9).

**Universals in premises.** The clausal form of a premise
`forall y, P y` needs a Skolem function (Harrison's Handbook, section
3.6; HOL Light's MESON Skolemizes every statement). Two rules:
- definitions: a premise A of a lemma or hypothesis that is a universal,
  or an atom whose unfolding is one, gets the statement
  `forall ps, B -> A` (B: A unfolded, ps: the variables of the statement
  that occur in A), proved by `fun ps h => h` (Rocq checks the
  conversion). This is what HOL Light's MESON gets when the definition is
  given as a theorem (`MESON[injective]`). The lemma itself is not
  changed: the atom A links it to the definition (Skolemizing the premises
  inside the lemmas instead needs 17255 inference steps on
  `path.path_filter` of the bench, this way 3595);
- Skolemization, of these definitions only: the universals of B in
  negative position are replaced by Skolem terms `sk ps` (`sk` is a
  variable of the Elpi context, with type `forall ps, T`).

No choice axiom is needed: the instances used by the proof are ground, so
each Skolem term `sk ts` of an instance is replaced by a new variable y.
When the context has a variable x of its type, y comes from
`meson_skolem_in : (forall y, (P y -> forall z, P z) -> G) -> G` (given
x; the drinker's paradox, proved from `classic`): one case, with the
hypothesis `P y -> forall z, P z`, the instance of the Skolemized
definition used by the search. Otherwise (the type may be empty) a case
split (`meson_skolem : ((forall y, P y) -> G) -> (forall y, ~ P y -> G)
-> G`): either the premise holds, and the instances where `sk ts` occurs
are left out, or `~ P y` for some `y`, which replaces `sk ts`. The
propositional meson then runs on each case (the proof is copied in each
case: the largest proofs of the bench are those with such splits). At a
leaf of the case split, `@id` gives the hole for the rest of the proof
its type `F1 -> .. -> Fn -> G` (a cast would do the same, but Rocq then
shows the types of the proofs, with β-redexes left by unfolding). The
checker (`MesonCore.v`) and `meson_sound` are unchanged; `Print
Assumptions` still shows `classic` only. Two atoms with different
rigid heads (variables of the context that are not local definitions,
constructors, inductive types, Skolem functions included) at the same
place under equal rigid heads cannot be converted (the clash rule of
Martelli and Montanari's unification): Rocq's unification is not called
then (on `fingraph.finv_f_cycle` it took
7 s per call to fail, unfolding `finv`). Examples k1, k2 in
`bench/FOExamples.v`.

**Mechanisms.** Each mechanism of level 2, the general rule it
implements, its source, its size in MesonFO.v (about, with comments) and
what it gains on the 392 problems ("alone" = only this mechanism on, measured with the
old global options; from BENCH2.md):

| mechanism | general rule | source | lines | gain |
|---|---|---|---|---|
| clauses with variables, unification, instances collected and checked by level 1 | Herbrand: a refutation uses finitely many ground instances | HOL Light meson.ml; Harrison's Handbook, chapter 3 | ~250 | the base: 63 |
| higher-order spine in Elpi's unification (`unif`) | `?F a1 .. ak` against `g b1 .. bn` gives `?F := g b1 .. b(n-k)` (curried application) | none (first-order unification on curried terms) | 28 | not measured alone |
| Skolemization of the statements and of definitions hiding a `forall` in premises, case split per Skolem term (`meson_skolem_in`, `meson_skolem`, `@id` hole for the leaf goal) | a ∀ in a negative position becomes a Skolem function; Rocq has no choice, so a case split (drinker's paradox, from `classic`) replaces each Skolem term by a variable | Handbook, chapter 3 (Skolemization); case split: none | ~230 | 191 → 214 |
| unfolding of definitions (tags `nounfold`, `unfold`) | a constant whose body is a formula is read as its body | none (HOL Light rewrites with definitions before) | ~75 (with views) | alone 63 → 98 |
| views (tag `noviews`) | `reflect P b` is read as `P <-> b` | none (mathcomp convention) | (with unfolding) | alone 63 → 77 |
| conversion (tag `noconv`) | two atoms match when Rocq's unification makes them convertible, only when one is ground | none | ~40 | alone 63 → 130 |
| cache of slow failures of Rocq's unification | a failure > 5 ms is not tried again in the same search | memoization; HOL Light caches continuations instead | ~60 | time only: 2 timeouts → 0 |
| clash (`clash`; was the Skolem clash, Skolem terms only) | different rigid heads at the same place under equal rigid heads are not convertible | Martelli and Montanari, clash rule | 15 | time only (7 s per call on fingraph.finv_f_cycle) |
| budget (tag `budget N`), term size (tag `size N`) | bound the number of steps and the size of an atom | HOL Light's inference limit | ~35 | bounds (eqtype.compareP: 13 s → 1.7 s failure) |
| equality axioms in a second search (tag `noeq`) | reflexivity, `x = y -> x = z -> y = z`, congruence per symbol and position, as lemmas with proofs | HOL Light meson.ml `create_equality_axioms` | ~110 | 214 → 244 (333: 200 → 204) |

The sizes are those before the third cleaning pass (2026-12-22): level 2
now reuses the search, the clausal form and the reification of level 1
(BENCH2.md, Third cleaning pass).

## Next steps

- The intuitionistic version: DESIGN-INT.md (plan) and the section
  "imeson" above (what is done).
- First-order intuitionistic proofs: done in two ways (FO-CHECK.md,
  section 9): the tactic `nanoi` rebuilds a Rocq proof term from nanoi's
  certificate (no axiom; the rebuild is a bounded search and may fail on
  a certificate, none of the 153 ILTP sample proofs does), and the
  tactic `nanoi_kripke` checks the certificate by reflection with
  `ficheck` (MesonFICheck.v, axiom `classic`).

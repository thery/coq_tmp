# imeson: an intuitionistic meson without axioms (design, 22 December 2026)

Status (22 December 2026): step 0 done; level 1-int checker (multiple-conclusion
LJ, MesonLJ.v) done, with a temporary G4ip search (IMeson.v), not the
non-clausal connection search yet; see README.md and BENCH-INT.md.
Since then (branch meson-wire): `imeson_conn` (IMesonConn.v) checks
non-clausal connection proofs directly with `MesonIConn.icheck`, sound
with no axiom through finite Kripke models (MesonIConn.v, IPCFmp.v), so
the conversion to sequent proofs planned below is no longer needed for
the propositional level; its search is a small nanoCoP-i in Elpi with
prefix unification. References: [LITERATURE.md](LITERATURE.md),
section "Intuitionistic version".

## Goal

A tactic that proves goals in intuitionistic logic, and also uses classical
reasoning on *decidable* atoms, with **no axiom** (`Print Assumptions`: closed).
Two special cases:

- no decidable atom: plain intuitionistic first-order logic;
- every atom decidable: the classical meson of today, but without `classic`.

A decidable atom is a proposition `P` for which Rocq finds a proof of
`P \/ ~ P` with no axiom: `is_true b` for any boolean (`x == y`, `m <= n`,
`x \in s` in mathcomp), `x = y` in an `eqType`, `m <= n` on `nat`, bounded
quantifiers `forall n, n < m -> P n` with `P` decidable, quantifiers over a
`finType`, and the propositional connectives over decidable formulas.
Unbounded quantifiers over infinite types are not decidable.

A hypothesis `forall x, exists y, R x y` must be usable: the `y` found for a
given `x` is obtained by eliminating the existential (`ex_ind`) at that place of
the proof, so no choice axiom is needed.

## Where `classic` is used today, and what replaces it

| place today | file | replaced by |
|---|---|---|
| `atom_dec` in `meson_sound` (every atom decided) | MesonCore.v | a decidability witness, only for the decidable atoms |
| `NNPP` at the start of `meson_split` | Meson.v | not needed: the sequent proof splits hypotheses itself (`OrL`) |
| `NNPP` on an existential goal | MesonFO.v | `ex_intro` with the term found (∃-right rule) |
| `meson_skolem`, `meson_skolem_in` (drinker's paradox) | MesonFO.v | `ex_ind` (∃-left) or `fun` (∀-right) at the place the Skolem term is introduced |

## Step 0 (immediate, no new trusted code)

`meson_sound_dec` in MesonCore.v already takes
`atom_dec : forall k, atom k \/ ~ atom k`. When **every** atom of a goal has a
decidability witness, the classical checker applied to the witnesses gives a
proof with no axiom. This generalises `meson_bool` (booleans only) to all
decidable atoms. It needs only the witness mechanism below.

## The calculus: non-clausal, prefixed (nanoCoP-i)

We follow Otten's **non-clausal** intuitionistic connection calculus
(nanoCoP-i: Otten, ARQNL 2016; nanoCoP 2.0, TABLEAUX 2021), rather than the clausal
one of ileanCoP (Otten, TABLEAUX 2005; ileanCoP 1.2, IJCAR 2008). Reasons:

1. There is no validity-preserving clausal form in intuitionistic logic
   (Otten 2005, introduction). ileanCoP works on a clausal form with prefixes
   and Skolem terms; turning a clausal proof back into a proof of the original
   formula is only sketched in the correctness proof of Otten 2005 and was
   never implemented (Kunze, HaTT 2016). A non-clausal proof is on the formula
   itself, and "can be more easily translated into sequent proofs" (Otten 2016,
   2021). Since what Rocq checks is a sequent proof (below), this is what
   decides the choice.
2. nanoCoP-i proves more problems: ILTP v1.1.2, 2550 first-order problems,
   100 s: nanoCoP-i 2.0 839, ileanCoP 1.2 782 (Otten 2021, Table 4).
3. The search stays a connection search with reduction and extension, as in
   meson: the iterative deepening, budget, unification, conversion, unfolding,
   views and equality axioms of level 2 are reused.

Cost: the extension rule changes (extension clauses, β-clauses, decomposition
rule, Otten 2016 Fig. 1), so the clause/contrapositive part of the current
search (Harrison's `mexpand`, `checkan`) is rewritten; the rest is kept. The
clausal fallback (ileanCoP) is kept only as a fallback if the non-clausal
search turns out much slower in Elpi; it would need the clausal-to-non-clausal
translation that nobody implemented, so it is not the plan.

**Prefixed matrix** (Otten 2016, Table 1). Every subformula gets a position in
the formula tree and a *prefix*, a string of prefix variables `V` and prefix
constants `a`. A prefix stands for a sequence of sequent rules: constants for
→-right, ∀-right, ¬-right, and for an atom in the goal (polarity 0); variables
for →-left, ∀-left, ¬-left, and for an atom in a hypothesis (polarity 1). Term
quantifiers give term variables (∀ in a hypothesis, ∃ in the goal) or Skolem
terms (∃ in a hypothesis, ∀ in the goal). Skolem terms are applied to all free
term and prefix variables, prefix constants too (σ<-Skolemization, Otten 2005
Definition 10). As a result, the "reduction ordering is irreflexive" condition
becomes the occurs check of term and prefix unification. The only other
condition is the domain condition (Otten 2005 Lemma 1 (2), `check_addco`).

**Connection.** `{A⁰:p, A¹:q}` is complementary if the atoms unify (term
unification, as in level 2) **and** the prefixes unify, `σJ(p) = σJ(q)`, by
prefix (T-string) unification: rewriting rules R1-R10 (Otten & Kreitz 1996;
Otten 2016 Fig. 2). Prefix unification is not unitary: it can have several
most general unifiers, so the search backtracks over them. ileanCoP does a
weak prefix check at each connection (`\+ \+ prefix_unify`) and the full one at
the end. We do the same: Elpi's backtracking makes this direct.

**Lemmata** (ileanCoP 1.2): a literal closes a later one by the lemma rule only
when literal **and prefix** are identical (`L:U==D` in Otten 2008 Fig. 2). The
classical meson lemmata (same literal) are therefore restricted.

## Decidable atoms (mixed setting)

Two ways, the first sound and complete by a textbook argument, the second
an optimisation with our own argument and no source.

**(a) Excluded-middle hypotheses (default).** For each decidable atom `P`
(first order: each decidable predicate, `forall x, P x \/ ~ P x`) add the
hypothesis `P \/ ~ P`, proved by its witness. By the deduction theorem a
formula is valid in "intuitionistic logic + excluded middle on these atoms"
exactly when it is intuitionistically valid under these hypotheses. So the
search, the conversion and the checker are those of pure intuitionistic logic.
The witnesses are used exactly as `classic` was used before, as `atom_dec`, but
only for decidable atoms. Ishihara (LMCS 2014) studies which such hypotheses
are enough for a classically provable formula; Negri & von Plato's G3ip+Gem-at
(excluded middle as a rule on atoms) is the sequent form of the same thing.
Cost: one more β-clause per decidable atom in the search.

**(b) Relaxed connections (optimisation, to measure against (a)).** A connection
between two literals of a decidable atom does not need its prefixes to unify.
We did not find this rule in the literature. Our argument:
- *Sound, semantically.* In a Kripke model of the excluded-middle hypotheses,
  a decidable atom has the same truth value in every world above the one where
  its terms exist: `P` is forced there, or `~P` is, and both persist. Wallen's
  soundness argument closes a connection because both literals are read in the
  same world. For a decidable atom, two different worlds also give a
  contradiction. First-order: by the domain condition, the terms of a literal
  exist in a world below that literal's world.
- *Sound, as Rocq sees it.* The conversion (below) turns a relaxed connection on
  `P t` into an `OrL` on the hypothesis `P t \/ ~ P t` of (a). It is placed in
  the sequent proof at the lowest point where the eigenvariables of `t` exist,
  and below the rule that separates the two literals: the `P` branch closes the
  goal literal by `Hyp`, the `~P` branch closes the hypothesis literal by
  `ImpL`/`BotL`. The checker is the same as for (a). A wrong argument here
  makes the tactic fail, never accept a false goal.
- *Complete?* Every proof of (a) can be found with relaxed connections plus the
  hypotheses of (a). Whether the hypotheses can then be dropped is not proved.
  So (b) runs with the hypotheses of (a) still present, and a configuration of
  the bench measures whether they are ever used.

itauto (Besson, ITP 2021) is the precedent for this mixed setting in Rocq, in
propositional logic. Decidable atoms are declared by type classes (`DecP1`,
`DecP2`), decidability is propagated through the connectives, and a decidable
conclusion is proved by contradiction (`intro_impl`).

**Witnesses: one mechanism, a type class.**

```
Class MesonDec (P : Prop) : Prop := mdec : P \/ ~ P.
```

Instances, in a separate file: `is_true b` (case on `b`); `x = y` on an
`eqType` (from `eqP`, `T` found by canonical structures); `True`, `False`, and
closure under `/\ \/ -> ~ <->`; bounded `nat` quantifiers (induction on the
bound); quantifiers over a `finType` (induction on `enum`). Users add their own
with `#[export] Instance`. For each atom met by the reification, Elpi asks
Rocq's type class resolution for a hole of type `MesonDec P` (first order: of
type `forall x, MesonDec (P x)`), once per atom (cache). Success makes the atom
decidable, failure makes it intuitionistic. No library constant is named in the
tactic. The options of level 2 (unfolding, views: a `reflect P b` read as
`P <-> b` makes `P` equivalent to a boolean) still apply before.

## The certificate and how Rocq checks it

**Obstacle to checking the connection proof itself by reflection.** A
reflective checker of the connection proof needs, as its soundness theorem,
the soundness of Wallen's matrix characterisation for intuitionistic logic.
Its known proofs are either semantic (from a Kripke countermodel, choose a path
of literals that are not forced; this decides forcing, so it is classical) or
by conversion into sequent proofs (Schmitt & Kreitz 1996; Kreitz & Schmitt
2000). That conversion orders the rules by the reduction ordering, using the
prefix substitution; proving it correct in Rocq is a formalisation project of
its own. Kunze (HaTT 2016) says checking such a certificate is about as hard
as producing the sequent proof. So the connection proof is not what Rocq
checks.

**Plan.** The search returns the connection proof: positions in the formula
tree, the copies (multiplicities), the term substitution σQ and the prefix
substitution σJ. An untrusted conversion (in Elpi, after Schmitt & Kreitz,
following the reduction ordering) turns it into an intuitionistic sequent proof
of the original goal. Rocq checks the sequent proof. The trusted part knows
nothing about prefixes, clauses or matrices. Nothing about a clausal form has
to be proved, either: there is none, the matrix is the formula tree.

(The conversion could later be written in Gallina and run inside the checker:
the certificate would then be the connection proof itself, and the soundness
theorem the same as below. The conversion would still not need a proof.)

**Level 1-int (propositional): reflection.** Same reified `form`, `fsem`,
`bsem` as MesonCore.v; booleans under `FBool` are read with the Prop
connectives (as `sem` does), and their excluded middle needs no witness. A
G3ip-style proof (Troelstra & Schwichtenberg; hypotheses are kept, so the
conversion never has to manage contraction), referring to hypotheses by index:

```
Inductive lj :=
| Hyp  of nat              (* hypothesis n is the goal *)
| BotL of nat              (* hypothesis n is False *)
| TopR
| AndR of lj & lj | AndL of nat & lj
| OrR  of bool & lj | OrL of nat & lj & lj
| ImpR of lj
| ImpL of nat & lj & lj.   (* n : A -> B stays; prove A, then use B *)

Fixpoint ljcheck (hs : seq form) (g : form) (p : lj) : bool := ...

(* soundness, by induction on p, no axiom *)
Theorem ljcheck_sound env benv hs g p : ljcheck hs g p = true ->
  (forall h, h \in hs -> fsem env benv h) -> fsem env benv g.

(* the tactic's theorem: ds are the decidable atoms, dec_form i is
   FOr (FAtom i) (FImp (FAtom i) FBot), all_dec the conjunction of their
   witnesses, built by Elpi from the MesonDec instances *)
Theorem imeson_sound env benv ds f p :
  ljcheck [seq dec_form i | i <- ds] f p = true ->
  all_dec env benv ds -> fsem env benv f.
```

With no decidable atom, `ds = [::]`: pure intuitionistic logic. The precedent
is `rtauto` in Rocq's Stdlib (Corbineau): `Stdlib/rtauto/Rtauto.v`, an LJT proof
type `proof` (`Ax`, `I_Arrow`, `E_Arrow`, `D_Arrow`, ..., `Cut`), `check_proof`,
and `Reflect : if check_proof empty gl prf then [[gl]] else True`, with no
axiom, 410 lines. We cannot reuse it as is (its own `form`, no booleans), but
its structure is the model.

**Level 2-int (first order): Elpi builds the proof term, the kernel checks it.**
Reflection over first-order terms would need a deep embedding of Rocq terms of
arbitrary (dependent) types and of binders, which level 2 avoided by working on
ground instances. Kunze (HaTT 2016) gives the same reason against reflection
here. The first-order sequent rules map one to one onto term constructors:
∀-left = application to the term from σQ; ∃-right = `ex_intro`; →-right and
∀-right = `fun`; →-left = application; ∧, ∨ = `conj`, `or_ind`/`match`;
∃-left = `ex_ind`/`match`. Rocq type-checks the term. As in level 2, an
instance that does not type-check is rejected. The precedents are JProver in
NuPRL (Schmitt et al., IJCAR 2001: matrix proof, then sequent proof, then
NuPRL proof) and Miller et al.'s Elpi checker (fpc-elpi, TYPES 2020), which
builds Coq proof terms from certificates. Propositional subproofs may still be
done by the reflective level 1-int; that is an optimisation for proof size,
not part of the plan.

**`forall x, exists y, R x y` (no choice).** In the matrix, `y` is a Skolem
term `f(x, V..)` (σ<-Skolemization). It never becomes a Rocq function. In the
sequent proof, each Skolem term instance `f(t)` used by the proof is an
eigenvariable introduced by ∃-left on the instance `H t : exists y, R t y`:

```
match H t with ex_intro y hy => ... end
```

The order is the reduction ordering, the same one the conversion already
follows: `f(t)` is introduced after the eigenvariables that occur in `t` (so
`f(f(a))` after `f(a)`), and after the premises before it (for
`H : forall x, A x -> exists y, R x y`, after proving `A t`). The occurs check
on Skolem terms in term and prefix unification guarantees that this order
exists (Otten 2005 Lemma 1). A ∀ in a premise (today Skolemized with the
drinker's paradox) is the same case on the other side: ∀-right, a `fun`,
inside the proof of the premise.

## Reused and new

Reused as is: reification (`form`, two environments, `FBool`), the options
(`Meson Unfold`, `Meson Views`, `Meson Conversion`, `Meson Budget`,
`Meson Term Size`), Elpi term unification with the spine rule, Rocq unification
only when one side is ground, the cache of slow failures, the Skolem clash test,
the reading of lemmas and hypotheses, and the equality axioms (`eq_refl`,
`eq_ind`, `f_equal`: constructive, so usable as they are). The bench scripts
are reused too. The front end (reification of the goal and its hypotheses,
decidability witnesses) is one Elpi piece for `meson` and `imeson`
(MesonReify.v).

New: the class `MesonDec` and its instances; the prefixed non-clausal matrix;
prefix unification; the domain check; the non-clausal extension and
decomposition rules; the conversion from connection proof to sequent proof;
`lj`/`ljcheck` and their soundness (level 1-int); the proof term builder
(level 2-int); a translator of ILTP problems to Rocq (OCaml, like
`bench/metis2rocq.ml`).

Dropped in the intuitionistic mode: `meson_split` (its NNPP), `meson_skolem`,
`meson_skolem_in`, the NNPP on existential goals.

## Order of work

1. Step 0: `MesonDec` instances + witnesses into `meson_sound_dec` (all atoms
   decidable, classical search, no axiom). Bench: count of axiom-free proofs on
   Boot.v and the 392/333 sets.
2. Level 1-int: `lj`, `ljcheck`, `imeson_sound`; propositional non-clausal
   prefixed search; conversion; decidable atoms by (a). Bench: Pelletier 1-17,
   Metis propositional, Boot.v, ILTP propositional problems with their known
   intuitionistic status (valid vs only classically valid: the tactic must fail
   on the latter). Compare with `tauto`, `intuition`, `rtauto`, `firstorder`,
   and itauto if it is installed (no opam change).
3. Relaxed connections (b), measured against (a).
4. Level 2-int: terms, Skolem terms, domain check, proof term builder,
   ∀∃ hypotheses. Bench: ILTP first-order subset, the 392/333 mathcomp sets
   (how many of the classical successes become axiom-free).

## Related systems and why not them

- JProver (Schmitt, Lorigo, Kreitz, Nogin, IJCAR 2001): the same route
  (matrix proof, then sequent proof, then proof assistant term), with a
  non-clausal search whose multiplicities are fixed in advance, which is weaker
  (Otten 2016). It was once a Coq plugin (Kunze 2016 tested it). We follow its
  architecture with nanoCoP-i's search.
- itauto (Besson, ITP 2021) and rtauto (Corbineau, Rocq Stdlib): reflexive
  propositional provers in Rocq. rtauto is the model for the level 1-int
  checker; itauto is the model for decidable atoms by type classes. Neither is
  first order.
- Dyckhoff's LJT/G4ip (JSL 1992), basis of `tauto`/`intuition`, and
  Corbineau's `firstorder` (TYPES 2003): sequent search, not goal-directed in
  first order. G4ip is complete and terminating in propositional logic. If the
  conversion turns out too costly, a propositional fallback is to let G4ip
  search the sequent proof directly. That leaves Otten's method in level 1 only.
- intuit (Claessen & Rosén, LPAR 2015), Imogen (McLaughlin & Pfenning, LPAR
  2008): SAT-based and inverse-method provers, strong in propositional logic,
  with no proof format meant for reconstruction. Not followed.
- Slakje (Ebner, TABLEAUX 2019): a classical proof made constructive with GAPT;
  it proves the most ILTP problems but is slow to reconstruct (Otten 2021).
  Close to "classical meson, then make it intuitionistic". Not followed: it adds
  a second, complex reconstruction.

## Risks

- The conversion to sequent proofs is the main risk: the algorithm (Kreitz &
  Schmitt 2000) is intricate, and we have no measured size of an
  implementation. Otten's "rather easily" (2021) is a claim without an
  algorithm in those papers.
- Prefix unification has several most general unifiers, exponentially many in
  the worst case (Otten 2016). This means more backtracking than in the
  classical search.
- Intuitionistic search is harder: on ILTP the best connection provers prove
  about a third of the first-order problems in 100 s. Fewer mathcomp goals will
  be proved than classically, except where all atoms are decidable (step 0).
- Proof terms of level 2-int grow with the sequent proof. Measure them
  (`bench/TermSize.v`).
- Relaxed connections (b): soundness argued by us, completeness without the
  hypotheses of (a) unproved.
- Type class resolution on every atom may be slow (cache per atom; measure).

## Size

- `ljcheck` and its soundness: comparable to `Rtauto.v` (410 lines, measured)
  or MesonCore.v (245 lines, measured). This is an estimate by analogy, not by
  implementation.
- Prefix unification: 26 Prolog lines plus 5 for the domain check in ileanCoP
  (Otten 2005, 2008); expect the same order in Elpi.
- Non-clausal search, conversion, proof term builder: unknown.

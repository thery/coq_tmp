# Soundness of connection calculi in Rocq: feasibility study (22 December 2026)

Status: phases A, B0, B1 done; B2-A (direct proof for Prop semantics): no-go (see "Results" at the end); B2 done in IPCFmp.v through finite Kripke models (see PROGRESS-FMP.md).
Question: can meson check a
connection proof itself (no conversion to a sequent proof), with a soundness
theorem proved in Rocq, constructively for the intuitionistic version?
Companion files: [DESIGN-INT.md](DESIGN-INT.md), [LITERATURE.md](LITERATURE.md),
[FO-CHECK.md](FO-CHECK.md) (design of a first-order checker for nano and nanoi).

Each claim is marked **[checked]** (derived here and checked step by step on
paper), **[source]** (read in the cited paper), or **[guess]** (not checked).

## Summary

| item | verdict | reason |
|---|---|---|
| 1. classical propositional | feasible | clausal: already done (MesonCore.v). Non-clausal: Otten 2011 Lemma 1 specialised to one false path. |
| 2. intuitionistic propositional | the suggested route is blocked; another route looks feasible | Prop ordered by implication is not a Kripke model (∨ is not prime), and the Kripke argument is by contradiction. Instead: soundness for **finite** Kripke models (constructive, forcing is decidable there) + constructive finite-model completeness of intuitionistic propositional logic + the existing `ljcheck_sound`. The completeness part is the main cost. |
| 3. first order | direct constructive proof blocked; a special case reduces to item 2 | no finite model property, forcing undecidable. Hypotheses `forall x, φ` with φ quantifier free reduce to item 2 on instances, as level 2 does today. |

## 1. Classical propositional

### 1a. Clausal (leanCoP rules): already done

`check_sound` in MesonCore.v is the soundness of the clausal calculus (start,
reduction, extension, plus lemmata). Its invariant, in Otten's notation, with
Otten's positive matrix (clauses are conjunctions, the matrix their
disjunction) **[checked]**:

> If `C, M, Path` has a proof, then for every interpretation I: if every
> literal of Path is false and M is false, then every literal of C is true.

Axiom: trivial. Reduction: L1 is the complement of a false path literal, so
true. Extension: if L1 were false, the subproof gives every literal of
`C2 \ {L2}` true, and L2 (the complement of L1) true, so the clause C2 of M is
true, against "M false"; so L1 is not false, hence true by `atom_dec`. Start:
C2 is a clause of M, every literal true, against "M false"; so M is true.
Classical steps: "not false ⇒ true" for a literal, and the clausal form.
Both only use `atom_dec` (excluded middle on atoms), as MesonCore.v does.

### 1b. Non-clausal (Otten, TABLEAUX 2011)

Matrix: nested; a clause holds elements that are literals or matrices.
Rules: axiom, start, reduction, extension (with e-clauses and β-clauses),
decomposition.

Otten's correctness proof (Lemma 1, 2011, [source]) is syntactic: a proof of
`C, M, Path` implies that every path p through M^μ with `Path ⊆ p` and
`C ⊑ p` (p goes through some element of C) contains a σ-complementary
connection. Its induction uses the **same** p in all premises
(reduction, both premises of extension, decomposition) [checked]. So we may
fix one path in advance:

- **Fixed false path.** Assume F false under I. Choose, at every clause of
  the matrix tree, an element that is false under I (exists because the clause,
  a conjunction, is false; finding it needs `atom_dec`). Call the choice `s`
  and `p_s` the path it defines (a literal is on `p_s` when every clause above
  it selects the element containing it). Every literal of `p_s` is false.
- **Invariant.** A proof of `C, M, Path` implies
  `¬ (Path ⊆ p_s ∧ C ⊑ p_s)`.
  Proof by induction, cases as Otten's Lemma 1. The connection that closes
  a path is never inside `p_s`: its two literals are complementary and both
  would be false. The extension case uses the e-clause condition (Otten 2011
  Def. 8, cases 1, 2a, 2b) to show that `p_s` goes through the extension
  clause C2, hence through `C3 = β-clause(C2)` or through L2.
- **Start.** `p_s` goes through every top clause, so the start subproof
  contradicts. Hence F is not false, so true (`atom_dec` again).

In Rocq the path is a selection function on clause nodes, not a set: "L on
`p_s`" and "`C ⊑ p_s`" are boolean functions of positions, decidable.

Clause copies (multiplicity): in propositional logic a copy is equal to its
original, so `M[C1\C2] = M` and copies can be ignored [checked].

## 2. Intuitionistic propositional (prefixes, no quantifiers)

### 2a. The suggested route: Kripke soundness, then Prop as the model

Idea: prove soundness for Kripke models by induction on the derivation, then
use worlds = Props, `w ≤ w'` iff `w' -> w`, atom p forced at w iff `w -> p`.

Result: **blocked as stated.** Three precise points [checked]:

1. *Prop is not a Kripke model.* Persistence holds, and for atoms, ∧, ⇒ the
   relation `w ⊩ F := (w -> ⟦F⟧)` satisfies the Kripke clauses (for ⇒ take
   the world `w /\ ⟦G⟧`). It fails for ∨: with `w := P \/ Q` for two
   arbitrary Props, `w -> P \/ Q` holds, but neither `w -> P` nor `w -> Q`
   is provable. (It also has an exploding world: `False` forces ⊥.) If ⊩ is
   instead defined by the Kripke clauses, the "truth lemma"
   `w ⊩ F <-> (w -> ⟦F⟧)` fails on the same example. So a theorem "valid in
   every Kripke model" cannot be applied to Prop. Prop is a Beth/Heyting
   model, not a Kripke model.
2. *The Kripke soundness argument is by contradiction* (Wallen; Otten reduces
   to it): from a world refuting F build a path of "realised" literals.
   Instantiated with Prop it gives at most `~~ ⟦F⟧`.
3. *It decides forcing at the β-nodes:* `(G∧H)⁰` needs "G not forced or H not
   forced", `(G⇒H)¹` at a world w' needs "G forced at w' or not". In Prop
   these are excluded middle on Props; `(G∨H)¹` needs primeness (point 1).

The only Kripke step that Prop handles well is the witness world of a refuted
implication `(G⇒H)⁰`: the generic world `w /\ ⟦G⟧`.

*A positive (non-refutational) invariant?* The natural one reads a state of
the proof as a labelled multi-conclusion sequent (hypotheses = polarity-1
literals, goals = polarity-0 literals, labels = prefixes), true when, for a
fixed world for each prefix, the hypotheses imply the disjunction of the goals.
It is false on a reachable state [checked]. For `(P∨Q) ⇒ (P∨Q)`, matrix
`{ {P¹:aV1, Q¹:aV2}, {P⁰:aa2}, {Q⁰:aa3} }` (simplified), after start and
decomposition on `P⁰:aa2` the state means
`(P∨Q)@a ⊢ P@aa2, Q@aa3`; with the only useful world `a := P \/ Q`
(and `a2, a3` adding nothing) it reads
`((P\/Q) -> P\/Q) -> ((P\/Q) -> P) \/ ((P\/Q) -> Q)`, not provable.
We did not prove that no other positive invariant exists; we found none,
and its computational content would be a conversion to a sequent proof
(any constructive proof of `⟦F⟧` from a matrix proof computes one).

### 2b. A constructive route: finite Kripke models + completeness

Three steps, each constructive:

1. **Soundness for finite Kripke models** (new, below): a checked connection
   proof of F implies `forces K root F = true` for every finite Kripke model
   K (worlds `'I_n`, a boolean preorder, boolean monotone valuation). In a
   finite model forcing is a boolean function, so every "classical" step of
   2a (choose a witness world, decide forcing) is a finite search.
2. **Finite-model completeness** of intuitionistic propositional logic,
   constructive: for every F, either an `lj` proof of F with
   `ljcheck [::] F p = true` (MesonLJ.v), or a finite model K with
   `forces K root F = false`. Known on paper: decidability by G4ip
   (Dyckhoff 1992) with countermodel extraction (Pinto & Dyckhoff 1995;
   Švejdar 2006, cited by Shillito et al., arXiv:2309.00486), or a finite
   canonical model over subformulas. **[guess]** that one of these is the
   easiest to formalise; we found no Rocq formalisation with countermodels.
   Closest: Férée & van Gool, CPP 2023 (G4ip in Coq, Pitts' interpolants, no
   countermodels as far as the abstract says); a 2026 Lean talk by Nõojärv
   (proof search with countermodels, not read).
3. **`ljcheck_sound`** (MesonLJ.v, exists, no axiom): an `lj` proof gives
   `fsem env benv F` for any Props.

Combined theorem: `conn_check F c = true -> fsem env benv F`. Case on
step 2: a countermodel contradicts step 1, a proof gives the result by step 3.
No axiom. **At use time the kernel only computes `conn_check F c`**: the
theorem is applied as a closed lemma, the decision procedure inside its proof
is never run. So the tactic checks the connection proof itself.

### 2c. The invariant of step 1 [checked on paper]

Fix a finite model K, worlds W, root w0, and assume `w0 ⊮ F`.

- *Prefixes after σJ.* Apply σJ to every prefix and map the remaining prefix
  variables to ε: prefixes become strings of prefix constants.
- *Constants as world functions.* For a prefix constant a, introduced at
  `(G⇒H)⁰:p` (or `(¬G)⁰:p`), let `f_a : W -> W` choose, when `w ⊮ G⇒H`, a
  world `w' ≥ w` with `w' ⊩ G` and `w' ⊮ H` (finite search), and `f_a w = w`
  otherwise. For the constant of an atom `A⁰:pa`, `f_a w = w`. Copies of a
  subformula share the same function: f depends only on the symbol, not on its
  Skolem arguments.
- *World of a string.* `[[ε]] = w0`, `[[s a]] = f_a [[s]]`. Since `f_a w ≥ w`,
  `[[s t]] ≥ [[s]]`. The world of a position x is `[[σJ(pre x)]]`.
- *Realised.* A signed subformula `G⁰` at x is realised when its world does
  not force G, `G¹` when it does.
- *Selection (the path p\*).* At each β-node instance, with w its world:
  `(G∧H)⁰` takes a conjunct not forced at w; `(G∨H)¹` a disjunct forced at w;
  `(G⇒H)¹:p` takes `G⁰:pV` if `[[σJ(pV)]] ⊮ G`, else `H¹:pV`.
- *Lemma (realisation).* Every position instance on p\* is realised.
  Induction down the tree: α-nodes ∧¹, ∨⁰ keep the world; ⇒⁰ and ¬⁰ move to
  `f_a w`, which realises G¹ and H⁰ because the parent is realised; ⇒¹ moves
  to `[[σJ(p) σJ(V)]] ≥ [[σJ(p)]]` where `G⇒H` is still forced (persistence),
  so the chosen child is realised; atoms: `A⁰:pa` stays at w, `A¹:pV` moves
  up, and atoms persist.
- *Lemma (connections).* A σ-complementary connection `{A⁰:p, A¹:q}` has
  `σJ(p) = σJ(q)`, so one world forces A and does not: no connection lies in
  p\*.
- *Lemma (derivations).* Exactly 1b with p\* in place of `p_s`: a proof of
  `C, M, Path` implies `¬ (Path ⊆ p* ∧ C ⊑ p*)`. The rules are those of
  nanoCoP-i (Otten 2016, Fig. 1), Otten's Lemma 1 with prefixes on the
  connections [source: Otten 2016 says correctness follows from 2011 and 2005].
- *Start* contradicts, so `w0 ⊩ F` (forcing is boolean: no excluded middle
  on Props).

Observations from this argument:

- **No admissibility check is used** in the propositional case [checked on
  paper, not found stated in the papers read]: the argument holds for any σJ
  that makes the connection prefixes equal. Wallen's condition (reduction
  ordering irreflexive) is not needed here; it is needed in first order. To
  confirm when the Rocq proof is written (it will simply not use it).
- Constants may be compared by position only (their Skolem arguments are
  irrelevant to the argument) [checked].
- ⊤/⊥: ⊥¹ is never realised, so a path through it is closed; the matrix
  encoding of ⊤/⊥ must be fixed in phase B (Otten's papers do not show it).
- Relaxed connections for decidable atoms (DESIGN-INT.md (b)) become provably
  sound in this route [checked]: with the hypotheses `A ∨ ¬A` forced at w0,
  A is decided at w0 and keeps that value above, so a realised `A⁰` and a
  realised `A¹` at different worlds contradict. Completeness of (b) is still
  open.

### 2d. The certificate (propositional)

No search in the checker: the derivation tree (start clause, decomposition
choices, extension and reduction targets as positions with a copy index), the
copies, and σJ as a finite map from prefix-variable instances (position + copy
index) to strings. The checker verifies the rules, the e-clause condition,
and `σJ(p) = σJ(q)` for each connection by string equality (no prefix
unification). nanoCoP-i's output (Otten 2021, section 3.6) has to be
translated to this form; its exact content was not checked.

## 3. First order

What changes [source: Otten 2005 Defs. 5, 7, 10, Lemma 1; Otten 2016 Table 1]:
term variables for γ positions with σQ; Skolem terms for δ positions
(`∀⁰`, `∃¹`), with arguments = term and prefix variables above them; prefix
constants Skolemized in the same way; admissibility = the reduction ordering
`(< ∪ <Q ∪ <J)⁺` is irreflexive, which with Skolem terms is the occurs check
(idempotence of `σ< ∪ σQ ∪ σJ`); the domain condition
`σJ(pre u) = σJ(pre v) ∘ q` for every term variable u and eigenvariable v in
`σQ(u)`.

Certificate, so that the checker does not search: as in 2d, plus σQ
(terms per variable instance), and either a topological order of the
positions (the checker checks that each edge of the reduction ordering goes
forward: linear) or the Skolemized terms (the checker checks idempotence).
The domain condition is a prefix test per pair. All checks are decidable.

Soundness, constructively: **blocked** [checked as far as stated]. The finite
model trick of 2b fails (no finite model property, forcing not decidable), and
the Prop model fails as in 2a. A classical Kripke proof would need excluded
middle and choice and still not land in Prop. A constructive proof would have
to compute a sequent proof (Kreitz & Schmitt 2000), i.e. be the conversion.

What remains possible:

- **Special case, reduces to item 2** [checked]: hypotheses of the form
  `forall x̄, φ` with φ quantifier free (γ positions only), goal quantifier
  free after `intros`, top-level `exists` in hypotheses destructed first.
  The certificate gives the instances; Rocq instantiates the hypotheses (as
  level 2 does); item 2 checks the propositional problem on ground atoms. This
  does not cover a ∀ under ⇒ in a hypothesis, nor `forall x, exists y`.
- Full first order: the plan of DESIGN-INT.md (untrusted conversion to a
  sequent proof, proof term checked by the kernel).

## 4. Phases, with go/no-go checkpoints

Sizes: the only measured comparison points are MesonCore.v (249 lines: clausal
form, checker, soundness), MesonLJ.v (180 lines: `lj`, `ljcheck`,
soundness) and Rtauto.v (410 lines). None contains a nested matrix, prefixes or
a completeness proof, so the sizes below are **unknown**.

**Phase A: classical non-clausal propositional.**
- Types: the matrix computed from `form` (positions = paths in the tree,
  polarity, clause/matrix nodes); a certificate type for the rules start,
  reduction, extension, decomposition (targets as positions); `ncheck`.
- Theorem: `ncheck F c = true -> fsem env benv F` under `atom_dec` (same
  hypothesis as `meson_sound_dec`), proof of 1b.
- Test: certificates written by hand for Pelletier 1-17 (or a small Elpi
  search, if one exists by then).
- **Go** if the theorem is closed with no axiom beyond `atom_dec`, and the
  e-clause/β-clause bookkeeping stays a set of decidable functions on
  positions. **No-go** if the e-clause case of Lemma 1 does not go through on
  the chosen representation after one redesign: stay with the clausal checker
  (MesonCore.v) for classical, and stop item 2 too (it reuses this proof).

**Phase B0 (paper + search, short).** Write 2c out for ⊤/⊥, copies and the
nanoCoP-i rules exactly as in Otten 2016; look for a Rocq/Lean formalisation
of finite-model completeness of intuitionistic propositional logic with
countermodels (Férée & van Gool's code, Nõojärv). **Go** to B1 in any case;
the result decides how B2 is done (reuse, port, or write).

**Phase B1: soundness for finite Kripke models.**
- Types: prefixes (strings of constant/variable instances), σJ as a finite
  map, finite models (`n`, `le : 'I_n -> 'I_n -> bool` preorder, valuation
  monotone), `forces : model -> 'I_n -> form -> bool`.
- Theorem: `iconn_check F c = true -> forall K, forces K (root K) F`.
- **Go** if closed with no axiom. **No-go** if the argument of 2c is wrong
  (for instance if admissibility turns out to be needed: then add the occurs
  check to the checker and retry once).

**Phase B2: completeness for finite models, then the combined theorem.**
- `dec F : {p | ljcheck [::] F p} + {K | ~~ forces K (root K) F}`, then
  `imeson_conn_sound : iconn_check F c = true -> fsem env benv F`.
- **Go** if closed with no axiom: meson checks intuitionistic connection
  proofs directly. **No-go** (completeness too large, judged by the user after
  B0's findings): fallback with no new soundness proof: run a conversion
  written in Gallina inside the checker and check its output with `ljcheck`.
  Soundness is then `ljcheck_sound` (exists); the conversion needs no proof,
  only tests (a wrong conversion makes the check fail, never accept).

**Phase C: first order.**
- C1 (special case of section 3): instances from the certificate,
  instantiation in Rocq, B's checker on the ground problem. **Go** if B is
  done; it is the same mechanism as level 2.
- C2 (full first order, direct): **no-go now**: no constructive argument
  found (section 3). Reopen only if one is found; otherwise DESIGN-INT.md's
  plan.

## Sources

Otten 2005 (ileanCoP, Defs. 5-10, Lemma 1), Otten 2011 (non-clausal
classical, Lemma 1, Thm 3), Otten 2016 (nanoCoP-i, Table 1, Fig. 1, Fig. 2),
read in /tmp/litcheck. From a web search only (not read):
[Férée & van Gool, CPP 2023](https://ipqcoq.github.io/cpp2023fereevangool-prepub.pdf),
[Shillito et al., arXiv:2309.00486](https://arxiv.org/pdf/2309.00486) (cites
Švejdar's G4ip countermodels),
[Nõojärv, Theory Days 2026](https://theorydays.cs.ut.ee/uploads/2026/liisi-noojarv.pdf).

## Results

### Phase A (done, 22 December 2026): go

[MesonNC.v](MesonNC.v) (358 lines: tree, checker, soundness, transfer to
Prop) and [tests/NonClausal.v](tests/NonClausal.v) (Gallina search, not
trusted, an `nmeson` test tactic, Pelletier 1-17).

- Matrix = the formula tree itself: a node is a signed subformula, a
  position the list of directions from the root; alpha nodes (∨⁰, ∧¹, ⇒⁰)
  are matrices, beta nodes (∧⁰, ∨¹, ⇒¹) clauses. Nested matrices of Otten
  are the nested binary nodes; nothing is flattened.
- Certificate `ncert`: `NTrue` (axiom on ⊤⁰/⊥¹), `NAlpha d` and `NBeta`
  (decomposition), `NConn y` (reduction and extension in one rule). The
  extension clause is **computed** by the checker, not given: walking from
  the root to `y`, the siblings at beta nodes whose direction towards `y`
  holds no literal of the active path. It is empty when `y` is on the path
  (reduction), and a subset of Otten's β-clause for each of his e-clauses
  (Def. 8 cases 1 and 2, argued on paper). All bookkeeping is boolean
  functions on positions.
- Proof: instead of a selection function chosen with `atom_dec` (1b), the
  argument is done for a **boolean valuation** `v`: the refuted path is
  computed (at a beta node, the first refuted child), so the invariant
  needs no decision on Props. Then `ex_val` builds, from `atom_dec`, a
  valuation agreeing with the atoms of the formula. The same boolean
  pattern is the one B1 needs for finite Kripke models.
- Theorems: `ncheck_beval : ncheck f t -> beval v f` (no hypothesis);
  `nmeson_sound_dec` (with `atom_dec`) and `nmeson_dec` (with `all_dec`):
  `Print Assumptions`: closed. `all_dec_atom` was factored out of
  `MesonCore.meson_dec` to share it.
- Tests: Pelletier 1-17 (Prop atoms, `classic` given as `atom_dec` in the
  test file only), Peirce on booleans and Pelletier 12 on `nat` atoms
  (closed), and a non-valid formula rejected. Whole file: about 2 s.

### Phase B0 (done, 22 December 2026)

**2c written out**, as implemented in [MesonIConn.v](MesonIConn.v).

Nodes are those of phase A. Prefix symbols (Otten 2016, Table 1, read in
/tmp/litcheck/ARQNL2016_paper1.txt), with the position of the node as the
name of the symbol:

| node | children / literal | symbol |
|---|---|---|
| `(G⇒H)⁰` at c (alpha) | `G¹`, `H⁰` | constant c for both children |
| `(G⇒H)¹` at q (beta) | `G⁰`, `H¹` | variable q for both children |
| `A⁰` at x | literal | its own constant x |
| `A¹` at x | literal | its own variable x |
| `∧`, `∨` | | none |
| `⊤⁰`, `⊥¹` | closed (`ITrue`, axiom) | |
| `⊥⁰`, `⊤¹` | inert: never in a connection | |

- *⊤/⊥ and ¬.* `¬G` is `G ⇒ ⊥`. `(G⇒⊥)⁰` gives `G¹:pa` and `⊥⁰:pa`
  (inert), which is Otten's `(¬G)⁰ ↦ M(G¹:pa)`; `(G⇒⊥)¹` gives `G⁰:pV`
  and `⊥¹:pV`, closed at once, which is `(¬G)¹ ↦ M(G⁰:pV)`. So Otten's
  rows for ¬ need no case of their own. In the model, `⊤⁰` and `⊥¹` are
  never realised (so never on the path), `⊥⁰` and `⊤¹` are realised but
  are not literals.
- *Copies.* A clause element is an *instance*: a position and a ground
  substitution (values of the prefix variables, by position). Two instances
  of the same position with different substitutions are two copies; there
  is no global σJ. A constant is named by its position only: nanoCoP-i's
  Skolem arguments `a*(V…)` are forgotten, which maps equal prefixes to
  equal prefixes, so every σ-complementary connection of nanoCoP-i stays
  one here [argued, not checked].
- *World functions.* For a constant c at `(G⇒H)⁰`: `f_c w` is a world
  `w' ≥ w` (found by `[pick]` on the finite type of worlds) forcing G and
  not H, or w if there is none; for an atom constant, `f_c w = w`. The world
  of a ground prefix is the fold of the `f_c` from w0.
- *The path* (`onK`): at a beta node, the first child realised in the world
  of the prefix of the children (for `(G⇒H)¹` this prefix includes the
  value of its variable). Realisation lemma (`realised_child`): the ⇒¹ case
  instantiates the forcing of `G⇒H` at `w` directly at the world above it;
  the ⇒⁰ case uses the witness of `f_c`.
- *The rules of nanoCoP-i (Fig. 1)* and their counterpart:
  axiom = `ITrue` / empty clause; start = the root, prefix ε;
  decomposition = `IAlpha d` / `IBeta v` (on binary nodes, nothing
  flattened; `v` is the value of the variable of a `(G⇒H)¹`);
  reduction and extension = `IConn v y sy`: `v` the value of the variable
  of the literal (polarity 1), `(y, sy)` the instance connected to, ground
  prefixes compared by string equality (no prefix unification: the
  certificate gives a ground σJ). The extension clause is computed as in
  phase A, a beta node being covered by a path literal when the literal lies
  in the direction of y **and** has the same ground prefix as `sy` at the
  children of that node. For a nanoCoP-i extension, the path literal that
  makes C2 an e-clause (Def. 2.5) is in the same copy as C2 above it, so it
  covers the beta nodes above C2 [argued, not checked].
- *Not needed* (now checked in Rocq, not only on paper): no admissibility
  (reduction ordering / occurs check), no domain condition, no regularity.
  Of the model, the proof uses: `≤` reflexive (only for the default
  `f_c w = w`) and transitive, the valuation monotone; persistence of
  forcing for compound formulas is not used.
- *Translation:* nanoi's certificates (nanoi is a port of nanoCoP-i
  that returns a certificate; nanoCoP-i's own output, Otten 2021,
  section 3.6, is not translated) are translated to `icert` by
  nano/toicheck.elpi (nano/doc/nanoi.typ).

**Literature for B2** (details in [LITERATURE.md](LITERATURE.md), section
"Constructive completeness of IPC for finite Kripke models"): no Rocq/Coq
development gives, for every propositional formula, a proof or a finite
countermodel. Closest: Hagemeier & Kirst (Coq 8.13.2, no licence file):
constructive completeness and finite model property for IEL (an extension
of IPC) by a decision procedure for a cut-free sequent calculus plus a
finite canonical model of saturated sets of subformulas; their figures:
completeness 75 + 325 lines, cut-elimination + decidability 193 + 399, on
top of natural deduction and sequent calculus. Nõojärv (Lean, 2026 talk):
proof search for IPC returning a derivation or a Kripke countermodel;
code not found.

### Phase B1 (done, 22 December 2026): go

[MesonIConn.v](MesonIConn.v) (375 lines) and [tests/IConn.v](tests/IConn.v)
(Gallina search with prefix matching, not trusted).

- `icheck_sound : icheck f t -> forall (W : finType) le val, reflexive le ->
  transitive le -> (monotone val) -> forall w, forces le val w f`;
  `Print Assumptions`: closed. The checker has no occurs check: the
  argument of 2c did not need it (first attempt, no retry).
- Tests: a certificate by hand for `A ⇒ A`; 8 intuitionistic theorems
  (syllogism, commutations, `¬¬(A∨¬A)`, de Morgan, `¬¬¬A ⇒ ¬A`, ...)
  found by the search and checked; 4 classical-only formulas (excluded
  middle, Peirce, `¬¬A ⇒ A`, `(A⇒B)∨(B⇒A)`) get no certificate from the
  search; `em_rejected`: by `icheck_sound` and a two-world model, no
  certificate of `A ∨ ¬A` is accepted (closed).
- Lemmas (23 December 2026): `IConnL` (a literal proved without being
  put on the path; it gives its value as a fact to the proof of its
  extension clause and the opposite value as a lemma fact to the elements
  after it) and `ILem` (close a literal by a fact: forced facts hold in
  the worlds above, unforced ones in the worlds below). Needed by nanoi's
  certificates: expanding the 120 lemma uses of SYJ202+1.005 did not fit
  in memory. `icheck_sound` unchanged, still closed; MesonIConn.v is now
  501 lines.

### Phase B2-A (done, 22 December 2026): no-go for a direct proof

Question: prove `icheck f t -> fsem env benv f` directly (Prop-valued
forcing, no completeness, no axiom). File: [tests/IConnProp.v](tests/IConnProp.v)
(118 lines; `Print Assumptions`: closed).

The argument of B1 was redone with Prop worlds: a world is a Prop `w`
(hypotheses assumed so far), a node with polarity 1 is realised at `w`
when `w -> G`, with polarity 0 when `(w -> G) -> R`, `R` being the
answer of the refutation (the goal at the end). Each decision of B1:

| decision in B1 | with Prop worlds | lemma |
|---|---|---|
| witness world of `(G⇒H)⁰` (`pick`) | avoided: the world `w /\ G` | `imp0_step` |
| first realised child of `(G∧H)⁰` | avoided: excluded middle relative to `R` (`((X \/ (X -> R)) -> R) -> R`, intuitionistic) | `em_R`, `and0_step` |
| first realised child of `(G⇒H)¹` | avoided, same way | `imp1_step` |
| connection | same world, gives `R` | `conn_step` |
| first realised child of `(G∨H)¹` | only when the world is the actual context (`True`), by case | `or1_root` |
| the same at any other world | **blocked**: the step `(w -> X \/ Y) -> (((w -> X) \/ (w -> Y)) -> R) -> R` is equivalent to Dummett's law `(A -> B) \/ (B -> A)` | `or1_step_dummett` |
| `⊥¹` never realised | blocked as a local step: a Prop world may explode (`w -> False` for `w := False`) | `bot1_step_false` |

Dummett's law is not intuitionistic: `dummett_rejected` shows, with
`icheck_sound` and a three-world model, that no certificate of it is
accepted (and Rocq cannot prove it, by the same model).

Smallest example: `(A ∨ B) ⇒ (B ∨ A)`. The hypothesis `(A ∨ B)¹` lives in
the world of the root implication, `w = A ∨ B`, which is a hypothesis, not
the actual context: from `w -> A ∨ B` no child can be chosen. Two accepted
certificates (`or_comm_hyp_first`, `or_comm_goal_first`):
- hypothesis first: `IBeta` on `(A ∨ B)¹`, both children connected;
  this is exactly the blocked step;
- goal first: `B⁰`, extension into `(A ∨ B)¹`, then `A¹` closed against
  `A⁰`. A proof-term induction that follows the certificate would here
  commit to the right disjunct `B` before the case split on `A ∨ B`,
  which fails in the case `A`: the certificate order is not a sequent
  proof order (the positive invariant of 2a fails for the same reason).

Introducing the hypotheses of the outermost implications first makes
their world the actual context and handles this example, but not a
disjunction in a world created later, e.g. `((A∨B ⇒ B∨A) ⇒ C) ⇒ C`
(certificate found by the search of tests/IConn.v; there `A ∨ B` lives
in the world `((A∨B⇒B∨A)⇒C) /\ (A∨B)`). Making the step go through in
general needs prime worlds (a world that contains `X ∨ Y` must contain
`X` or `Y`), i.e. building a canonical model: that is the completeness
of B2, not a direct proof.

Not proved: that no other direct argument exists. What is checked is that
the B1 argument read in Prop fails exactly at `(G∨H)¹` (and `⊥¹`) in a
hypothetical world, and that the goal-first certificate rules out a
proof-term induction in the certificate order.

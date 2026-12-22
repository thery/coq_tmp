# Intuitionistic epistemic logic in Rocq and mathcomp

This directory proves the meta-theory of intuitionistic epistemic logic (IEL):
cut elimination, decidability, completeness and the finite model property.
It is a transcription of the Coq development of Hagemeier and Kirst.
It is written with the [Mathematical Components](https://math-comp.github.io/)
library: finite types, boolean reflection and permutation lemmas, plus
generic rule tables.
It is about 45% of the size of the original (section 5 says where).

## Contents

1. [Background](#1-background)
2. [Results](#2-results)
3. [Organisation](#3-organisation)
4. [What mathcomp brings](#4-what-mathcomp-brings)
5. [Size](#5-size)
6. [Building and checking](#6-building-and-checking)

## 1. Background

### IEL in a few lines

IEL was proposed by Artemov and Protopopescu.
It is intuitionistic propositional logic with one more connective, `K s`,
read "s is known".
Intuitionistically, a proof of `s` is a way to know `s`.
So IEL has two principles:

- **co-reflection** `s ⊃ K s`: what is proved is known;
- **intuitionistic reflection** `K s ⊃ ¬ ¬ s`: what is known cannot be false.

Both logics have the distribution `K (s ⊃ t) ⊃ K s ⊃ K t`.
The weaker logic IEL⁻ (intuitionistic belief) has co-reflection but not
intuitionistic reflection.

Formulas are an inductive type [form](forms.v#L30).
Natural deduction is [nd D G s](nd.v#L34): from the context `G`, derive `s`,
in IEL⁻ (`D = minus`) or IEL (`D = normal`).
Here is co-reflection, read bottom-up: introduce the implication, then `K`,
then use the hypothesis ([co_reflection](Examples.v#L45)).

```coq
Example co_reflection D : nd D [::] (p ⊃ K p).
Proof. by apply/ndII/ndKpos/ndA/mem_head. Qed.
```

The formula `¬ K ⊥` ("falsity is not known") holds in IEL
([not_K_bot](Examples.v#L53)) but not in IEL⁻.
A one-world Kripke model where no world is seen by `K` shows it
([not_K_bot_minus](Examples.v#L65)).

```coq
Example not_K_bot_minus : ~ nd minus [::] (¬ K ⊥).
```

### The original development

> C. Hagemeier and D. Kirst, *Constructive and Mechanised Meta-Theory of
> Intuitionistic Epistemic Logic*, Logical Foundations of Computer Science
> (LFCS 2022), LNCS 13137, pp. 90–111, and its extended version
> *Constructive and Mechanised Meta-Theory of IEL and Similar Modal Logics*.
> Coq development: <https://github.com/uds-psl/intuitionistic-epistemic-logic>,
> branch `extension` (Coq 8.13).

The earlier proofs of these results (Artemov and Protopopescu; Krupski;
Su and Sano) use classical reasoning.
Hagemeier and Kirst redo them constructively.
They decide derivability first, from a cut-free sequent calculus.
Decidability then makes the Lindenbaum construction constructive on finite
contexts.
They apply the same method to the classical modal logics K, KT and KD.

Every result of their development has a counterpart here.
It has the same name when it is one of the names of their `summary.v`
(table in [COMPARISON.md](COMPARISON.md)).
Their admitted lemmas (in kt.v and kd.v) are proved here.
Their code is described below, not copied.

## 2. Results

The table lists the main results, one per line:

- **theorem**: its Rocq name, a link to the line where it is proved;
- **file**: where it is;
- **statement**: what it says, in words;
- **paper**: the number of the same result in Hagemeier and Kirst's
  paper (extended version); "–" when the paper has no numbered statement
  for it.

The statements use three judgements, all for a context `G` (a list of
hypotheses) and a formula `s`:

- [nd D G s](nd.v#L34): `s` is derivable from `G` in natural deduction;
- [gen D G s](sc.v#L80): `s` is derivable from `G` in the sequent
  calculus;
- [entails D G s](models.v#L66): `s` is true in every world of every
  Kripke model where all of `G` is true.

`D` chooses the logic: `normal` for IEL, `minus` for the weaker IEL⁻.
No theorem uses an axiom: for each, `Print Assumptions` answers
"Closed under the global context".

| theorem | file | statement | paper |
|---|---|---|---|
| **Natural deduction and models** | | | |
| [form_eq_dec](forms.v#L85) | forms.v | equality of formulas is decidable | Lemma 4 |
| [eval_monotone](models.v#L73) | models.v | forcing is monotone along the order of the model | Lemma 7 |
| [soundness](models.v#L90) | models.v | `nd D G s` implies `entails D G s` | Lemma 8 |
| [ndConsistent](models.v#L132) | models.v | `⊥` is not derivable | Lemma 9 |
| [StrongCompleteness](classical.v#L161) | classical.v | under excluded middle, completeness for any theory | Theorem 10 |
| [st2lem](classical.v#L199) | classical.v | completeness for any theory implies excluded middle | Theorem 42 |
| [fenum2MP](classical.v#L227) | classical.v | completeness for enumerable theories implies Markov's principle | Theorem 44 |
| **Sequent calculus and decision** | | | |
| [genhW](sc.v#L208) | sc.v | weakening, at the same height | Lemma 11 |
| [inversionAnd](sc.v#L566) | sc.v | inversion of the left rule of `∧`, at the same height | Lemma 12 |
| [gen_cut](sc.v#L300) | sc.v | cut is admissible | Theorem 13 |
| [ndgen_iff](sc.v#L455) | sc.v | `nd D G s` iff `gen D G s` | Theorem 14 |
| [disjunction_ND](sc.v#L468) | sc.v | if `⊢ s ∨ t` then `⊢ s` or `⊢ t` | Corollary 16 |
| [genP](decide.v#L142) | decide.v | the sequent calculus is decided by a boolean | Theorem 21 |
| [ndP](decide.v#L146) | decide.v | natural deduction is decided by a boolean | Corollary 22 |
| [ielgm_nd](perm.v#L217) | perm.v | the multiset calculus is natural deduction | – |
| [cutElim](perm.v#L336) | perm.v | cut in the multiset calculus | – |
| **Completeness and finite models** | | | |
| [Lindenbaum_wf](fmp.v#L145) | fmp.v | a context that does not derive `A` extends to a world | Lemma 28 |
| [truth_lemma](fmp.v#L203) | fmp.v | in the canonical model, forcing is membership | Lemma 31 |
| [completeness](fmp.v#L256) | fmp.v | `entails D G s` implies `nd D G s`, constructively | Theorem 32 |
| [canonicalFinite](fmp.v#L274) | fmp.v | the canonical model is finite | Theorem 35 |
| [ielHasFmp](fmp.v#L288) | fmp.v | IEL and IEL⁻ have the finite model property | Corollary 36 |
| [reflectionAdmissible](fmp.v#L350) | fmp.v | from `⊢ K s` infer `⊢ s` | § 6.2 |
| [completeness](semcut.v#L222) | semcut.v | the cut-free calculus is complete | Theorem 37 |
| [semaCut](semcut.v#L233) | semcut.v | every natural deduction has a cut-free derivation | Theorem 38 |
| [semaCut'](semcut.v#L237) | semcut.v | cut is admissible, by the semantics | Corollary 39 |
| **Classical modal logics K, KT, KD** | | | |
| [gk3cW](gk3c.v#L181) | gk3c.v | weakening for K | Lemma 45 |
| [inversionIL](gk3c.v#L302) | gk3c.v | inversion of the left rule of `⊃` for K | Lemma 46 |
| [cutElimination](gk3c.v#L451) | gk3c.v | cut is admissible for K | Theorem 47 |
| [gk3cP](gk3c.v#L532) | gk3c.v | the sequent calculus of K is decided by a boolean | Theorem 51 |
| [gk3cCut_iff_ndc](ndc.v#L321) | ndc.v | sequents with one succedent are natural deductions of K | Corollary 50 |
| [ndcP](ndc.v#L327) | ndc.v | natural deduction for K is decided by a boolean | Corollary 52 |
| [completeness](ndc.v#L494) | ndc.v | K is complete for all Kripke models | Theorem 59 |
| [gk3c_equi_lk](lk.v#L283) | lk.v | the multiset calculus of K is the set calculus | – |
| [completeness](hilbert.v#L425) | hilbert.v | if derivability is decidable, KT (KD) is complete for reflexive (serial) models | Theorems 60, 61 |
| **Miscellaneous** | | | |
| [embedding](misc.v#L146) | misc.v | IEL embeds into intuitionistic propositional logic | – |
| [CF](misc.v#L230) | misc.v | the Church–Fitch knowability paradox | – |

## 3. Organisation

### Layers

The files form four layers.

- **Generic**: [rules.v](rules.v) knows calculi, not formulas.
  [forms.v](forms.v) gives the formulas of IEL.
- **IEL**: natural deduction and models, then the sequent calculus and its
  decision procedure, then completeness.
- **K, KT, KD**: the classical modal logics, on rules.v only.
- **Miscellaneous**: embeddings and paradoxes.

A file imports another one only when it uses it or is proved equivalent to
it.

```
IEL:    forms, rules → nd → models → classical
                       nd → sc → decide → fmp, semcut   (with models)
                            sc → perm
                       nd → misc
K:      forms, rules → gk3c → ndc, lk
KT/KD:         rules → hilbert
```

Each subsection below follows the same template: purpose, main
definitions, main theorems, example.

### forms.v

- **Purpose**: the formulas of IEL and of intuitionistic propositional
  logic.
- **Definitions**: [form](forms.v#L30), [subf](forms.v#L122) (immediate
  subformulas), [unK](forms.v#L158) (a context followed by its unboxed
  formulas, used by the right rule of `K`).
- **Theorems**: [form_eq_dec](forms.v#L85), [decode_surj](forms.v#L119)
  (formulas are enumerable), [subf_ind](forms.v#L131) (induction through
  immediate subformulas).
- **Example**: [unK_example](Examples.v#L21).

### rules.v

- **Purpose**: calculi as rule tables, and Lindenbaum extensions, once for
  all logics.
- **Definitions**: [derivable](rules.v#L70), [derivh](rules.v#L74)
  (derivations of bounded height), [liftable](rules.v#L101), the least fixed
  point [Lfix](rules.v#L217), finite sets of a list [rep](rules.v#L310), the
  structure [lcalc](rules.v#L350) of classical calculi and its finite type of
  worlds [mcTheory](rules.v#L492).
- **Theorems**: [derivableP](rules.v#L90) (derivable iff derivable at some
  height), [derivh_lift](rules.v#L108) (transport of a derivation along a
  relation), [rule_ind](rules.v#L161) (induction on derivations),
  [LfixP](rules.v#L227) (the fixed point decides derivability).
- **Example**: [toy_derivable](Examples.v#L29), a toy calculus where 0 is
  an axiom and `n.+1` follows from `n`.

### nd.v

- **Purpose**: natural deduction for IEL and IEL⁻, on contexts and on
  theories.
- **Definitions**: [nd](nd.v#L34), [ndT](nd.v#L51) (a theory derives what a
  finite part of it derives).
- **Theorems**: [nd_trans](nd.v#L64) (to a larger context, or from IEL⁻ to
  IEL), [ndKKrupski](nd.v#L237) (Krupski's rule for `K` is admissible),
  [Lindenbaum](nd.v#L352) (prime extension up to double negation),
  [ielmReducesIEL](nd.v#L528) (IEL is IEL⁻ plus `¬ K ⊥`).
- **Example**: [int_reflection](Examples.v#L49).

### models.v

- **Purpose**: Kripke semantics and soundness.
- **Definitions**: [model](models.v#L32) (worlds, an order `cogn`, a
  relation `verif` for `K`), forcing [evalK](models.v#L49),
  [entails](models.v#L66), [set_model](models.v#L138) (the shape of the two
  finite canonical models).
- **Theorems**: [eval_monotone](models.v#L73), [soundness](models.v#L90),
  [ndConsistent](models.v#L132).
- **Example**: [not_K_bot_minus](Examples.v#L65).

### classical.v

- **Purpose**: completeness for arbitrary theories, and what it costs.
- **Definitions**: [LEM](classical.v#L27),
  [strongCompleteness](classical.v#L175), [MP](classical.v#L208).
- **Theorems**: [StrongCompleteness](classical.v#L161) (under excluded
  middle, a hypothesis, not an axiom), [st2lem](classical.v#L199),
  [fenum2MP](classical.v#L227).
- **Example**: [completeness_needs_lem](Examples.v#L73).

### sc.v

- **Purpose**: the cut-free sequent calculus of IEL and cut elimination.
- **Definitions**: the rule tables [rshapes](sc.v#L51) and
  [lshapes](sc.v#L61), the calculus [gen](sc.v#L80) and its version with
  heights [genh](sc.v#L81).
- **Theorems**: [gen_ind](sc.v#L106) (induction), [genW](sc.v#L212),
  [gen_cut](sc.v#L300), [ndgen_iff](sc.v#L455),
  [disjunction_ND](sc.v#L468), [genh_inv](sc.v#L549) (all height-preserving
  inversions at once).
- **Example**: [co_reflection_sc](Examples.v#L82), a derivation built rule
  by rule.

Cut elimination is an induction through the immediate subformulas
([subf_ind](forms.v#L131)), then [rule_ind](rules.v#L161) on the two
derivations ([cut_right](sc.v#L272)).
No heights are needed.

### decide.v

- **Purpose**: decision of IEL.
- **Definitions**: the subformulas [U](decide.v#L52) of the input, the
  booleans [genb](decide.v#L138) and [ndb](decide.v#L139).
- **Theorems**: [closedU](decide.v#L93) (the rules stay in the
  subformulas), [genP](decide.v#L142), [ndP](decide.v#L146),
  [nd_stable](decide.v#L150) (`~ ~ nd D G s -> nd D G s`).
- **Example**: [decide_use](Examples.v#L98).

### perm.v

- **Purpose**: the multiset sequent calculus of IEL (contexts up to
  permutation).
- **Definitions**: [IELGM](perm.v#L33), and [IELGMd](perm.v#L52) with
  heights.
- **Theorems**: [ielgmd_iff](perm.v#L152) (it is `gen` at the same height),
  [ielgm_nd](perm.v#L217), [cutElim](perm.v#L336).
- **Example**: [int_reflection_ms](Examples.v#L102).

### fmp.v

- **Purpose**: constructive completeness and the finite model property.
- **Definitions**: worlds are consistent, prime, closed sets of
  subformulas ([wf](fmp.v#L107), [cworld](fmp.v#L113)), the
  [canonical_model](fmp.v#L140), [finiteModelProperty](fmp.v#L269).
- **Theorems**: [truth_lemma](fmp.v#L203), [completeness](fmp.v#L256),
  [canonicalFinite](fmp.v#L274), [ielHasFmp](fmp.v#L288),
  [reflectionAdmissible](fmp.v#L350) (by adding a new root to a
  countermodel).
- **Example**: [completeness_use](Examples.v#L106),
  [reflection_use](Examples.v#L110).

### semcut.v

- **Purpose**: semantic cut elimination, after Su and Sano.
- **Definitions**: worlds are pairs of a set of subformulas and a formula
  it does not derive ([wf](semcut.v#L76), [sworld](semcut.v#L80)).
- **Theorems**: [completeness](semcut.v#L222) (of the cut-free calculus),
  [semaCut](semcut.v#L233), [semaCut'](semcut.v#L237).
- **Example**: [int_reflection_cutfree](Examples.v#L114).

### gk3c.v

- **Purpose**: the classical modal logic K as a two-sided sequent
  calculus.
- **Definitions**: the rule tables [kleft](gk3c.v#L43) and
  [kright](gk3c.v#L53), the calculus [gk3c](gk3c.v#L68).
- **Theorems**: [gk3cW](gk3c.v#L181), [gk3ch_inv](gk3c.v#L290) (one lemma for
  the six inversions, such as [inversionIL](gk3c.v#L302)),
  [cutElimination](gk3c.v#L451), [gk3cP](gk3c.v#L532).
- **Example**: [K_distr](Examples.v#L120), the distribution axiom
  `K (p ⊃ q), K p ⊢ K q`.

### ndc.v

- **Purpose**: classical natural deduction for K, and its completeness.
- **Definitions**: [ndc](ndc.v#L40), [kmodel](ndc.v#L334),
  [entailsK](ndc.v#L358), the [canonical](ndc.v#L416) model.
- **Theorems**: [gk3cCut_iff_ndc](ndc.v#L321), [ndcP](ndc.v#L327),
  [completeness](ndc.v#L494).
- **Example**: [excluded_middle](Examples.v#L130).

### lk.v

- **Purpose**: the multiset calculus G3K of Negri and von Plato.
- **Definitions**: [lshapes](lk.v#L181) (a rule of gk3c on a focused
  principal formula), [lkh](lk.v#L188), [lk](lk.v#L189).
- **Theorems**: [lkh_iff](lk.v#L279) (it is gk3c at the same height),
  [gk3c_equi_lk](lk.v#L283), [inversionAR1](lk.v#L437),
  [cutElimination'](lk.v#L491).
- **Example**: [K_distr_lk](Examples.v#L139).

### hilbert.v

- **Purpose**: Hilbert systems for KT and KD, in one file where the logic
  is a parameter.
- **Definitions**: [laxiom](hilbert.v#L80) (the modal axiom of the logic),
  [prf](hilbert.v#L84).
- **Theorems**: [deduction_thm](hilbert.v#L136),
  [completeness](hilbert.v#L425) (under the hypothesis `prf_dec` that
  derivability is decidable, as in the original).
- **Example**: [axiom_T](Examples.v#L147).

### misc.v

- **Purpose**: IEL in type theory and in IPC, and two paradoxes of
  knowledge.
- **Definitions**: [translate](misc.v#L50) (`K` read as inhabitation), the
  embedding [emb](misc.v#L97) into IPC.
- **Theorems**: [ndCorrect](misc.v#L64), [embedding](misc.v#L146),
  [CF](misc.v#L230) (Church–Fitch), [pc3](misc.v#L256) (Percival).
- **Example**: [co_reflection_ipc](Examples.v#L153).

### Examples.v

The examples of this README, one block per file, in the order above.

## 4. What mathcomp brings

### Finite types for the worlds

The worlds of a canonical model are sets of subformulas with a boolean
property.
In mathcomp they are a subtype of a finite type, so they form a finite type
at once.
Finiteness of the model ([canonicalFinite](fmp.v#L274)) is then two lines:

```coq
Lemma canonicalFinite D G A : finiteModel (canonical_model D G A).
Proof.
exists #|cworld D G A|, enum_val => w; exists (enum_rank w).
by rewrite enum_rankK; split; apply: subxx.
Qed.
```

Hagemeier and Kirst build the list of candidate worlds and filter it with
boolean checks, in about a hundred lines.

### Boolean reflection and fixed points for decision

A decision procedure is a boolean with a `reflect` view
([ndP](decide.v#L146)).
A case analysis on derivability is then a case analysis on a boolean
([decide_use](Examples.v#L98)):

```coq
Lemma ndP D G s : reflect (nd D G s) (ndb D G s).

Example decide_use D G s : nd D G s \/ ~ nd D G s.
Proof. by case: (ndP D G s); [left|right]. Qed.
```

The boolean is a least fixed point, mathcomp's `fixset`, written once for
all calculi ([Lfix](rules.v#L217)):

```coq
Definition fstep (X : {set T}) :=
  [set t : T | has (all (fun p => code p \in X)) (prems (f t))].

Definition Lfix := fixset fstep.
```

Hagemeier and Kirst instantiate a fixed-point library on lists, with a
decidability instance for each rule.
In the same way, countability of formulas uses mathcomp's `GenTree` in one
line ([forms.v](forms.v#L82)), where they have an 800-line file of generic
trees.

### Rule tables and one induction principle

A calculus is data: for each sequent, the premises of the rules that
conclude it.
The left rules of IEL are a table indexed by the principal formula
([lshapes](sc.v#L61)):

```coq
Definition lshapes u a : seq (seq premise) :=
  match a with
  | Var _ => if u == a then [:: [::]] else [::]
  | ⊥ => [:: [::]]
  | s ⊃ t => [:: [:: ([::], true, Some s); ([:: t], true, None)]]
  | s ∧ t => [:: [:: ([:: s; t], true, None)]]
  | s ∨ t => [:: [:: ([:: s], true, None); ([:: t], true, None)]]
  | K _ => [::]
  end.
```

A premise `(L, b, o)` adds the formulas `L` to the context (unboxed when
`b` is false) and has succedent `o` (`None`: unchanged).
Heights, induction and transport along a relation come from rules.v.
Weakening is one transport ([genW](sc.v#L212)):

```coq
Lemma genW G O s : gen G s -> {subset G <= O} -> gen O s.
Proof. by move=> H GO; apply: derivable_lift liftable_sub _ H. Qed.
```

All the height-preserving inversions are instances of one lemma
([genh_inv](sc.v#L549), and [gk3ch_inv](gk3c.v#L290) for K).
Hagemeier and Kirst define each calculus as an inductive type with one
constructor per rule, and a second one with heights.
Each structural lemma is then an induction with one case per constructor.

### Multiset calculi by translation

A multiset calculus is proved equal to the set calculus at the same height
([ielgmd_iff](perm.v#L152)):

```coq
Lemma ielgmd_iff n G a : IELGMd n G a <-> genh normal n G a.
```

Weakening, contraction, inversion and cut then come from the set calculus,
and mathcomp's `perm_eq` lemmas handle the permutations.
The same is done for K ([lkh_iff](lk.v#L279)).
Hagemeier and Kirst prove the structural properties again for each multiset
calculus, about 2400 lines, with a permutation solver.

## 5. Size

`coqwc` lines, specification/proof, comments excluded.
Theirs: branch `extension`, without `summary.v` and without the PslBase
library they use.
Ours: without mathcomp and without Examples.v.

| component | theirs | | ours | |
|---|---|---|---|---|
| syntax, countability | forms.v, gentree.v | 477/554 | forms.v | 118/48 |
| generic rules, Lindenbaum | (PslBase, not counted) | – | rules.v | 189/198 |
| natural deduction | nd.v | 183/418 | nd.v | 149/214 |
| models, soundness | models.v | 45/51 | models.v | 46/51 |
| classical completeness, LEM, MP | modelsClassicalCompleteness.v, modelsMPCompleteness.v | 137/401 | classical.v | 71/95 |
| sequent calculus, decision | decidability.v | 192/399 | sc.v, decide.v | 197/317 |
| multiset calculus IEL | permutationScIEL.v, structuralProperties.v, Permutations.v | 301/1358 | perm.v | 91/157 |
| completeness, FMP | constructiveCompleteness.v | 106/426 | fmp.v | 92/167 |
| semantic cut elimination | semanticCutElimination.v | 47/188 | semcut.v | 59/103 |
| K: sequent calculus | decidabilityK.v | 116/362 | gk3c.v | 131/260 |
| K: ND, completeness | completenessK.v, modelsK.v | 255/593 | ndc.v | 114/243 |
| K: multiset calculus | permutationSCforK.v | 123/644 | lk.v | 145/181 |
| KT, KD | kt.v, kd.v | 296/629 | hilbert.v | 141/162 |
| misc | embeddingCoq.v, embeddingIPC.v, finiteness.v, percival.v, toolbox.v | 152/171 | misc.v | 93/87 |
| **total** | 23 files | **2430/6194 (8624)** | 15 files | **1636/2283 (3919)** |

The total is about 45% of theirs.
Most of the difference is in the multiset calculi (translated, not proved
again), countability (`GenTree`), the merged KT/KD file and the finite
types of worlds.
The models and the IEL sequent calculus with its decision procedure are
about the same size as theirs.
The history of the cleaning passes, with before/after excerpts, is in
[CLEANING.md](CLEANING.md).

## 6. Building and checking

Requirements: Rocq 9.1 and mathcomp.
The files are listed in `_RocqProject`, with the logical name
`EpistemicLogic`.
From this directory:

```
make
```

To check that the main theorems use no axiom, compile a file such as

```coq
From EpistemicLogic Require Import forms rules nd models classical sc decide perm.
From EpistemicLogic Require Import fmp semcut gk3c ndc lk hilbert misc.
Print Assumptions sc.gen_cut.
Print Assumptions fmp.completeness.
Print Assumptions fmp.ielHasFmp.
Print Assumptions classical.st2lem.
Print Assumptions ndc.completeness.
Print Assumptions hilbert.completeness.
```

Each answers `Closed under the global context`.
Excluded middle in classical.v and the decidability of the Hilbert systems
in hilbert.v are hypotheses of the theorems, not axioms.
The directory contains no `Admitted` and no `Axiom`.

# Intuitionistic epistemic logic in Rocq and mathcomp, after Hagemeier & Kirst

This directory is a transcription, in the style of the
[Mathematical Components](https://math-comp.github.io/) library, of the Coq
development of

> C. Hagemeier and D. Kirst, *Constructive and Mechanised Meta-Theory of
> Intuitionistic Epistemic Logic*, Logical Foundations of Computer Science
> (LFCS 2022), LNCS 13137, pp. 90–111, and its extended version
> *Constructive and Mechanised Meta-Theory of IEL and Similar Modal Logics*.
> Coq development: <https://github.com/uds-psl/intuitionistic-epistemic-logic>,
> branch `extension` (Coq 8.13).

Their repository has no licence (only the permutation solver they reuse is
BSD).  This transcription is therefore a **private comparison copy, not to
be published**; below their code is described, not copied.

The README is written for a reader who knows a little Rocq and a little
logic.  Every Rocq snippet below that is not an excerpt of a file is checked
in [Examples.v](Examples.v).

Contents:

1. [What IEL is](#1-what-iel-is)
2. [What Hagemeier and Kirst proved](#2-what-hagemeier-and-kirst-proved)
3. [What this transcription is](#3-what-this-transcription-is)
4. [A tour of the files](#4-a-tour-of-the-files)
5. [Sizes](#5-sizes)
6. [Building and checking](#6-building-and-checking)

## 1. What IEL is

Intuitionistic epistemic logic (IEL), proposed by Artemov and Protopopescu,
is intuitionistic propositional logic with one more connective, `K s`, read
"s is known".  Intuitionistically, a proposition is true when we have a
proof of it, and a proof is a way to know it.  So IEL has

- **co-reflection** `s ⊃ K s`: what is true (proved) is known;
- **intuitionistic reflection** `K s ⊃ ¬ ¬ s`: what is known cannot be
  false.

Classical epistemic logic has the opposite reflection `K s ⊃ s`; IEL
rejects it.  The weaker logic IEL⁻ (intuitionistic belief) has
co-reflection but not intuitionistic reflection.  Both logics also have the
distribution `K (s ⊃ t) ⊃ K s ⊃ K t`.

In Rocq the formulas are an inductive type
([form](forms.v#L30)), with notations `⊥`, `s ⊃ t`, `s ∧ t`, `s ∨ t`,
`¬ s` (that is `s ⊃ ⊥`):

```coq
Inductive form :=
| K of form | Imp of form & form | And of form & form | Or of form & form
| Bot | Var of nat.
```

Derivations are given by natural deduction, [nd D G s](nd.v#L34): from
the context `G` (a list of formulas), derive `s`, in IEL⁻ (`D = minus`) or
IEL (`D = normal`).  Co-reflection is a three-step derivation:

```
  p ⊢ p          (ndA: p is in the context)
  p ⊢ K p        (ndKpos: what is derived is known)
  ⊢ p ⊃ K p      (ndII: implication introduction)
```

which reads in Rocq, bottom-up ([co_reflection](Examples.v#L36)):

```coq
Example co_reflection D : nd D [::] (p ⊃ K p).
Proof. by apply/ndII/ndKpos/ndA/mem_head. Qed.
```

Intuitionistic reflection needs the rule of IEL, `ndIntRefl`
([int_reflection](Examples.v#L40)):

```coq
Example int_reflection : nd normal [::] (K p ⊃ ¬ ¬ p).
Proof. by apply/ndII/ndIntRefl/ndA/mem_head. Qed.
```

A consequence is `¬ K ⊥` ("falsity is not known"), true in IEL but not
in IEL⁻.  The semantics explains why.  A Kripke model
([model](models.v#L33)) has worlds, an order `cogn` (more is proved later)
and a relation `verif` (`K s` holds at `w` when `s` holds at every world
`verif`-seen from `w`).  In a model with a single world and an empty
`verif`, `K ⊥` holds vacuously, so `¬ K ⊥` fails, and soundness gives
([not_K_bot_minus](Examples.v#L56)):

```coq
Example not_K_bot_minus : ~ nd minus [::] (¬ K ⊥).
```

IEL models must have a `verif`-successor at every world, and this one is
not an IEL model.

## 2. What Hagemeier and Kirst proved

The literature on IEL (Artemov and Protopopescu; Krupski; Su and Sano)
uses classical reasoning, notably the Lindenbaum construction of maximal
theories.  Hagemeier and Kirst redo it **constructively**, in Coq:

- a cut-free sequent calculus `gen`, equivalent to natural deduction,
  with cut elimination proved syntactically;
- **decidability** of IEL from the sequent calculus, by a fixed point over
  the finitely many sequents made of subformulas;
- with decidability, the Lindenbaum construction becomes constructive on
  finite contexts: **completeness** for Kripke models and the **finite
  model property**, with no axiom;
- completeness for arbitrary theories is **equivalent to excluded
  middle**, and for enumerable theories it implies **Markov's
  principle**;
- semantic cut elimination (after Su and Sano), admissibility of the
  reflection rule (from `⊢ K s` infer `⊢ s`), the disjunction property;
- the same method for the classical modal logics **K**, **KT** and **KD**
  (sequent calculus, natural deduction, Hilbert systems, completeness),
  and multiset versions of the sequent calculi.

## 3. What this transcription is

Every result of their development has a counterpart here, under the same
name when it is one of the 57 names of their `summary.v`
(table in [COMPARISON.md](COMPARISON.md)).  Their admitted lemmas
(in kt.v and kd.v) are proved.  Nothing is assumed: the main theorems are
closed under the global context (section 6).  What changes is the style.

**Finite types instead of lists of candidates.**  mathcomp has finite
types (`finType`) and finite sets (`{set T}`).  The worlds of a canonical
model are the sets of subformulas with some boolean property, a subtype of
a finite type: they form a finite type at once.  Their development builds
the list of candidate worlds and filters it with boolean checks, about a
hundred lines.  Here the finiteness of the model
([canonicalFinite](fmp.v#L274)) is two lines:

```coq
Lemma canonicalFinite D G A : finiteModel (canonical_model D G A).
Proof.
exists #|cworld D G A|, enum_val => w; exists (enum_rank w).
by rewrite enum_rankK; split; apply: subxx.
Qed.
```

**Boolean reflection.**  A decision procedure is a boolean with a
`reflect` view, so that a case analysis on derivability is a case
analysis on a boolean ([ndP](decide.v#L146),
[decide_use](Examples.v#L83)):

```coq
Lemma ndP D G s : reflect (nd D G s) (ndb D G s).

Example decide_use D G s : nd D G s \/ ~ nd D G s.
Proof. by case: (ndP D G s); [left|right]. Qed.
```

Where they instantiate a fixed-point library (PslBase `FCI`) with a
decidability instance per rule, here the fixed point is mathcomp's
`fixset` on a finite type, once for all calculi ([LfixP](rules.v#L227)).
Countability of formulas, an 800-line file of generic trees in their
development, is mathcomp's `GenTree` and one line ([forms.v](forms.v#L82)).

**Rule tables and one induction principle.**  Their sequent calculus is
an inductive type with eleven constructors, and a second inductive with
twelve for derivations with heights; each structural lemma (weakening,
inversion, ...) is an induction with one case per constructor.  Here a
calculus is *data*: a function from a sequent to the premises of the
rules that conclude it ([rules.v](rules.v#L133)).  The left rules of IEL
are a table indexed by the principal formula ([lshapes](sc.v#L61)):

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
`b` is false) and has succedent `o` (`None`: unchanged).  Derivability,
derivations of bounded height, the induction principle
([rule_ind](rules.v#L161)) and the transport of a derivation along a
relation ([derivh_lift](rules.v#L108)) are written once.  Weakening is then
one transport ([liftable_sub](sc.v#L200), [genW](sc.v#L212)):

```coq
Lemma genW G O s : gen G s -> {subset G <= O} -> gen O s.
Proof. by move=> H GO; apply: derivable_lift liftable_sub _ H. Qed.
```

and all the height-preserving inversions are instances of one lemma
([genh_inv](sc.v#L549), [inversionAnd](sc.v#L566)).  The same file
rules.v serves for K ([gk3c.v](gk3c.v#L43), where one lemma
[gk3ch_inv](gk3c.v#L290) gives the six inversions) and for the multiset
calculus of K ([lk.v](lk.v#L182)).  A toy calculus shows the interface
([toy](Examples.v#L17)): 0 is an axiom and `n.+1` follows from `n`.

```coq
Definition toy (n : nat) : seq (seq nat) :=
  if n is m.+1 then [:: [:: m]] else [:: [::]].
Example toy_derivable n : derivable toy n.
```

**Cut elimination by subformula induction.**  Their cut elimination is a
lexicographic induction on the size of the cut formula and the heights of
the derivations.  Here it is an induction through the immediate
subformulas ([subf_ind](forms.v#L131)), then [rule_ind](rules.v#L161) on
the two derivations ([cut_right](sc.v#L272), [gen_cut](sc.v#L300)); no
heights are needed.

**Multiset calculi by translation.**  Their multiset calculi (contexts up
to permutation) come with about 2400 lines of structural proofs and a
permutation solver.  Here the multiset calculus with heights is proved
equal to the set calculus at the same height
([ielgmd_iff](perm.v#L152), [lkh_iff](lk.v#L280)); weakening,
contraction, inversion and cut follow, and mathcomp's `perm_eq` lemmas
replace the solver.

**One file for KT and KD.**  Their kt.v and kd.v are two near copies; here
the logic is a parameter of one file ([laxiom](hilbert.v#L80)).

## 4. A tour of the files

The files read top-down; each one imports only mathcomp, the generic
rules.v, and the files it builds on.  A logic file imports another logic
file only when it is proved equivalent to it (sc.v and nd.v, perm.v and
sc.v, ndc.v/lk.v and gk3c.v); the completeness files fmp.v and semcut.v
use the sequent calculus and its decision procedure.

```
IEL:   forms, rules ─> nd ─> models ─> classical
                        nd ─> sc ─> decide ─> fmp, semcut  (also models)
                              sc ─> perm
                        nd ─> misc
K:     forms, rules ─> gk3c ─> ndc, lk
KT/KD:        rules ─> hilbert
```

Precisely (`A: B C` means A requires B and C):

```
forms     : mathcomp
rules     : mathcomp
nd        : forms rules
models    : forms rules nd
classical : forms nd models
sc        : forms rules nd
decide    : forms rules nd sc
perm      : forms rules nd sc
fmp       : forms rules nd models sc decide
semcut    : forms rules nd models sc decide
gk3c      : forms rules
ndc       : forms rules gk3c
lk        : forms rules gk3c
hilbert   : rules
misc      : forms nd
Examples  : forms rules nd models sc decide fmp gk3c ndc hilbert
```

### Syntax and generic rules

**[forms.v](forms.v)** — formulas of IEL and of IPC, decidable equality
([form_eq_dec](forms.v#L85)), enumeration
([decode_surj](forms.v#L119)), unboxing of a context
([unK](forms.v#L158): `G` followed by the `s` with `K s` in `G`, the
context of the premise of the right rule for `K`), subformulas and
[subf_ind](forms.v#L131).

**[rules.v](rules.v)** — the logic-free part.  Calculi as rule tables:
[derivable](rules.v#L70), heights [derivh](rules.v#L74) and
[derivableP](rules.v#L90) (derivable iff derivable at some height),
[liftable](rules.v#L101) relations and [derivh_lift](rules.v#L108),
induction [rule_ind](rules.v#L161), decision by a least fixed point
[LfixP](rules.v#L227)/[Lfix_code](rules.v#L245).  Finite sets of a list
([rep](rules.v#L310), `ctx`).  Two Lindenbaum extensions:
[CExtend](rules.v#L363) for a classical calculus given as an
[lcalc](rules.v#L350) structure, with its finite type of maximal
consistent sets [mcTheory](rules.v#L492), and [IExtend](rules.v#L572)
for intuitionistic calculi.  Example: [toy](Examples.v#L17).

### Natural deduction and semantics

**[nd.v](nd.v)** — natural deduction [nd](nd.v#L34) for contexts and
[ndT](nd.v#L51) for theories (a theory derives what a finite part of it
derives).  [nd_trans](nd.v#L64) moves a derivation to a larger context or
from IEL⁻ to IEL; [ielmReducesIEL](nd.v#L528): IEL is IEL⁻ plus the axiom
`¬ K ⊥`; [ndKKrupski](nd.v#L237): Krupski's rule for `K` is admissible;
[Lindenbaum](nd.v#L352): the Lindenbaum extension of a theory, prime up
to double negation; [IELKBot](nd.v#L403), [t7](nd.v#L484): sample
derivations.  Examples: [co_reflection](Examples.v#L36),
[int_reflection](Examples.v#L40).

**[models.v](models.v)** — Kripke [model](models.v#L33)s, forcing
[evalK](models.v#L50), monotonicity [eval_monotone](models.v#L74),
[soundness](models.v#L91), [ndConsistent](models.v#L133) (`⊥` is not
derivable), and [set_model](models.v#L139), the shape shared by the two
finite canonical models.  Example: [not_K_bot_minus](Examples.v#L56).

**[classical.v](classical.v)** — strong completeness for arbitrary
theories under excluded middle ([StrongCompleteness](classical.v#L162),
with a canonical model of prime theories and its
[truth_lemma](classical.v#L126)); conversely strong completeness implies
excluded middle ([st2lem](classical.v#L200)), and its restriction to
enumerable theories implies Markov's principle
([fenum2MP](classical.v#L228)).  Excluded middle is a hypothesis, never
an axiom.

### Sequent calculus and decision

**[sc.v](sc.v)** — the cut-free sequent calculus [gen](sc.v#L80), given by
the tables [rshapes](sc.v#L51) and [lshapes](sc.v#L61); its rules
`genV` .. `genKB` (for instance [genIL](sc.v#L163)) and the induction
[gen_ind](sc.v#L106); weakening [genW](sc.v#L212); cut
[gen_cut](sc.v#L300); [ndgen_iff](sc.v#L455): the sequent calculus and
natural deduction derive the same sequents;
[disjunction_ND](sc.v#L468): if `⊢ s ∨ t` then `⊢ s` or `⊢ t`;
height-preserving inversion [genh_inv](sc.v#L549).  Examples:
[co_reflection_sc](Examples.v#L67) (a derivation built with the rules),
[disj](Examples.v#L79).

**[decide.v](decide.v)** — the sequents over the subformulas
[U](decide.v#L52) of the input are a finite type, closed under the rules
([closedU](decide.v#L93)); the least fixed point of rules.v decides them:
[genP](decide.v#L142), [ndP](decide.v#L146), hence
[nd_stable](decide.v#L150) (`~ ~ nd D G s -> nd D G s`).  Example:
[decide_use](Examples.v#L83).

**[perm.v](perm.v)** — a multiset sequent calculus [IELGM](perm.v#L33)
(contexts up to permutation), equal to `gen` at the same height
([ielgmd_iff](perm.v#L152)), hence equivalent to natural deduction
([ielgm_nd](perm.v#L217)) and closed under cut
([cutElim](perm.v#L336)).

### Completeness and finite models

**[fmp.v](fmp.v)** — constructive completeness: worlds are the consistent,
prime, deductively closed sets of subformulas ([wf](fmp.v#L107),
[cworld](fmp.v#L113)), a finite type; [truth_lemma](fmp.v#L203);
[completeness](fmp.v#L256) (`entails D G s -> nd D G s`);
[canonicalFinite](fmp.v#L274); the finite model property
[ielHasFmp](fmp.v#L288); the reflection rule
[reflectionAdmissible](fmp.v#L350) (`⊢ K s` gives `⊢ s`), by adding a new
root to a countermodel.  Example: [completeness_use](Examples.v#L87).

**[semcut.v](semcut.v)** — semantic cut elimination: the cut-free calculus
is complete ([completeness](semcut.v#L222)), so natural deductions have
cut-free derivations ([semaCut](semcut.v#L233)) and cut is admissible
([semaCut'](semcut.v#L237)), without the syntactic proof of sc.v.  Worlds
are pairs of a set of subformulas and a formula it does not derive
([wf](semcut.v#L76)).

### Classical modal logics K, KT, KD

**[gk3c.v](gk3c.v)** — K as a two-sided sequent calculus
[gk3c](gk3c.v#L68) with tables [kleft](gk3c.v#L43) and
[kright](gk3c.v#L53); weakening [gk3cW](gk3c.v#L181); one inversion
lemma [gk3ch_inv](gk3c.v#L290) (instances such as
[inversionIL](gk3c.v#L302)); [cutElimination](gk3c.v#L451); decision
[gk3cP](gk3c.v#L532).  Example: [K_distr](Examples.v#L97), the
distribution axiom `K (p ⊃ q), K p ⊢ K q`.

**[ndc.v](ndc.v)** — classical natural deduction for K
[ndc](ndc.v#L40); [gk3cCut_iff_ndc](ndc.v#L321): `A ⊢ s` in gk3c iff
`ndc A s`; decision [ndcP](ndc.v#L327); `ndc` is declared a classical
calculus ([ndc_lcalc](ndc.v#L374)), which gives the worlds of the
canonical model; [completeness](ndc.v#L494) for all Kripke models.
Example: [excluded_middle](Examples.v#L107).

**[lk.v](lk.v)** — the multiset calculus G3K of Negri and von Plato, a
rule of gk3c on a focused principal formula ([lshapes](lk.v#L182));
[lkh_iff](lk.v#L280): it is gk3c at the same height, hence
[gk3c_equi_lk](lk.v#L284), inversions such as
[inversionAR1](lk.v#L438) and cut ([cutElimination'](lk.v#L492)).  The
first sections prove structural properties of any two-sided relation,
the right-hand ones from the left-hand ones by exchanging the sides
([undupR](lk.v#L106)).

**[hilbert.v](hilbert.v)** — Hilbert systems [prf](hilbert.v#L84) for KT
and KD, the logic being a parameter ([laxiom](hilbert.v#L80)): the
[deduction_thm](hilbert.v#L136) and [completeness](hilbert.v#L425) for
reflexive (KT) or serial (KD) models, under the hypothesis that
derivability is decidable ([prf_dec](hilbert.v#L305)), as in the
original.  Example: [axiom_T](Examples.v#L120).

### Miscellaneous

**[misc.v](misc.v)** — IEL in type theory: a derivation gives a function
between the type-theoretic readings, `K` read as inhabitation
([ndCorrect](misc.v#L65)); the embedding [emb](misc.v#L98) of IEL into
IPC ([embedding](misc.v#L147)); finiteness notions; the Church–Fitch
knowability paradox ([CF](misc.v#L231)) and Percival's criticism
([pc3](misc.v#L257)).

**[Examples.v](Examples.v)** — the examples of this README.

## 5. Sizes

`coqwc` lines, specification/proof, comments excluded.  Theirs: branch
`extension`, without `summary.v` and without the PslBase library they use;
ours: without mathcomp and without Examples.v.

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

The total is about 45% of theirs.  Most of the difference is in the
multiset calculi (translated rather than re-proved), countability
(mathcomp's `GenTree`), the merged KT/KD file and the finite types of
worlds.  The models and the IEL sequent calculus with its decision
procedure are about the same size as theirs.  The history of the cleaning
passes, with before/after excerpts, is in [CLEANING.md](CLEANING.md).

## 6. Building and checking

From this directory (Rocq 9.1, mathcomp; the files are listed in
`_RocqProject` with the logical name `EpistemicLogic`):

```
make
```

builds everything.  To check that
the main theorems use no axiom, compile a file such as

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

Each answers `Closed under the global context`.  (Excluded middle in
classical.v and the decidability of the Hilbert systems in hilbert.v are
hypotheses of the theorems, not axioms.)  The directory contains no
`Admitted` and no `Axiom`.

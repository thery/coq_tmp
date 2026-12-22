(* Strong completeness for theories, LEM and MP.

   Transcription in mathcomp style of the files modelsClassicalCompleteness.v
   and modelsMPCompleteness.v of C. Hagemeier and D. Kirst, "Constructive
   and Mechanised Meta-Theory of IEL and Similar Modal Logics" (Coq
   development, github uds-psl/intuitionistic-epistemic-logic, branch
   extension).  Private comparison copy, not to be published.

   Strong completeness for arbitrary theories holds under LEM
   ([StrongCompleteness]) and implies it ([st2lem]); for enumerable theories
   it implies Markov's principle ([fenum2MP]).  LEM is a hypothesis of the
   theorems, never an axiom.

   Definitions:
         mcTheory D == the worlds of the canonical model: deductively
                       closed, consistent, prime theories
     canonical_model D DN == the canonical model, under double negation
                             elimination DN *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Meson Require Import iel_forms iel_nd iel_models.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Implicit Types (T : theory) (D : dtype) (M : model).

Definition LEM := forall P : Prop, P \/ ~ P.
Definition DN := forall P : Prop, ~ ~ P -> P.

(* Excluded middle gives double negation elimination. *)
Lemma LEM2DN : LEM -> DN.
Proof. by move=> lem P nnP; case: (lem P) => // /nnP. Qed.

Section Canonical.

Variables (D : dtype) (dn : DN).

Record mcTheory := MkMcTheory {
  mcT : form -> Prop;
  Ttheory : dedClosed D mcT;
  consistentT : ~ mcT ⊥;
  prime : is_prime D mcT }.

Coercion mcT : mcTheory >-> Funclass.

Implicit Types (A B : mcTheory) (G : theory).

(* The Lindenbaum extension is consistent. *)
Lemma max_consistent G phi : ~ ndT D G phi -> ~ maxT D G phi ⊥.
Proof. by move=> H /ndtA/ndtE/(does_not_derive H). Qed.

(* The Lindenbaum extension is prime, under DN. *)
Lemma max_prime G phi : ~ ndT D G phi -> is_prime D (maxT D G phi).
Proof.
move=> H s t Hst; apply: dn => nP.
by apply: (maxprime H (s := s) (t := t)) => /(_ Hst).
Qed.

(* The Lindenbaum extension of a theory not deriving [phi]. *)
Definition lindenBaumTheory G phi (H : ~ ndT D G phi) : mcTheory :=
  MkMcTheory (fun s => maxIsTheory H) (max_consistent H) (max_prime H).

(* The extension contains the theory. *)
Lemma lindenBaumTheorySubset G phi (H : ~ ndT D G phi) :
  exists A : mcTheory, subset G A.
Proof. by exists (lindenBaumTheory H); apply: max_subset. Qed.

(* A world derives exactly its elements. *)
Lemma deductionGamma A s : ndT D A s <-> A s.
Proof. by split=> [/Ttheory|/ndtA]. Qed.

(* A world contains a disjunction iff it derives a disjunct. *)
Lemma world_canonical_disjunction A s t :
  A (s ∨ t) <-> ndT D A s \/ ndT D A t.
Proof.
split=> [/deductionGamma/prime//|[]]; first by move/(ndtDIL t)/Ttheory.
by move/(ndtDIR s)/Ttheory.
Qed.

(* Verification is included in the order of worlds. *)
Lemma verif_cogn A B : (forall s, A (K s) -> B s) -> subset A B.
Proof. by move=> AB s /ndtA/ndtKpos/Ttheory/AB. Qed.

Definition canonical_model : model :=
  @Model mcTheory (fun A B => subset A B) (fun A B => forall s, A (K s) -> B s)
    (fun A k => A (Var k)) (fun A s => id)
    (fun A1 A2 A3 H12 H23 s Hs => H23 s (H12 s Hs))
    (fun k A B AB => AB (Var k)) verif_cogn
    (fun A1 A2 A3 H12 H23 s Hs => H23 s (H12 _ Hs)).

End Canonical.

(* The canonical IEL model satisfies the IEL constraint. *)
Lemma canonicalIEL (dn : DN) : isIEL (canonical_model normal).
Proof.
move=> w; have nB : ~ ndT normal (unbox w) ⊥.
  move=> /modalShiftingLemma HK; apply: (@consistentT normal w).
  by apply: Ttheory; apply: ndtIE HK; apply/nd_ndT/ndT_empty/IELKBot.
by exists (lindenBaumTheory dn nB) => s Hs; apply: max_subset.
Qed.

Section Completeness.

Variables (D : dtype) (dn : DN).

(* Truth lemma: a world forces exactly its elements. *)
Lemma truth_lemma s (A : world (canonical_model D)) : evalK s A <-> A s.
Proof.
elim: s A => [a IHa|a IHa b IHb|a IHa b IHb|a IHa b IHb||k] A /=.
- split=> [H|HK B AB]; last exact/IHa/AB.
  apply: dn => nK; have nA : ~ ndT D (unbox A) a.
    by move=> /modalShiftingLemma/deductionGamma.
  have /IHa HA := H (lindenBaumTheory dn nA) (@max_subset _ _ _).
  by apply: (does_not_derive nA); apply: ndtA.
- split=> [H|Hab B AB /IHa Ha]; last first.
    by apply/IHb/Ttheory; apply: ndtIE (ndtA (AB _ Hab)) (ndtA Ha).
  apply: dn => nI; have nA : ~ ndT D (consT a A) b by move/ndtII/Ttheory.
  pose B := lindenBaumTheory dn nA.
  have AB : subset A B by move=> u Hu; apply: max_subset; right.
  have /IHb HB : evalK b (B : world (canonical_model D)).
    by apply: H AB _; apply/IHa/max_subset; left.
  by apply: (does_not_derive nA); apply: ndtA.
- split=> [[/IHa Ha /IHb Hb]|Hab].
    exact/Ttheory/(ndtCI (ndtA Ha) (ndtA Hb)).
  split; first by apply/IHa/Ttheory; apply: ndtCEL (ndtA Hab).
  by apply/IHb/Ttheory; apply: ndtCER (ndtA Hab).
- split=> [[/IHa Ha|/IHb Hb]|/world_canonical_disjunction[]/deductionGamma].
  + exact/Ttheory/ndtDIL/ndtA.
  + exact/Ttheory/ndtDIR/ndtA.
  + by move/IHa; left.
  + by move/IHb; right.
- by split=> // /(consistentT).
- by [].
Qed.

(* The canonical_model model satisfies the constraint of D. *)
Lemma canonical_constraint : model_constraint D (canonical_model D).
Proof. by case: D => //; apply: canonicalIEL. Qed.

End Completeness.

(* Strong completeness, under LEM. *)
Lemma StrongCompleteness D T s : LEM -> entailsT D T s -> ndT D T s.
Proof.
move=> /LEM2DN dn H; apply: (dn) => nT.
pose A := lindenBaumTheory dn nT.
have /(truth_lemma dn) HA : evalK s (A : world (canonical_model D)).
  apply: H (canonical_constraint D dn) _ _ => u Tu.
  exact/(truth_lemma dn)/max_subset.
by apply: (does_not_derive nT); apply: ndtA.
Qed.

(* Implication elimination in a model. *)
Lemma evalKimp M s t (w : world M) :
  evalK s w -> evalK (s ⊃ t) w -> evalK t w.
Proof. by move=> Hs /(_ w (cogn_refl _) Hs). Qed.

(* Knowledge elimination along [verif]. *)
Lemma evalKdistr M s (w w' : world M) :
  evalK (K s) w -> verif w w' -> evalK s w'.
Proof. by move=> H /H. Qed.

(* Soundness for the theory of a context. *)
Lemma ndSoundIELCtx D G s : nd D G s -> entailsT D (ctx2thy G) s.
Proof. by move=> /ndTEq; apply: ndSound. Qed.

(* Soundness for theories. *)
Lemma ndSoundIEL D T s : ndT D T s -> entailsT D T s.
Proof. exact: ndSound. Qed.

Section CompletenessLEM.

Variable D : dtype.

Definition strongCompleteness := forall T s, entailsT D T s -> ndT D T s.
Definition falsityStable := forall T, ~ ~ ndT D T ⊥ -> ndT D T ⊥.

(* Semantic inconsistency is stable. *)
Lemma entailmentBotDN T : ~ ~ entailsT D T ⊥ -> entailsT D T ⊥.
Proof. by move=> nnE M HM w Hw; apply: nnE => /(_ M HM w Hw). Qed.

(* Strong completeness makes inconsistency stable. *)
Lemma st2fs : strongCompleteness -> falsityStable.
Proof.
move=> sc T nnT; apply/sc/entailmentBotDN => nE.
by apply: nnT => /ndSound.
Qed.

(* Stability of inconsistency implies LEM. *)
Lemma fstab2LEM : falsityStable -> LEM.
Proof.
move=> fs P; have [[|a L] HL H] : ndT D (fun _ => P \/ ~ P) ⊥.
- by apply: fs => nT; apply: (@wm P) => HP; apply/nT/ndtA.
- by case: (ndConsistent H).
- exact: HL a (mem_head _ _).
Qed.

(* Strong completeness implies LEM. *)
Theorem st2lem : strongCompleteness -> LEM.
Proof. by move=> /st2fs; apply: fstab2LEM. Qed.

End CompletenessLEM.

Section CompletenessEnumerableMP.

Variable D : dtype.

Definition MP := forall f : nat -> bool, ~ ~ (exists n, f n) -> exists n, f n.

Definition enumerable T :=
  exists f : nat -> option form, forall s, T s -> exists n, f n = Some s.

Definition falsityEnumStable :=
  forall T, enumerable T -> ~ ~ ndT D T ⊥ -> ndT D T ⊥.

Definition strongEnumerableCompleteness :=
  forall T s, enumerable T -> entailsT D T s -> ndT D T s.

(* Strong enumerable completeness makes inconsistency stable. *)
Lemma ste2fs : strongEnumerableCompleteness -> falsityEnumStable.
Proof.
move=> sc T eT nnT; apply/sc/entailmentBotDN => // nE.
by apply: nnT => /ndSound.
Qed.

(* Strong enumerable completeness implies Markov's principle. *)
Lemma fenum2MP : strongEnumerableCompleteness -> MP.
Proof.
move=> sc f nnf; pose T s := exists2 n, f n & s = decode n ∧ ¬ decode n.
have [[|a L] HL H] : ndT D T ⊥.
- apply: ste2fs => // [|nT].
    exists (fun n => Some (decode n ∧ ¬ decode n)) => s [n _ ->].
    by exists n.
  apply: nnf => -[n fn]; apply: nT; apply: (ndtIE (s := decode n)).
    by apply: (ndtCER (s := decode n)); apply: ndtA; exists n.
  by apply: (ndtCEL (t := ¬ decode n)); apply: ndtA; exists n.
- by case: (ndConsistent H).
- by have [n fn _] := HL a (mem_head _ _); exists n.
Qed.

End CompletenessEnumerableMP.

Definition stable T := forall s, ~ ~ T s -> T s.

(* The Lindenbaum extension has stable membership. *)
Lemma Lindenbaum_stable D T phi : ~ ndT D T phi -> stable (maxT D T phi).
Proof.
move=> nT s nnS; have [n En] := decode_surj s; exists n.+1; right.
rewrite En; split=> // H; apply: nnS => -[k Hk].
have sub : subset (consT s (maxnT D T phi n)) (maxnT D T phi (maxn n k)).
  move=> u [->|Hu]; first by apply: maxn_subset_ij Hk; rewrite leq_maxr.
  by apply: maxn_subset_ij Hu; rewrite leq_maxl.
exact: (does_not_derive_i nT (ndtW H sub)).
Qed.

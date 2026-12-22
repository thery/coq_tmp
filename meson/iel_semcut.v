(* Semantic cut elimination for the sequent calculus of IEL and IEL^-
   (after Su and Sano): the cut-free sequent calculus is complete for the
   Kripke semantics, hence closed under cut.

   Transcription in mathcomp style of the file semanticCutElimination.v of
   C. Hagemeier and D. Kirst, "Constructive and Mechanised Meta-Theory of
   IEL and Similar Modal Logics" (Coq development, github uds-psl/
   intuitionistic-epistemic-logic, branch extension).  Private comparison
   copy, not to be published.

   The worlds are the pairs of a set of subformulas and a subformula that
   the set does not derive in the sequent calculus, while every other
   subformula is either in the set or makes it derive the formula: a
   finite type.  Nothing here uses the syntactic cut elimination of
   iel_sc.v.

   Definitions:
         wf D p == the pair p is a world
       sworld D == the worlds of the canonical model
          thy w == the context of the world w
           wB w == the formula that the world w does not derive
   canonical_model D == the canonical model on the subformulas of A0, s0 *)

From mathcomp Require Import all_boot.
From Meson Require Import iel_forms iel_rules iel_nd iel_models.
From Meson Require Import iel_sc iel_decide.
From Meson Require Import iel_fmp.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Implicit Types (D : dtype) (G O L : seq form) (s t u A B C : form).

Section ExtendGen.

Variable D : dtype.

Local Notation extend := (extend (genb D)).
Local Notation extend_does_not_derive := (extend_does_not_derive (genP D)).

(* Every formula of the list is in the extension or makes it derive the
   excluded formula. *)
Lemma extend_disjunction L O A B : ~ gen D O A -> B \in L ->
  B \in extend O A L \/ gen D (B :: extend O A L) A.
Proof.
move=> nA; elim: L => //= a L IH; rewrite inE /single_extend.
case/predU1P=> [->|/IH[BE|HB]].
- by case: genP => [|_]; [right|left; rewrite mem_head].
- by case: genP => _; left; rewrite ?inE BE ?orbT.
case: genP => _; right => //; apply: (genW HB) => v.
by rewrite !inE => /orP[->|->]; rewrite ?orbT.
Qed.

(* An extension is prime for the formulas of the list. *)
Lemma extend_locally_prime L O A B C : ~ gen D O A ->
  B ∨ C \in extend O A L -> B \in L -> C \in L ->
  B \in extend O A L \/ C \in extend O A L.
Proof.
move=> nA BC /(extend_disjunction nA)[|HB]; first by left.
move=> /(extend_disjunction nA)[|HC]; first by right.
by case: (extend_does_not_derive (L := L) nA); apply: genOL BC HB HC.
Qed.

End ExtendGen.

Section Canonical.

Variables (D : dtype) (A0 : seq form) (s0 : form).

Local Notation U := (U A0 s0).
Local Notation S := (seq_sub U).
Local Notation rep := (rep U).
Local Notation ctx := (ctx (U := U)).
Local Notation extend := (extend (genb D)).

Definition wf (p : {set S} * S) :=
  ~~ genb D (ctx p.1) (\val p.2) &&
  [forall a : S, (a \in p.1) || genb D (\val a :: ctx p.1) (\val p.2)].

Definition sworld : finType := {p : {set S} * S | wf p}.

Definition thy (w : sworld) := ctx (\val w).1.
Definition wB (w : sworld) := \val (\val w).2.

(* A world does not derive its formula. *)
Lemma Tgood (w : sworld) : ~ gen D (thy w) (wB w).
Proof. by have /andP[/genP] := valP w. Qed.

(* A world is made of subformulas. *)
Lemma Tsubs (w : sworld) : {subset thy w <= U}.
Proof. by move=> v /mapP[x _ ->]; apply: valP. Qed.

(* Every subformula is in a world or makes it derive its formula. *)
Lemma Tlcons (w : sworld) A : A \in U ->
  A \in thy w \/ gen D (A :: thy w) (wB w).
Proof.
move=> AU; have /andP[_ /forallP/(_ (SeqSub AU))] := valP w.
by rewrite -[A]/(\val (SeqSub AU)) -mem_ctx => /orP[|/genP]; [left|right].
Qed.

Definition canonical_model : model.
Proof.
apply: (@Model sworld (fun w1 w2 => (\val w1).1 \subset (\val w2).1)
  (fun w1 w2 => {subset unK (thy w1) <= thy w2})
  (fun w k => Var k \in thy w)).
- by move=> w; apply: subxx.
- by move=> w1 w2 w3; apply: subset_trans.
- by move=> k w1 w2 /ctx_sub; apply.
- by move=> w1 w2 H; apply: sub_ctx => v Hv; apply/H/unK_sub.
- by move=> w1 w2 w3 /ctx_sub/unK_incl H1 H2 v /H1/H2.
Defined.

(* The extension of a context of subformulas is a world. *)
Lemma Lindenbaum_wf G A (AU : A \in U) : {subset G <= U} -> ~ gen D G A ->
  wf (rep (extend G A U), SeqSub AU).
Proof.
move=> GU nA; have EU := extend_locally_subset (Pb := genb D) (A := A) GU.
have E := ctx_repE EU; apply/andP; split.
  apply/genP => /genW H; apply: (extend_does_not_derive (genP D) (L := U) nA).
  by apply: H => v; rewrite E.
apply/forallP => a; rewrite inE.
case: (extend_disjunction nA (valP a)) => [->//|H]; apply/orP; right.
by apply/genP; apply: (genW H) => v; rewrite /= !inE E.
Qed.

Definition Lindenbaum G A (H : {subset G <= U}) (AU : A \in U)
  (H' : ~ gen D G A) : sworld := exist wf _ (Lindenbaum_wf AU H H').

(* The context of the Lindenbaum world is the extension. *)
Lemma thy_Lindenbaum G A H AU H' :
  thy (@Lindenbaum G A H AU H') =i extend G A U.
Proof. exact/ctx_repE/extend_locally_subset. Qed.

(* The formula of the Lindenbaum world is the excluded formula. *)
Lemma wB_Lindenbaum G A H AU H' : wB (@Lindenbaum G A H AU H') = A.
Proof. by []. Qed.

(* The Lindenbaum world contains the context. *)
Lemma Lindenbaum_sub G A H AU H' : {subset G <= thy (@Lindenbaum G A H AU H')}.
Proof. by move=> v /extend_subset; rewrite thy_Lindenbaum; apply. Qed.

(* The Lindenbaum world does not derive the excluded formula. *)
Lemma Lindenbaum_gen G A H AU H' : ~ gen D (thy (@Lindenbaum G A H AU H')) A.
Proof. exact: (@Tgood (Lindenbaum H AU H')). Qed.

(* The unboxed formulas of a world are subformulas. *)
Lemma unK_sub_U (w : sworld) : {subset unK (thy w) <= U}.
Proof.
move=> v; rewrite unK_in_iff => /orP[/Tsubs //|/Tsubs/subfU]; apply.
exact: mem_head.
Qed.

(* The conjuncts of a conjunction of a world are in the world. *)
Lemma mctheory_conjucntion (w : sworld) A B :
  A ∧ B \in thy w -> A \in thy w /\ B \in thy w.
Proof.
move=> AB; have /subfU sub := Tsubs AB.
have aU : A \in U by apply/sub/mem_head.
have bU : B \in U by apply: sub; rewrite !inE eqxx orbT.
split; [case: (@Tlcons w _ aU) => // H|case: (@Tlcons w _ bU) => // H];
  case: (@Tgood w); apply: genAL AB _; apply: (genW H) => v;
  by rewrite !inE => /orP[->|->]; rewrite ?orbT.
Qed.

(* A world is prime. *)
Lemma mctheory_disjunction (w : sworld) A B :
  A ∨ B \in thy w -> A \in thy w \/ B \in thy w.
Proof.
move=> AB; have /subfU sub := Tsubs AB.
have aU : A \in U by apply/sub/mem_head.
have bU : B \in U by apply: sub; rewrite !inE eqxx orbT.
case: (@Tlcons w _ aU) => [|HA]; first by left.
case: (@Tlcons w _ bU) => [|HB]; first by right.
by case: (@Tgood w); apply: genOL AB HA HB.
Qed.

(* Truth lemma: the formulas of a world are forced there, and those that
   it does not derive are not. *)
Lemma truth_lemma x : x \in U -> forall t : world canonical_model,
  (x \in thy t -> evalK x t) /\ (~ gen D (thy t) x -> ~ evalK x t).
Proof.
elim: x => [a IHa|a IHa b IHb|a IHa b IHb|a IHa b IHb||k] xU w /=;
  have /subfU sub := xU.
- have aU : a \in U by apply/sub/mem_head.
  split=> [Ka w' ww'|nK H].
    by apply: (proj1 (IHa aU w')); apply/ww'; rewrite unK_in_iff Ka orbT.
  have na : ~ gen D (unK (thy w)) a by move=> /genKI.
  apply: (proj2 (IHa aU (Lindenbaum (@unK_sub_U w) aU na))).
    exact: Lindenbaum_gen.
  by apply: H; apply: Lindenbaum_sub.
- have aU : a \in U by apply/sub/mem_head.
  have bU : b \in U by apply: sub; rewrite !inE eqxx orbT.
  split=> [ab w' /ctx_sub ww' Ha|nab H].
    case: (@Tlcons w' _ bU) => [/(proj1 (IHb bU w'))//|HB].
    exfalso; apply: (proj2 (IHa aU w') _ Ha) => Hb; apply: (@Tgood w').
    exact: genIL (ww' _ ab) Hb HB.
  have aGU : {subset a :: thy w <= U}.
    by move=> v; rewrite inE => /predU1P[->|/Tsubs].
  have nb : ~ gen D (a :: thy w) b by move=> /genIR.
  apply: (proj2 (IHb bU (Lindenbaum aGU bU nb))); first exact: Lindenbaum_gen.
  apply: H; first by apply: sub_ctx => v Hv; apply/Lindenbaum_sub/sub_cons.
  by apply: (proj1 (IHa aU _)); apply/Lindenbaum_sub/mem_head.
- have aU : a \in U by apply/sub/mem_head.
  have bU : b \in U by apply: sub; rewrite !inE eqxx orbT.
  split=> [/mctheory_conjucntion[/(proj1 (IHa aU w)) Ha /(proj1 (IHb bU w))]|
           nab [Ha Hb]] //.
  case: (genP D (thy w) a) => [Ga|/(proj2 (IHa aU w))//].
  case: (genP D (thy w) b) => [Gb|/(proj2 (IHb bU w))//].
  exact/nab/genAR.
- have aU : a \in U by apply/sub/mem_head.
  have bU : b \in U by apply: sub; rewrite !inE eqxx orbT.
  split=> [/mctheory_disjunction[/(proj1 (IHa aU w))|/(proj1 (IHb bU w))]|
           nab [Ha|Hb]]; [by left|by right| |].
    case: (genP D (thy w) a) => [Ga|/(proj2 (IHa aU w))//].
    exact/nab/genOR1.
  case: (genP D (thy w) b) => [Gb|/(proj2 (IHb bU w))//].
  exact/nab/genOR2.
- by split=> [Hb|_ []]; apply: (@Tgood w); apply: genF.
- by split=> // + Hk; apply; apply: genV.
Qed.

(* The canonical models of IEL have [verif]-successors. *)
Lemma are_iel_models : D = normal -> isIEL canonical_model.
Proof.
move=> ED w; have nB : ~ gen D (unK (thy w)) ⊥.
  by move=> /genKI/(genKB (wB w) ED); apply: Tgood.
have bU : ⊥ \in U.
  apply: (@subfU A0 s0 (K ⊥)); last exact: mem_head.
  by apply: scl_incl'; rewrite !inE eqxx orbT.
by exists (Lindenbaum (@unK_sub_U w) bU nB); apply: Lindenbaum_sub.
Qed.

(* Completeness of the sequent calculus for subformulas of the input. *)
Lemma completeness' O A : A \in U -> {subset O <= U} -> entails D O A ->
  gen D O A.
Proof.
move=> AU OU H; apply: gen_stable => nA.
have HM : model_constraint D canonical_model.
  by case ED: D => //; apply: are_iel_models.
apply: (proj2 (truth_lemma AU (Lindenbaum OU AU nA))).
  exact: Lindenbaum_gen.
apply: H HM _ _ => v vO; apply: (proj1 (truth_lemma (OU _ vO) _)).
exact: Lindenbaum_sub.
Qed.

End Canonical.

(* The cut-free sequent calculus is complete. *)
Lemma completeness D O A : entails D O A -> gen D O A.
Proof.
apply: (@completeness' D O A); first by apply: scl_incl'; rewrite mem_head.
by move=> v vO; apply: scl_incl'; rewrite !inE vO !orbT.
Qed.

(* The sequent calculus is sound. *)
Lemma soundnessGen D G A : gen D G A -> entails D G A.
Proof. by move=> /gen2nd; apply: soundness. Qed.

(* Semantic cut elimination: natural deduction derivations have cut-free
   sequent derivations. *)
Lemma semaCut D G A : nd D G A -> gen D G A.
Proof. by move=> /soundness; apply: completeness. Qed.

(* Cut is admissible in the sequent calculus, semantically. *)
Lemma semaCut' D G A B : gen D G A -> gen D (A :: G) B -> gen D G B.
Proof.
move=> /gen2nd HA /gen2nd HB; apply/semaCut/(ndIE (ndII HB) HA).
Qed.

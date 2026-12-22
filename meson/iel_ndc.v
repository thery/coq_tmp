(* The classical modal logic K: natural deduction, its agreement with the
   sequent calculus, decidability, Kripke semantics and completeness.

   Transcription in mathcomp style of the file completenessK.v of
   C. Hagemeier and D. Kirst, "Constructive and Mechanised Meta-Theory of
   IEL and Similar Modal Logics" (Coq development, github uds-psl/
   intuitionistic-epistemic-logic, branch extension).  Private comparison
   copy, not to be published.

   The worlds of the canonical model are the maximal consistent prime sets
   of subformulas of the input and of their negations: a finite type.

   Definitions:
        ndc A s == natural deduction for K
       ndcb A s == its decision procedure
         neg B == the negations of the formulas of B
       kmodel == the Kripke models for K
   entailsK A s == s holds in every world of every model where A holds
   negateAll L == the formulas of L and their negations *)

From mathcomp Require Import all_boot.
From Meson Require Import iel_forms iel_rules iel_gk3c.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Implicit Types (A B L : seq form) (s t u : form).

(* Inclusions between explicit contexts. *)
Local Ltac subs := let H := fresh in move=> H;
  rewrite /= ?(inE, mem_cat) in H *; repeat (case/orP: H => H);
  by rewrite H ?orbT.

Inductive ndc : seq form -> form -> Prop :=
| ndcA A s : s \in A -> ndc A s
| ndcC A s : ndc (¬ s :: A) ⊥ -> ndc A s
| ndcII A s t : ndc (s :: A) t -> ndc A (s ⊃ t)
| ndcIE A s t : ndc A (s ⊃ t) -> ndc A s -> ndc A t
| ndcAI A s t : ndc A s -> ndc A t -> ndc A (s ∧ t)
| ndcAE A s t u : ndc A (s ∧ t) -> ndc [:: s, t & A] u -> ndc A u
| ndcOIL A s t : ndc A s -> ndc A (s ∨ t)
| ndcOIR A s t : ndc A t -> ndc A (s ∨ t)
| ndcOE A s t u : ndc A (s ∨ t) -> ndc (s :: A) u -> ndc (t :: A) u ->
    ndc A u
| ndcNec A s : ndc [::] s -> ndc A (K s)
| ndcKD A s t : ndc A (K (s ⊃ t)) -> ndc A (K s ⊃ K t).

(* Assumptions are derivable. *)
Lemma ndc_refl : Reflexivity ndc.
Proof. exact: ndcA. Qed.

(* Derivability is monotone in the context. *)
Lemma ndc_mono : Monotonicity ndc.
Proof.
move=> A A' s AA H; elim: H A' AA => {A s} [A s Hs|A s _ IH|A s t _ IH|
  A s t _ IH1 _ IH2|A s t _ IH1 _ IH2|A s t u _ IH1 _ IH2|A s t _ IH|
  A s t _ IH|A s t u _ IH1 _ IH2 _ IH3|A s Hs _|A s t _ IH] A' AA.
- exact/ndcA/AA.
- exact/ndcC/IH/sub_cons2.
- exact/ndcII/IH/sub_cons2.
- exact: ndcIE (IH1 _ AA) (IH2 _ AA).
- exact: ndcAI (IH1 _ AA) (IH2 _ AA).
- exact: ndcAE (IH1 _ AA) (IH2 _ (sub_cons2 (sub_cons2 AA))).
- exact/ndcOIL/IH.
- exact/ndcOIR/IH.
- exact: ndcOE (IH1 _ AA) (IH2 _ (sub_cons2 AA)) (IH3 _ (sub_cons2 AA)).
- exact: ndcNec Hs.
exact/ndcKD/IH.
Qed.

(* Weakening by one formula. *)
Lemma ndcW1 A s t : ndc A s -> ndc (t :: A) s.
Proof. by apply: ndc_mono; apply: sub_cons. Qed.

(* Weakening. *)
Lemma ndcW A B s : ndc A s -> {subset A <= B} -> ndc B s.
Proof. by move=> H AB; apply: ndc_mono AB H. Qed.

(* Ex falso quodlibet. *)
Lemma ndcE A s : ndc A ⊥ -> ndc A s.
Proof. by move=> H; apply/ndcC/ndcW1. Qed.

(* Cut is admissible. *)
Lemma ndc_cut : Cut ndc.
Proof. by move=> A s t Hs Ht; apply: ndcIE (ndcII Ht) Hs. Qed.

(* Characterisation of implication. *)
Lemma ndc_imp : CharImp ndc.
Proof.
move=> A s t; split=> [H|]; last exact: ndcII.
by apply: ndcIE (ndcW1 _ H) (ndcA (mem_head _ _)).
Qed.

(* Characterisation of falsity. *)
Lemma ndc_fal : CharFal ndc.
Proof. by move=> A; split=> [H s|]; [apply: ndcE|apply]. Qed.

(* Characterisation of conjunction. *)
Lemma ndc_and : CharAnd ndc.
Proof.
move=> A s t; split=> [H u|H]; first exact: ndcAE.
by apply: H; apply: ndcAI; apply: ndcA; rewrite !inE eqxx ?orbT.
Qed.

(* Characterisation of disjunction. *)
Lemma ndc_or : CharOr ndc.
Proof.
move=> A s t; split=> [H u|H]; first exact: ndcOE.
by apply: H; [apply: ndcOIL|apply: ndcOIR]; apply/ndcA/mem_head.
Qed.

Definition neg B := [seq ¬ s | s <- B].

(* The negation of a formula of a list is in its negations. *)
Lemma neg_in B s : s \in B -> ¬ s \in neg B.
Proof. exact: map_f. Qed.

(* Negations are monotone. *)
Lemma neg_incl B B' : {subset B <= B'} -> {subset neg B <= neg B'}.
Proof. by move=> BB v /mapP[s /BB sB ->]; apply: neg_in. Qed.

(* The right rule for [K] is admissible. *)
Lemma admissibility_K A s : ndc (remNotK A) s -> ndc A (K s).
Proof.
elim: A s => [s /ndcNec //|a A IH s]; case: a => /= [a|a b|a b|a b||k] H;
  try by apply/ndcW1/IH.
by apply/ndc_imp/ndcKD/IH/ndc_imp.
Qed.

Local Notation "A '++' 'neg' B" := (A ++ neg B) (at level 60).

(* A sequent derivation gives a refutation of its antecedent and of the
   negations of its succedent. *)
Lemma gk3c_ndcG A B : gk3c A B -> ndc (A ++ neg B) ⊥.
Proof.
have inA C D v : v \in C -> v \in C ++ neg D by rewrite mem_cat => ->.
have inN C D v : v \in D -> ¬ v \in C ++ neg D.
  by move=> vD; rewrite mem_cat neg_in ?orbT.
move: A B; apply: gk3c_ind => A B sh + _.
rewrite mem_cat => /orP[/flatten_mapP[a Ha]|/flatten_mapP[b Hb]].
  case: a Ha => [u|s t|s t|s t||k] Ha //=; rewrite ?inE; last first.
    case: ifP => // Hb; rewrite inE => /eqP-> _.
    exact: ndcIE (ndcA (inN _ _ _ Hb)) (ndcA (inA _ _ _ Ha)).
  1-4: move=> /eqP-> /=.
  - by move=> _; apply/ndcA/inA.
  - by case=> IH1 [IH2 _]; apply: ndcOE (ndcA (inA _ _ _ Ha)) IH1 IH2.
  - by case=> IH _; apply: ndcAE (ndcA (inA _ _ _ Ha)) IH.
  case=> IH1 [IH2 _]; apply: (ndc_cut (s := t)) IH2.
  apply: ndcIE (ndcA (inA _ _ _ Ha)) _.
  by apply/ndcC/(ndcW IH1) => v; subs.
case: b Hb => [u|s t|s t|s t||k] Hb //=; rewrite ?inE => /eqP-> /= [IH].
- move=> _; apply: ndcIE (ndcA (inN _ _ _ Hb)) _; apply/admissibility_K/ndcC.
  apply: (ndcW IH) => v; rewrite !(inE, mem_cat) /= !remNotK_in_iff.
  by case/orP=> [Kv|->]; rewrite ?mem_cat ?Kv ?orbT.
- move=> _; apply: ndcIE (ndcA (inN _ _ _ Hb)) _.
  by apply/ndcII/ndcC/(ndcW IH) => v; subs.
- case=> IH2 _; apply: ndcIE (ndcA (inN _ _ _ Hb)) _; apply: ndcAI; apply/ndcC.
    by apply: (ndcW IH) => v; subs.
  by apply: (ndcW IH2) => v; subs.
move=> _; apply: (ndc_cut (s := ¬ t)).
  apply/ndcII/(ndcIE (s := s ∨ t)); first by apply/ndcA/sub_cons/inN.
  by apply/ndcOIR/ndcA/mem_head.
apply: (ndc_cut (s := ¬ s)).
  apply/ndcII/(ndcIE (s := s ∨ t)).
    by apply/ndcA/sub_cons/sub_cons/inN.
  by apply/ndcOIL/ndcA/mem_head.
by apply: (ndcW IH) => v; subs.
Qed.

(* A single succedent derivation gives a natural deduction. *)
Lemma gk3c_ndc A s : gk3c A [:: s] -> ndc A s.
Proof.
move=> /gk3c_ndcG H; apply/ndcC/(ndcW H) => v.
by rewrite mem_cat !inE => /orP[->|/eqP->]; rewrite ?eqxx ?orbT.
Qed.

(* Cut with separate contexts. *)
Lemma gk3cCut A B A' B' s : gk3c A (s :: B) -> gk3c (s :: A') B' ->
  gk3c (A ++ A') (B ++ B').
Proof.
move=> H1 H2; apply: (cutElimination (s := s)).
  by apply: (gk3cW H1) => v; subs.
by apply: (gk3cW H2) => v; subs.
Qed.

(* Cut with the same contexts. *)
Lemma gk3cCutSimple A B s : gk3c A (s :: B) -> gk3c (s :: A) B -> gk3c A B.
Proof. exact: cutElimination. Qed.

(* A negation on the left. *)
Lemma gk3cFL A B s : gk3c A (s :: B) -> gk3c (¬ s :: A) B.
Proof.
move=> H; apply: (gk3cIL (s := s) (t := ⊥)) (mem_head _ _) _ _.
  by apply: (gk3_monol H) => v; subs.
exact/gk3cF/mem_head.
Qed.

(* A negation on the right. *)
Lemma gk3cFR A B s : gk3c (s :: A) B -> gk3c A (¬ s :: B).
Proof.
move=> H; apply: (gk3cIR (s := s) (t := ⊥)) (mem_head _ _) _.
by apply: (gk3_monor H) => v; subs.
Qed.

(* A double negation on the right. *)
Lemma gk3cDNR A B s : gk3c A (s :: B) -> gk3c A (¬ ¬ s :: B).
Proof.
move=> H; apply: gk3cFR; apply: (gk3cIL (s := s) (t := ⊥)) (mem_head _ _) _ _.
  by apply: (gk3_monol H) => v; subs.
exact/gk3cF/mem_head.
Qed.

(* A double negation on the left. *)
Lemma gk3cDNL A B s : gk3c (s :: A) B -> gk3c (¬ ¬ s :: A) B.
Proof. by move=> H; apply/gk3cFL/gk3cFR. Qed.

(* Weakening on the right. *)
Lemma gk3cRW A B : gk3c A B -> forall B', {subset B <= B'} -> gk3c A B'.
Proof. exact: gk3_monor. Qed.

(* An antecedent that does not derive falsity derives nothing. *)
Lemma gk3c_emptyR A : ~ gk3c A [:: ⊥] -> ~ gk3c A [::].
Proof. by move=> nH H; apply/nH/(gk3cRW H). Qed.

(* An antecedent that derives falsity derives everything. *)
Lemma gk3cCutE A B : gk3c A [:: ⊥] -> gk3c A B.
Proof.
move=> H; apply: (cutElimination (s := ⊥)); last exact/gk3cF/mem_head.
by apply: (gk3cRW H) => v; subs.
Qed.

(* Inversion of the left negation, with cut. *)
Lemma gk3cFL_invCut A B s : gk3c (¬ s :: A) B -> gk3c A (s :: B).
Proof.
move=> H; apply: (cutElimination (s := ¬ s)).
  by apply/gk3cFR/(gk3cA (s := s)); rewrite !inE eqxx ?orbT.
by apply: (gk3cRW H) => v; subs.
Qed.

(* Inversion of the right negation, with cut. *)
Lemma gk3cFR_invCut A B s : gk3c A (¬ s :: B) -> gk3c (s :: A) B.
Proof.
move=> H; apply: (cutElimination (s := ¬ s)).
  by apply: (gk3_monol H) => v; subs.
by apply/gk3cFL/(gk3cA (s := s)); rewrite !inE eqxx ?orbT.
Qed.

(* Inversion of the right double negation, with cut. *)
Lemma gk3cDNR_invCut A B s : gk3c A (¬ ¬ s :: B) -> gk3c A (s :: B).
Proof.
move=> H; apply: (cutElimination (s := ¬ ¬ s)).
  by apply: (gk3cRW H) => v; subs.
by apply/gk3cDNL/(gk3cA (s := s)); rewrite !inE eqxx ?orbT.
Qed.

(* Inversion of the left double negation, with cut. *)
Lemma gk3cDNL_invCut A B s : gk3c (¬ ¬ s :: A) B -> gk3c (s :: A) B.
Proof.
move=> H; apply: (cutElimination (s := ¬ ¬ s)).
  by apply/gk3cDNR/(gk3cA (s := s)); rewrite !inE eqxx ?orbT.
by apply: (gk3_monol H) => v; subs.
Qed.

(* Peirce's law is derivable. *)
Example gk3c_Peirce_Cut s t : gk3c [::] [:: ((s ⊃ t) ⊃ s) ⊃ s].
Proof.
apply: (gk3cIR (s := (s ⊃ t) ⊃ s) (t := s)) (mem_head _ _) _.
apply: (gk3cIL (s := s ⊃ t) (t := s)) (mem_head _ _) _ _; last first.
  by apply: (gk3cA (s := s)); rewrite !inE eqxx.
apply: (gk3cIR (s := s) (t := t)) (mem_head _ _) _.
by apply: (gk3cA (s := s)); rewrite !inE eqxx ?orbT.
Qed.

(* Natural deductions give single succedent sequent derivations. *)
Lemma ndc_gk3cCut A s : ndc A s -> gk3c A [:: s].
Proof.
elim=> {A s} [A s Hs|A s _ IH|A s t _ IH|A s t _ IH1 _ IH2|
  A s t _ IH1 _ IH2|A s t u _ IH1 _ IH2|A s t _ IH|A s t _ IH|
  A s t u _ IH1 _ IH2 _ IH3|A s _ IH|A s t _ IH].
- exact: gk3cA Hs (mem_head _ _).
- move/gk3cFL_invCut: IH => H; apply: (cutElimination (s := ⊥)).
    by apply: (gk3cRW H) => v; subs.
  exact/gk3cF/mem_head.
- apply: (gk3cIR (s := s) (t := t)) (mem_head _ _) _.
  by apply: (gk3cRW IH) => v; subs.
- apply: (cutElimination (s := s ⊃ t)); first by apply: (gk3cRW IH1) => v; subs.
  apply: (gk3cIL (s := s) (t := t)) (mem_head _ _) _ _.
    by apply: (gk3cW IH2) => v; subs.
  by apply: (gk3cA (s := t)); rewrite !inE eqxx.
- by apply: (gk3cAR (s := s) (t := t)) (mem_head _ _) _ _;
    [apply: (gk3cRW IH1)|apply: (gk3cRW IH2)] => v; subs.
- apply: (cutElimination (s := s ∧ t)); first by apply: (gk3cRW IH1) => v; subs.
  apply: (gk3cAL (s := s) (t := t)) (mem_head _ _) _.
  by apply: (gk3_monol IH2) => v; subs.
- apply: (gk3cOR (s := s) (t := t)) (mem_head _ _) _.
  by apply: (gk3cRW IH) => v; subs.
- apply: (gk3cOR (s := s) (t := t)) (mem_head _ _) _.
  by apply: (gk3cRW IH) => v; subs.
- apply: (cutElimination (s := s ∨ t)); first by apply: (gk3cRW IH1) => v; subs.
  apply: (gk3cOL (s := s) (t := t)) (mem_head _ _) _ _.
    by apply: (gk3_monol IH2) => v; subs.
  by apply: (gk3_monol IH3) => v; subs.
- apply: (gk3cKI (s := s)) (mem_head _ _) _.
  by apply: (gk3_monol IH) => v.
apply: (gk3cIR (s := K s) (t := K t)) (mem_head _ _) _.
apply: (cutElimination (s := K (s ⊃ t))).
  by apply: (gk3cW IH) => v; subs.
apply: (gk3cKI (s := t)) (mem_head _ _) _; rewrite /=.
apply: (gk3cIL (s := s) (t := t)) (mem_head _ _) _ _.
  by apply: (gk3cA (s := s)); rewrite !inE eqxx ?orbT.
by apply: (gk3cA (s := t)); rewrite !inE eqxx.
Qed.

(* Single succedent sequents are natural deductions. *)
Lemma gk3cCut_iff_ndc A s : gk3c A [:: s] <-> ndc A s.
Proof. by split=> [/gk3c_ndc|/ndc_gk3cCut]. Qed.

Definition ndcb A s := gk3cb A [:: s].

(* Natural deduction for K is decidable. *)
Lemma ndcP A s : reflect (ndc A s) (ndcb A s).
Proof. by apply: (iffP (gk3cP _ _)) => /gk3cCut_iff_ndc. Qed.

(* Natural deduction for K is decidable. *)
Lemma ndc_dec A s : decidable (ndc A s).
Proof. exact: decP (ndcP A s). Qed.

Record kmodel := KModel {
  kworld :> Type;
  acc : kworld -> kworld -> Prop;
  kval : kworld -> nat -> Prop
}.

Section Models.

Variable M : kmodel.

Fixpoint evalK s (w : M) : Prop :=
  match s with
  | K a => forall r, acc w r -> evalK a r
  | Bot => False
  | Var k => kval w k
  | a ⊃ b => evalK a w -> evalK b w
  | a ∨ b => evalK a w \/ evalK b w
  | a ∧ b => evalK a w /\ evalK b w
  end.

Definition evalK' A (w : M) := forall s, s \in A -> evalK s w.

End Models.

Definition entailsK A s :=
  forall (M : kmodel) (w : M), evalK' A w -> evalK s w.

Fixpoint negateAll L :=
  if L is a :: L' then [:: a, ¬ a & negateAll L'] else [::].

(* The formulas and negated formulas of a list. *)
Lemma negateAll_in_iff L a :
  a \in negateAll L <-> a \in L \/ exists2 b, a = ¬ b & b \in L.
Proof.
elim: L a => [|b L IH] a /=; first by split=> [//|[//|[]]].
rewrite !inE; split.
  case/or3P=> [/eqP->|/eqP->|/IH[aL|[c -> cL]]]; first by left; rewrite eqxx.
  - by right; exists b; rewrite ?mem_head.
  - by left; rewrite aL orbT.
  by right; exists c; rewrite // inE cL orbT.
case=> [/predU1P[->|aL]|[c -> /predU1P[->|cL]]]; rewrite ?eqxx ?orbT //.
  by apply/orP; right; apply/orP; right; apply/IH; left.
by apply/orP; right; apply/orP; right; apply/IH; right; exists c.
Qed.

Section Canonical.

Variables (A0 : seq form) (s0 : form).

Implicit Types (F : form) (G O : seq form).

Definition U' := scl [:: s0, ⊥ & A0].

Local Notation NU := (negateAll U').
Local Notation S := (seq_sub NU).
Local Notation rep := (rep NU).
Local Notation ctx := (ctx (U := NU)).

(* The subformulas of the input are closed under subformulas. *)
Lemma U'_sfc : sf_closed U'.
Proof. exact: scl_closed. Qed.

(* Falsity is a subformula of the input. *)
Lemma botU' : ⊥ \in U'.
Proof. by apply: scl_incl'; rewrite !inE eqxx orbT. Qed.

(* The subformulas of the input are in [NU]. *)
Lemma U'_NU a : a \in U' -> a \in NU.
Proof. by move=> aU; apply/negateAll_in_iff; left. Qed.

(* The immediate subformulas of an element of [NU] are in [U']. *)
Lemma NU_subf a : a \in NU -> {subset subf a <= U'}.
Proof.
case/negateAll_in_iff=> [/U'_sfc//|[b -> bU] v].
by rewrite !inE => /orP[] /eqP->; rewrite ?botU'.
Qed.

Definition wf (X : {set S}) :=
  [&& ~~ ndcb (ctx X) ⊥,
      [forall x : S, (\val x \in U') ==>
                     (x \in X) || (¬ \val x \in ctx X)] &
      [forall x : S, (x \in X) ==>
        if \val x is a ∨ b then (a \in ctx X) || (b \in ctx X) else true]].

Definition mcTheory : finType := {X : {set S} | wf X}.

Implicit Types (w : mcTheory).

Definition T w := ctx (\val w).

(* A world is made of formulas of [NU]. *)
Lemma Tsubs w : {subset T w <= NU}.
Proof. by move=> v /mapP[x _ ->]; apply: valP. Qed.

(* A world is consistent. *)
Lemma Tcons w : ~ ndc (T w) ⊥.
Proof. by have /and3P[/ndcP] := valP w. Qed.

(* A world contains each subformula or its negation. *)
Lemma Tmax w a : a \in U' -> a \in T w \/ ¬ a \in T w.
Proof.
move=> aU; have /and3P[_ /forallP/(_ (SeqSub (U'_NU aU))) H _] := valP w.
by move: H; rewrite /= aU -mem_ctx /= => /orP[]; [left|right].
Qed.

(* A world is prime. *)
Lemma TUPrime w a b : a ∨ b \in T w -> a \in T w \/ b \in T w.
Proof.
move=> ab; have /and3P[_ _ /forallP/(_ (SeqSub (Tsubs ab)))] := valP w.
by rewrite -mem_ctx /= ab => /orP[]; [left|right].
Qed.

(* A world contains the formulas of [NU] that it derives. *)
Lemma Tdedclos w a : a \in NU -> ndc (T w) a -> a \in T w.
Proof.
case/negateAll_in_iff=> [aU|[b -> bU]] H.
  case: (Tmax w aU) => // naT; case: (@Tcons w).
  exact: ndcIE (ndcA naT) H.
case: (Tmax w bU) => // bT; case: (@Tcons w).
exact: ndcIE H (ndcA bT).
Qed.

Definition canonical : kmodel :=
  KModel (fun w1 w2 : mcTheory => {subset remNotK (T w1) <= T w2})
         (fun w k => Var k \in T w).

Definition single_extend O F a :=
  if ndcb (a :: O) F then ¬ a :: O else a :: O.

Fixpoint extend O F L :=
  if L is a :: L' then single_extend (extend O F L') F a else O.

(* A single extension contains the context. *)
Lemma single_extend_subcontext F O b : {subset O <= single_extend O F b}.
Proof. by rewrite /single_extend; case: ndcb => v; apply: sub_cons. Qed.

(* A single extension adds the formula or its negation. *)
Lemma extend_two_possibilites G F b :
  (single_extend G F b = ¬ b :: G /\ ndc (b :: G) F) \/
  (single_extend G F b = b :: G /\ ~ ndc (b :: G) F).
Proof. by rewrite /single_extend; case: ndcP; [left|right]. Qed.

(* Falsity derives everything. *)
Lemma hil_exfalso G : ndc G ⊥ -> forall F, ndc G F.
Proof. by move=> H F; apply: ndcE. Qed.

(* Excluded middle: a formula derived both from a formula and from its
   negation is derived. *)
Lemma a_does_not_matter G a b : ndc (a :: G) b -> ndc (¬ a :: G) b ->
  ndc G b.
Proof.
move=> H1 H2; apply: (ndcOE (s := a) (t := ¬ a)) => //.
apply/ndcC/(ndcIE (s := a ∨ ¬ a)); first exact/ndcA/mem_head.
apply/ndcOIR/ndcII/(ndcIE (s := a ∨ ¬ a)); first exact/ndcA/sub_cons/mem_head.
exact/ndcOIL/ndcA/mem_head.
Qed.

(* An extension does not derive the excluded formula. *)
Lemma extend_does_not_derive O F L : ~ ndc O F -> ~ ndc (extend O F L) F.
Proof.
elim: L => //= a L IH /IH nA.
case: (extend_two_possibilites (extend O F L) F a) => -[-> H] // H'.
exact/nA/(a_does_not_matter H).
Qed.

(* An extension contains the context. *)
Lemma extend_subset O L F : {subset O <= extend O F L}.
Proof. by elim: L => //= a L IH v /IH; apply: single_extend_subcontext. Qed.

(* An extension contains each formula of the list or its negation. *)
Lemma extend_adds_all O L F b : b \in L ->
  b \in extend O F L \/ ¬ b \in extend O F L.
Proof.
elim: L => //= a L IH; rewrite inE => /predU1P[->|/IH[H|H]].
- by case: (extend_two_possibilites (extend O F L) F a) => -[-> _];
    [right|left]; apply: mem_head.
- by left; apply: single_extend_subcontext.
by right; apply: single_extend_subcontext.
Qed.

(* An extension contains the formulas of the list that it derives. *)
Lemma extend_locally_dclosed L O F b : ~ ndc O F ->
  ndc (extend O F L) b -> b \in L -> b \in extend O F L.
Proof.
move=> nA H /(extend_adds_all O F)[//|nb].
by case: (extend_does_not_derive (L := L) nA); apply/ndcE/(ndcIE (ndcA nb) H).
Qed.

(* A formula of the list not derived by the extension implies the
   excluded formula. *)
Lemma extend_does_not_derive_imp O L F b : ~ ndc O F -> b \in L ->
  ~ ndc (extend O F L) b -> ndc (extend O F L) (b ⊃ F).
Proof.
move=> nA; elim: L => //= a L IH; rewrite inE => /predU1P[<-|bL] nb.
  case: (extend_two_possibilites (extend O F L) F b) => -[E H].
    by rewrite E; apply/ndcII/(ndcW H) => v; subs.
  by case: nb; rewrite E; apply/ndcA/mem_head.
have sub := @single_extend_subcontext F (extend O F L) a.
apply: (ndcW _ sub); apply: IH bL _ => /ndcW /(_ sub); exact: nb.
Qed.

(* An extension is prime for the formulas of the list. *)
Lemma extend_locally_prime L O F b c : ~ ndc O F ->
  ndc (extend O F L) (b ∨ c) -> b \in L -> c \in L ->
  b \in extend O F L \/ c \in extend O F L.
Proof.
move=> nA H bL cL.
case: (boolP (b \in extend O F L)) => [|nb]; first by left.
case: (boolP (c \in extend O F L)) => [|nc]; first by right.
case: (extend_does_not_derive (L := L) nA); apply: ndcOE H _ _.
  apply/ndc_imp/(extend_does_not_derive_imp nA bL) => /extend_locally_dclosed.
  by move=> /(_ nA bL); apply/negP.
apply/ndc_imp/(extend_does_not_derive_imp nA cL) => /extend_locally_dclosed.
by move=> /(_ nA cL); apply/negP.
Qed.

(* An extension by [U'] is included in the context and [NU]. *)
Lemma lindenbaum_subset_helper G F : {subset extend G F U' <= G ++ NU}.
Proof.
have sub L : {subset extend G F L <= G ++ negateAll L}.
  elim: L => [|a L IH] v /=; first by rewrite cats0.
  rewrite /single_extend mem_cat.
  case: ndcb; rewrite !inE => /predU1P[->|/IH]; rewrite ?eqxx ?orbT //;
    by rewrite mem_cat => /orP[]->; rewrite ?orbT.
exact: sub.
Qed.

(* An extension of subformulas is included in [NU]. *)
Lemma lindenbaum_subset G F : {subset G <= U'} -> {subset extend G F U' <= NU}.
Proof.
move=> GU v /lindenbaum_subset_helper; rewrite mem_cat.
by case/orP=> // /GU /U'_NU.
Qed.

(* An extension of a part of [NU] is included in [NU]. *)
Lemma lindenbaum_subset2 G F : {subset G <= NU} -> {subset extend G F U' <= NU}.
Proof.
by move=> GU v /lindenbaum_subset_helper; rewrite mem_cat => /orP[/GU|].
Qed.

(* The extension of a consistent part of [NU] is a world. *)
Lemma Lindenbaum_wf G F : {subset G <= NU} -> ~ ndc G F ->
  wf (rep (extend G F U')).
Proof.
move=> GU nA; have E := ctx_repE (lindenbaum_subset2 (F := F) GU).
have nE := extend_does_not_derive (L := U') nA.
apply/and3P; split.
- by apply/ndcP => /ndcW H; apply/nE/ndcE/H => v; rewrite E.
- apply/forallP => x; apply/implyP => xU; rewrite inE E.
  exact/orP/extend_adds_all.
apply/forallP => x; apply/implyP; rewrite inE.
have ab := NU_subf (valP x).
case Ex: (\val x) ab => [|a b||a b||] // ab abE; rewrite !E.
apply/orP/(extend_locally_prime nA); first exact/ndcA.
  by apply/ab/mem_head.
by apply: ab; rewrite !inE eqxx orbT.
Qed.

Definition Lindenbaum G F (H : {subset G <= NU}) (H' : ~ ndc G F) : mcTheory :=
  exist wf _ (Lindenbaum_wf H H').

(* The Lindenbaum world is the extension. *)
Lemma T_Lindenbaum G F H H' : T (@Lindenbaum G F H H') =i extend G F U'.
Proof. exact/ctx_repE/lindenbaum_subset2. Qed.

(* The Lindenbaum world contains the context. *)
Lemma Lindenbaum_sub G F H H' : {subset G <= T (@Lindenbaum G F H H')}.
Proof. by move=> v /(extend_subset U' F); rewrite T_Lindenbaum. Qed.

(* The Lindenbaum world does not derive the excluded formula. *)
Lemma Lindenbaum_nd G F H H' : ~ ndc (T (@Lindenbaum G F H H')) F.
Proof.
move=> /ndcW D; apply: (extend_does_not_derive (L := U') H').
by apply: D => v; rewrite T_Lindenbaum.
Qed.

(* The subformulas of an implication of [U'] are in [U']. *)
Lemma U'_scl_closed_imp x y : x ⊃ y \in U' -> x \in U' /\ y \in U'.
Proof.
by move=> /U'_sfc sub; split; apply: sub; rewrite !inE eqxx ?orbT.
Qed.

(* The subformula of a box of [U'] is in [U']. *)
Lemma U'_scl_closed_K x : K x \in U' -> x \in U'.
Proof. by move=> /U'_sfc; apply; apply: mem_head. Qed.

(* The subformula of a box of [NU] is in [NU]. *)
Lemma negAllKClosed x : K x \in NU -> x \in NU.
Proof. by move=> /NU_subf/(_ x (mem_head _ _)) /U'_NU. Qed.

(* The subformulas of an implication of [NU] are in [NU]. *)
Lemma negAllImoClosed x1 x2 : x1 ⊃ x2 \in NU -> x1 \in NU /\ x2 \in NU.
Proof.
move=> /NU_subf sub; split; apply: U'_NU; apply: sub;
  by rewrite !inE eqxx ?orbT.
Qed.

(* Truth lemma: a formula of [NU] holds in a world of the canonical model
   if and only if it belongs to it. *)
Lemma truth_lemma x : x \in NU -> forall t : canonical, evalK x t <-> x \in T t.
Proof.
elim: x => [a IHa|a IHa b IHb|a IHa b IHb|a IHa b IHb||k] xNU w /=;
  have sub := NU_subf xNU.
- have aNU : a \in NU by apply: negAllKClosed.
  split=> [H|Ka w' ww']; last by apply/IHa/ww' => //; rewrite remNotK_in_iff.
  case: (boolP (K a \in T w)) => // nK; exfalso.
  have na : ~ ndc (remNotK (T w)) a.
    by move=> /admissibility_K /(Tdedclos xNU); apply/negP.
  have RU : {subset remNotK (T w) <= NU}.
    by move=> v; rewrite remNotK_in_iff => /Tsubs /negAllKClosed.
  apply: (@Lindenbaum_nd _ _ RU na); apply/ndcA/IHa => //.
  by apply: H => v /Lindenbaum_sub.
- have [aNU bNU] := negAllImoClosed xNU.
  split=> [H|ab /(IHa aNU w) aT]; last first.
    by apply/(IHb bNU)/(Tdedclos bNU)/(ndcIE (ndcA ab) (ndcA aT)).
  case: (boolP (b \in T w)) => [bT|nb].
    by apply/(Tdedclos xNU)/ndcII/ndcA; rewrite inE bT orbT.
  case: (boolP (a \in T w)) => [aT|na].
    by case/negP: nb; apply/(IHb bNU)/H/(IHa aNU).
  case: (Tmax w (sub _ (mem_head _ _))) => [aT|naT]; first by rewrite aT in na.
  apply/(Tdedclos xNU)/ndcII/ndcE/(ndcIE (s := a)); apply: ndcA => //.
    by rewrite inE naT orbT.
  exact: mem_head.
- have aNU : a \in NU by apply/U'_NU/sub/mem_head.
  have bNU : b \in NU by apply/U'_NU/sub; rewrite !inE eqxx orbT.
  split=> [[/(IHa aNU) aT /(IHb bNU) bT]|ab].
    by apply/(Tdedclos xNU)/ndcAI; apply: ndcA.
  by split; [apply/(IHa aNU)/(Tdedclos aNU)|apply/(IHb bNU)/(Tdedclos bNU)];
    apply: (ndcAE (ndcA ab)); apply: ndcA; rewrite !inE eqxx ?orbT.
- have aNU : a \in NU by apply/U'_NU/sub/mem_head.
  have bNU : b \in NU by apply/U'_NU/sub; rewrite !inE eqxx orbT.
  split=> [[/(IHa aNU) aT|/(IHb bNU) bT]|/TUPrime[aT|bT]].
  + by apply/(Tdedclos xNU)/ndcOIL/ndcA.
  + by apply/(Tdedclos xNU)/ndcOIR/ndcA.
  + by left; apply/(IHa aNU).
  by right; apply/(IHb bNU).
- by split=> // /ndcA; apply: Tcons.
by [].
Qed.

(* Derivability is stable. *)
Lemma prf_stable G F : ~ ~ ndc G F -> ndc G F.
Proof. by case: (ndcP G F). Qed.

(* Completeness for subformulas of the input. *)
Lemma completeness' O F : F \in U' -> {subset O <= NU} -> entailsK O F ->
  ndc O F.
Proof.
move=> AU OU H; apply: prf_stable => nA.
pose w := Lindenbaum OU nA.
have /(truth_lemma (U'_NU AU)) AT : evalK F (w : canonical).
  by apply: H => v vO; apply/(truth_lemma (OU _ vO))/Lindenbaum_sub.
exact/(@Lindenbaum_nd _ _ OU nA)/ndcA.
Qed.

End Canonical.

(* Completeness of natural deduction for K with respect to Kripke
   models. *)
Lemma completeness O F : entailsK O F -> ndc O F.
Proof.
apply: (@completeness' O F); first by apply: scl_incl'; rewrite mem_head.
by move=> v vO; apply/negateAll_in_iff; left; apply: scl_incl';
  rewrite !inE vO !orbT.
Qed.

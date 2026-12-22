(* The classical modal logic K: the multiset calculus G3K of Negri and von
   Plato, its structural properties, inversion and cut elimination, and
   its agreement with the set calculus [gk3c]; generic structural
   properties of multi-succedent calculi.

   Transcription in mathcomp style of the files permutationSCforK.v and
   structuralProperties.v (second half) of C. Hagemeier and D. Kirst,
   "Constructive and Mechanised Meta-Theory of IEL and Similar Modal
   Logics" (Coq development, github uds-psl/intuitionistic-epistemic-logic,
   branch extension).  Private comparison copy, not to be published.

   As in iel_perm.v, the multiset calculus with heights is shown to be the
   set calculus [gk3ch] of iel_gk3c.v at the same height; its structural
   properties, inversion lemmas and cut elimination then come from there.

   Definitions:
     lkh n A B == the multiset calculus with heights at most n
        lk A B == the multiset calculus *)

From mathcomp Require Import all_boot.
From Meson Require Import iel_forms iel_nd iel_sc iel_decide iel_gk3c.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Implicit Types (A B C D L : seq form) (a b c : form).

Section ClassicalProperties.

Variable ent : nat -> seq form -> seq form -> Prop.

Definition structLeftWeakening :=
  forall h A B a, ent h A B -> ent h (a :: A) B.
Definition structRightWeakening :=
  forall h A B a, ent h A B -> ent h A (a :: B).
Definition structLeftContraction :=
  forall h A B a, ent h [:: a, a & A] B -> ent h (a :: A) B.
Definition structRightContraction :=
  forall h A B a, ent h A [:: a, a & B] -> ent h A (a :: B).
Definition PermutationExchange := forall h A A' B B',
  ent h A B -> perm_eq A A' -> perm_eq B B' -> ent h A' B'.
Definition Weak := forall h A B A' B',
  {subset A <= A'} -> {subset B <= B'} -> ent h A B -> ent h A' B'.
Definition Contraction := forall A A' B B' h,
  ent h A B -> A =i A' -> B =i B' -> ent h A' B'.

End ClassicalProperties.

Section UsableContraction.

Variable ent : nat -> seq form -> seq form -> Prop.
Hypotheses (srW : structRightWeakening ent) (slW : structLeftWeakening ent)
  (slC : structLeftContraction ent) (srC : structRightContraction ent)
  (pe : PermutationExchange ent).

(* Moving an element of a context to the front. *)
Lemma perm_front C A a : a \in A ->
  perm_eq (C ++ A) (a :: C ++ rem a A).
Proof.
move=> aA; apply: perm_trans (_ : perm_eq _ (C ++ a :: rem a A)) _.
  by rewrite perm_cat2l perm_to_rem.
by rewrite -cat1s perm_catCA.
Qed.

(* Duplicates on the left can be removed and added. *)
Lemma undupL h C A B : ent h (C ++ A) B <-> ent h (C ++ undup A) B.
Proof.
elim: A C => [//|a A IH] C /=; case: ifP => aA; last first.
  by rewrite -!cat_rcons; apply: IH.
have p1 : perm_eq (C ++ a :: A) [:: a, a & C ++ rem a A].
  by rewrite -cat1s perm_catCA /= perm_cons perm_front.
have p2 : perm_eq (a :: C ++ rem a A) (C ++ A) by rewrite perm_sym perm_front.
have p3 : perm_eq (a :: C ++ A) (C ++ a :: A) by rewrite -cat1s perm_catCA.
split=> [H|/IH H].
  by apply/IH; apply: pe (slC (pe H p1 (perm_refl _))) p2 (perm_refl _).
exact: pe (slW a H) p3 (perm_refl _).
Qed.

(* Duplicates on the right can be removed and added. *)
Lemma undupR h A C B : ent h A (C ++ B) <-> ent h A (C ++ undup B).
Proof.
elim: B C => [//|a B IH] C /=; case: ifP => aB; last first.
  by rewrite -!cat_rcons; apply: IH.
have p1 : perm_eq (C ++ a :: B) [:: a, a & C ++ rem a B].
  by rewrite -cat1s perm_catCA /= perm_cons perm_front.
have p2 : perm_eq (a :: C ++ rem a B) (C ++ B) by rewrite perm_sym perm_front.
have p3 : perm_eq (a :: C ++ B) (C ++ a :: B) by rewrite -cat1s perm_catCA.
split=> [H|/IH H].
  by apply/IH; apply: pe (srC (pe H (perm_refl _) p1)) (perm_refl _) p2.
exact: pe (srW a H) (perm_refl _) p3.
Qed.

(* Removing duplicates on the right. *)
Lemma provToUndupRight h A B : ent h A B -> ent h A (undup B).
Proof. exact: (undupR h A [::] B).1. Qed.

(* Removing duplicates on the left. *)
Lemma ProvToUndupL h A B : ent h A B -> ent h (undup A) B.
Proof. exact: (undupL h [::] A B).1. Qed.

(* Adding duplicates on the left. *)
Lemma UndupToProvL h A B : ent h (undup A) B -> ent h A B.
Proof. exact: (undupL h [::] A B).2. Qed.

(* Adding duplicates on the right. *)
Lemma UndupToProvR h A B : ent h A (undup B) -> ent h A B.
Proof. exact: (undupR h A [::] B).2. Qed.

(* Derivability only depends on the duplicate-free sides. *)
Lemma undup_prove A B h : ent h A B <-> ent h (undup A) (undup B).
Proof.
split=> [/ProvToUndupL/provToUndupRight|/UndupToProvL/UndupToProvR] //.
Qed.

(* Weakening by a list on the left. *)
Lemma appendWeakeningLeft n A1 A2 B : ent n A1 B -> ent n (A1 ++ A2) B.
Proof.
elim: A2 => [|a A2 IH H]; first by rewrite cats0.
apply: pe (slW a (IH H)) _ (perm_refl _).
by rewrite -cat1s perm_catCA.
Qed.

(* Weakening by a list on the right. *)
Lemma appendWeakeningRight n A B1 B2 : ent n A B1 -> ent n A (B1 ++ B2).
Proof.
elim: B2 => [|b B2 IH H]; first by rewrite cats0.
apply: pe (srW b (IH H)) (perm_refl _) _.
by rewrite -cat1s perm_catCA.
Qed.

(* A duplicate-free part of a duplicate-free list is a prefix up to
   permutation. *)
Lemma undupIncl A A' : {subset A <= A'} -> uniq A -> uniq A' ->
  perm_eq A' (A ++ [seq x <- A' | x \notin A]).
Proof.
move=> AA uA uA'; rewrite perm_sym.
have /permEl := perm_filterC (mem A) A'; apply: perm_trans.
apply: perm_cat => //; apply: uniq_perm => //; first exact: filter_uniq.
by move=> v; rewrite mem_filter /=; case vA: (v \in A) => //=; rewrite AA.
Qed.

(* Weakening. *)
Lemma Weakening : Weak ent.
Proof.
move=> h A B A' B' AA BB /undup_prove H; apply/undup_prove.
have pA := undupIncl (A := undup A) (A' := undup A') _ (undup_uniq _)
  (undup_uniq _).
have pB := undupIncl (A := undup B) (A' := undup B') _ (undup_uniq _)
  (undup_uniq _).
apply: pe (appendWeakeningRight _ (appendWeakeningLeft _ H)) _ _.
- by rewrite perm_sym; apply: pA => v; rewrite !mem_undup => /AA.
by rewrite perm_sym; apply: pB => v; rewrite !mem_undup => /BB.
Qed.

(* Contraction: derivability only depends on the sets of formulas. *)
Lemma contraction : Contraction ent.
Proof.
move=> A A' B B' h H EA EB.
by apply: Weakening H => v; rewrite ?EA ?EB.
Qed.

End UsableContraction.

(* Height-preserving inversion of the right implication rule. *)
Lemma inversionIRh h s t A B : s \in A -> t \in B ->
  gk3ch h A (s ⊃ t :: B) -> gk3ch h A B.
Proof.
move=> sA tB H.
apply: (gk3ch_invR (c := s ⊃ t) (LA := [:: s]) (LB := [:: t])) H
  (fun _ => id) _ _ => //.
- move=> _ _ m A' B' [<- <-] LA LB H; apply/gk3chS/(gk3chW H).
    by move=> v; rewrite inE => /predU1P[->|//]; apply/LA/mem_head.
  by move=> v; rewrite inE => /predU1P[->|//]; apply/LB/mem_head.
- by move=> v; rewrite inE => /eqP->.
by move=> v; rewrite inE => /eqP->.
Qed.

(* Height-preserving inversion of the right conjunction rule, left
   premise. *)
Lemma inversionAR1h h s t A B : s \in B -> gk3ch h A (s ∧ t :: B) ->
  gk3ch h A B.
Proof.
move=> sB H; apply: (gk3ch_invR (c := s ∧ t) (LA := [::]) (LB := [:: s])) H
  (fun _ => id) _ _ => //.
- move=> _ _ m A' B' [<- _] _ LB H _; apply/gk3chS/(gk3chW H (fun _ => id)).
  by move=> v; rewrite inE => /predU1P[->|//]; apply/LB/mem_head.
by move=> v; rewrite inE => /eqP->.
Qed.

(* Height-preserving inversion of the right conjunction rule, right
   premise. *)
Lemma inversionAR2h h s t A B : t \in B -> gk3ch h A (s ∧ t :: B) ->
  gk3ch h A B.
Proof.
move=> tB H; apply: (gk3ch_invR (c := s ∧ t) (LA := [::]) (LB := [:: t])) H
  (fun _ => id) _ _ => //.
- move=> _ _ m A' B' [_ <-] _ LB _ H; apply/gk3chS/(gk3chW H (fun _ => id)).
  by move=> v; rewrite inE => /predU1P[->|//]; apply/LB/mem_head.
by move=> v; rewrite inE => /eqP->.
Qed.

Inductive lkh : nat -> seq form -> seq form -> Prop :=
| lkhA k A B : Var k \in A -> Var k \in B -> lkh 0 A B
| lkhB A B : ⊥ \in A -> lkh 0 A B
| lkhIL n a b A B A1 A2 B' : perm_eq B' (a :: B) -> lkh n A B' ->
    perm_eq A1 (b :: A) -> lkh n A1 B -> perm_eq A2 (a ⊃ b :: A) ->
    lkh n.+1 A2 B
| lkhIR n a b B B1 B2 A A1 : perm_eq A1 (a :: A) -> perm_eq B1 (b :: B) ->
    lkh n A1 B1 -> perm_eq B2 (a ⊃ b :: B) -> lkh n.+1 A B2
| lkhK n A B a A' A'' B' : lkh n A [:: a] ->
    perm_eq A' (map K A ++ A'') -> perm_eq B' (K a :: B) -> lkh n.+1 A' B'
| lkOL n A B a b A1 A2 A3 : perm_eq A1 (a :: A) -> lkh n A1 B ->
    perm_eq A2 (b :: A) -> lkh n A2 B -> perm_eq A3 (a ∨ b :: A) ->
    lkh n.+1 A3 B
| lkOR n A B a b B1 B2 : perm_eq B1 [:: a, b & B] -> lkh n A B1 ->
    perm_eq B2 (a ∨ b :: B) -> lkh n.+1 A B2
| lkAL n A B a b A1 A2 : perm_eq A1 [:: a, b & A] -> lkh n A1 B ->
    perm_eq A2 (a ∧ b :: A) -> lkh n.+1 A2 B
| lkAR n A B a b B1 B2 B3 : perm_eq B1 (a :: B) -> lkh n A B1 ->
    perm_eq B2 (b :: B) -> lkh n A B2 -> perm_eq B3 (a ∧ b :: B) ->
    lkh n.+1 A B3
| lkhStep n A B : lkh n A B -> lkh n.+1 A B.

Definition lk A B := exists d, lkh d A B.

(* Inclusions between explicit contexts. *)
Local Ltac subs := let H := fresh in move=> H;
  rewrite /= ?(inE, mem_cat) in H *; repeat (case/orP: H => H);
  by rewrite H ?orbT.

(* Derivations of the multiset calculus are derivations of the set
   calculus of the same height. *)
Lemma lkh_gk3ch n A B : lkh n A B -> gk3ch n A B.
Proof.
elim=> {n A B} [k A B Ha Hb|A B Hb|n a b A B A1 A2 B' p1 _ IH1 p2 _ IH2 p3|
  n a b B B1 B2 A A1 p1 p2 _ IH p3|n A B a A' A'' B' _ IH p1 p2|
  n A B a b A1 A2 A3 p1 _ IH1 p2 _ IH2 p3|n A B a b B1 B2 p1 _ IH p2|
  n A B a b A1 A2 p1 _ IH p2|n A B a b B1 B2 B3 p1 _ IH1 p2 _ IH2 p3|
  n A B _ IH].
- exact: gk3chC Ha Hb.
- exact: gk3chF.
- apply: (gk3chIL (s := a) (t := b)); first by rewrite (perm_mem p3) mem_head.
    by apply: (gk3chW IH1) => v;
      rewrite ?inE ?(perm_mem p1) ?(perm_mem p3); subs.
  by apply: (gk3chW IH2) => v; rewrite ?inE ?(perm_mem p2) ?(perm_mem p3); subs.
- apply: (gk3chIR (s := a) (t := b)); first by rewrite (perm_mem p3) mem_head.
  by apply: (gk3chW IH) => v; rewrite ?inE ?(perm_mem p1) ?(perm_mem p2)
    ?(perm_mem p3); subs.
- apply: (gk3chKI (s := a)); first by rewrite (perm_mem p2) mem_head.
  apply: (gk3chW IH) => [v vA|//]; rewrite remNotK_in_iff (perm_mem p1).
  by rewrite mem_cat map_f.
- apply: (gk3chOL (s := a) (t := b)); first by rewrite (perm_mem p3) mem_head.
    by apply: (gk3chW IH1) => v;
      rewrite ?inE ?(perm_mem p1) ?(perm_mem p3); subs.
  by apply: (gk3chW IH2) => v; rewrite ?inE ?(perm_mem p2) ?(perm_mem p3); subs.
- apply: (gk3chOR (s := a) (t := b)); first by rewrite (perm_mem p2) mem_head.
  by apply: (gk3chW IH) => v; rewrite ?inE ?(perm_mem p1) ?(perm_mem p2); subs.
- apply: (gk3chAL (s := a) (t := b)); first by rewrite (perm_mem p2) mem_head.
  by apply: (gk3chW IH) => v; rewrite ?inE ?(perm_mem p1) ?(perm_mem p2); subs.
- apply: (gk3chAR (s := a) (t := b)); first by rewrite (perm_mem p3) mem_head.
    by apply: (gk3chW IH1) => v;
      rewrite ?inE ?(perm_mem p1) ?(perm_mem p3); subs.
  by apply: (gk3chW IH2) => v; rewrite ?inE ?(perm_mem p2) ?(perm_mem p3); subs.
exact: gk3chS.
Qed.

(* Derivations of the set calculus are derivations of the multiset
   calculus of the same height. *)
Lemma gk3ch_lkh n A B : gk3ch n A B -> lkh n A B.
Proof.
elim: n A B => [|n IHn] A B H.
  case: {-1}0 _ _ / H (erefl 0) => // [A' B' k Ha Hb|A' B' Hb] _.
    exact: lkhA Ha Hb.
  exact: lkhB.
case: {-1}n.+1 _ _ / H (erefl n.+1) => //.
- move=> m A0 B0 s t Hi H1 H2 [Em]; subst m; have p := perm_to_rem Hi.
  apply: (lkhIL (A := rem (s ⊃ t) A0) (perm_refl (s :: B0)) _ (perm_refl _)
    _ p); apply: IHn.
    apply: (inversionIL (t := t) (mem_head _ _)).
    by apply: (gk3chW H1) => v; rewrite ?inE ?(perm_mem p); subs.
  apply: (inversionIL2 (s := s) (mem_head _ _)).
  by apply: (gk3chW H2) => v; rewrite ?inE ?(perm_mem p); subs.
- move=> m A0 B0 s t Hi H [Em]; subst m; have p := perm_to_rem Hi.
  apply: (lkhIR (B := rem (s ⊃ t) B0) (perm_refl _) (perm_refl _) _ p).
  apply/IHn/(inversionIRh (s := s) (t := t) (mem_head _ _) (mem_head _ _)).
  by apply: (gk3chW H) => v; rewrite ?inE ?(perm_mem p); subs.
- move=> m A0 B0 s t Ha H [Em]; subst m; have p := perm_to_rem Ha.
  apply: (lkAL (A := rem (s ∧ t) A0) (perm_refl _) _ p); apply: IHn.
  apply: (inversionAL (s := s) (t := t)); rewrite ?inE ?eqxx ?orbT //.
  by apply: (gk3chW H) => v; rewrite ?inE ?(perm_mem p); subs.
- move=> m A0 B0 s t Ha H1 H2 [Em]; subst m; have p := perm_to_rem Ha.
  apply: (lkAR (B := rem (s ∧ t) B0) (perm_refl _) _ (perm_refl _) _ p);
    apply: IHn.
    apply: (inversionAR1h (t := t) (mem_head _ _)).
    by apply: (gk3chW H1) => v; rewrite ?inE ?(perm_mem p); subs.
  apply: (inversionAR2h (s := s) (mem_head _ _)).
  by apply: (gk3chW H2) => v; rewrite ?inE ?(perm_mem p); subs.
- move=> m A0 B0 s t Ho H1 H2 [Em]; subst m; have p := perm_to_rem Ho.
  apply: (lkOL (A := rem (s ∨ t) A0) (perm_refl _) _ (perm_refl _) _ p);
    apply: IHn.
    apply: (inversionOL1 (t := t) (mem_head _ _)).
    by apply: (gk3chW H1) => v; rewrite ?inE ?(perm_mem p); subs.
  apply: (inversionOL2 (s := s) (mem_head _ _)).
  by apply: (gk3chW H2) => v; rewrite ?inE ?(perm_mem p); subs.
- move=> m A0 B0 s t Ho H [Em]; subst m; have p := perm_to_rem Ho.
  apply: (lkOR (B := rem (s ∨ t) B0) (perm_refl _) _ p); apply: IHn.
  apply: (inversionOR (s := s) (t := t)); rewrite ?inE ?eqxx ?orbT //.
  by apply: (gk3chW H) => v; rewrite ?inE ?(perm_mem p); subs.
- move=> m A0 B0 s Hk H [Em]; subst m; have p := perm_to_rem Hk.
  apply: (lkhK (IHn _ _ H) _ p).
  by apply: perm_trans (unK_justKNoK A0) _; rewrite perm_catC.
by move=> m A0 B0 H [Em]; subst m; apply/lkhStep/IHn.
Qed.

(* The multiset calculus with heights is the set calculus with heights. *)
Lemma lkh_iff n A B : lkh n A B <-> gk3ch n A B.
Proof. by split=> [/lkh_gk3ch|/gk3ch_lkh]. Qed.

(* The multiset calculus is the set calculus. *)
Lemma gk3c_equi_lk A B : lk A B <-> gk3c A B.
Proof.
split=> [[n /lkh_iff H]|/gk3_height[n /lkh_iff H]]; last by exists n.
by apply/gk3_height; exists n.
Qed.

(* Heights can be raised. *)
Lemma multiStep n m A B : lkh n A B -> n <= m -> lkh m A B.
Proof. by move=> /lkh_iff H nm; apply/lkh_iff/(gk3h_hmon nm). Qed.

(* Derivability with heights only depends on the sets of formulas. *)
Lemma lkh_sub n A B A' B' : lkh n A B -> {subset A <= A'} ->
  {subset B <= B'} -> lkh n A' B'.
Proof. by move=> /lkh_iff H AA BB; apply/lkh_iff/(gk3chW H). Qed.

(* Permutation of both sides preserves derivations and heights. *)
Lemma lkPerm n B A : lkh n A B -> forall B' A', perm_eq A A' ->
  perm_eq B B' -> lkh n A' B'.
Proof.
by move=> H B' A' /perm_mem EA /perm_mem EB; apply: (lkh_sub H) => v;
  rewrite ?EA ?EB.
Qed.

(* Weakening on the left preserves heights. *)
Lemma leftWeakening A B w n : lkh n A B -> lkh n (w :: A) B.
Proof. by move=> H; apply: (lkh_sub H) => // v vA; rewrite inE vA orbT. Qed.

(* Weakening on the right preserves heights. *)
Lemma rightWeakening A B w n : lkh n A B -> lkh n A (w :: B).
Proof. by move=> H; apply: (lkh_sub H) => // v vB; rewrite inE vB orbT. Qed.

(* Rules with the principal formula in front. *)
Lemma lkOIL n A B a b :
  lkh n A (a :: B) -> lkh n (b :: A) B -> lkh n.+1 (a ⊃ b :: A) B.
Proof. by move=> H1 H2; apply: lkhIL H1 _ H2 _. Qed.

Lemma lkOIR n A B a b : lkh n (a :: A) (b :: B) -> lkh n.+1 A (a ⊃ b :: B).
Proof. by move=> H; apply: lkhIR H _. Qed.

Lemma lkOAL n A B a b : lkh n [:: a, b & A] B -> lkh n.+1 (a ∧ b :: A) B.
Proof. by move=> H; apply: lkAL H _. Qed.

Lemma lkOAR n A B a b :
  lkh n A (a :: B) -> lkh n A (b :: B) -> lkh n.+1 A (a ∧ b :: B).
Proof. by move=> H1 H2; apply: lkAR H1 _ H2 _. Qed.

Lemma lkOOR n A B a b : lkh n A [:: a, b & B] -> lkh n.+1 A (a ∨ b :: B).
Proof. by move=> H; apply: lkOR H _. Qed.

Lemma lkOOL n A B a b :
  lkh n (a :: A) B -> lkh n (b :: A) B -> lkh n.+1 (a ∨ b :: A) B.
Proof. by move=> H1 H2; apply: lkOL H1 _ H2 _. Qed.

Lemma lkOKI n A A'' B a :
  lkh n A [:: a] -> lkh n.+1 (map K A ++ A'') (K a :: B).
Proof. by move=> H; apply: lkhK H _ _. Qed.

(* The two first formulas of a side can be swapped. *)
Lemma swapLeft n A B a b : lkh n [:: a, b & A] B -> lkh n [:: b, a & A] B.
Proof. by move=> H; apply: (lkh_sub H) => // v; subs. Qed.

Lemma swapRight n A B a b : lkh n A [:: a, b & B] -> lkh n A [:: b, a & B].
Proof. by move=> H; apply: (lkh_sub H) => // v; subs. Qed.

(* Height-preserving inversion of the left implication rule, left
   premise. *)
Lemma inversionIL' h a b A B : lkh h (a ⊃ b :: A) B -> lkh h A (a :: B).
Proof.
move=> /lkh_iff H; apply/lkh_iff/(inversionIL (t := b) (mem_head _ _)).
by apply: (gk3chW H) => // v; subs.
Qed.

(* Height-preserving inversion of the left implication rule, right
   premise. *)
Lemma inversionIL2' h a b A B : lkh h (a ⊃ b :: A) B -> lkh h (b :: A) B.
Proof.
move=> /lkh_iff H; apply/lkh_iff/(inversionIL2 (s := a) (mem_head _ _)).
by apply: (gk3chW H) => // v; subs.
Qed.

(* Height-preserving inversion of the right implication rule. *)
Lemma inversionIR h a b A B : lkh h A (a ⊃ b :: B) -> lkh h (a :: A) (b :: B).
Proof.
move=> /lkh_iff H; apply/lkh_iff.
apply: (inversionIRh (s := a) (t := b) (mem_head _ _) (mem_head _ _)).
by apply: (gk3chW H) => v; subs.
Qed.

(* Height-preserving inversion of the right disjunction rule. *)
Lemma inversionOR' h a b A B : lkh h A (a ∨ b :: B) -> lkh h A [:: a, b & B].
Proof.
move=> /lkh_iff H; apply/lkh_iff/(inversionOR (s := a) (t := b));
  rewrite ?inE ?eqxx ?orbT //.
by apply: (gk3chW H) => // v; subs.
Qed.

(* Height-preserving inversion of the left disjunction rule, left
   premise. *)
Lemma inversionOL1' h a b A B : lkh h (a ∨ b :: A) B -> lkh h (a :: A) B.
Proof.
move=> /lkh_iff H; apply/lkh_iff/(inversionOL1 (t := b) (mem_head _ _)).
by apply: (gk3chW H) => // v; subs.
Qed.

(* Height-preserving inversion of the left disjunction rule, right
   premise. *)
Lemma inversionOL2' h a b A B : lkh h (a ∨ b :: A) B -> lkh h (b :: A) B.
Proof.
move=> /lkh_iff H; apply/lkh_iff/(inversionOL2 (s := a) (mem_head _ _)).
by apply: (gk3chW H) => // v; subs.
Qed.

(* Height-preserving inversion of the left conjunction rule. *)
Lemma inversionAL' h a b A B : lkh h (a ∧ b :: A) B -> lkh h [:: a, b & A] B.
Proof.
move=> /lkh_iff H; apply/lkh_iff/(inversionAL (s := a) (t := b));
  rewrite ?inE ?eqxx ?orbT //.
by apply: (gk3chW H) => // v; subs.
Qed.

(* Height-preserving inversion of the right conjunction rule, left
   premise. *)
Lemma inversionAR1 h a b A B : lkh h A (a ∧ b :: B) -> lkh h A (a :: B).
Proof.
move=> /lkh_iff H; apply/lkh_iff/(inversionAR1h (t := b) (mem_head _ _)).
by apply: (gk3chW H) => // v; subs.
Qed.

(* Height-preserving inversion of the right conjunction rule, right
   premise. *)
Lemma inversionAR2 h a b A B : lkh h A (a ∧ b :: B) -> lkh h A (b :: B).
Proof.
move=> /lkh_iff H; apply/lkh_iff/(inversionAR2h (s := a) (mem_head _ _)).
by apply: (gk3chW H) => // v; subs.
Qed.

(* Height-preserving contraction on both sides. *)
Lemma lk_contraction h A B c :
  (lkh h [:: c, c & A] B -> lkh h (c :: A) B) /\
  (lkh h A [:: c, c & B] -> lkh h A (c :: B)).
Proof. by split=> H; apply: (lkh_sub H) => // v; subs. Qed.

(* The multiset calculus has the structural properties. *)
Lemma structuralProperties :
  [/\ structRightWeakening lkh, structLeftContraction lkh,
      structRightContraction lkh, structLeftWeakening lkh &
      PermutationExchange lkh].
Proof.
split=> [h A B a|h A B a|h A B a|h A B a|h A A' B B' H pA pB].
- exact: rightWeakening.
- exact: (lk_contraction _ _ _ _).1.
- exact: (lk_contraction _ _ _ _).2.
- exact: leftWeakening.
exact: lkPerm H _ _ pA pB.
Qed.

(* Weakening on the left. *)
Lemma weakLeft n A A' B : lkh n A B -> {subset A <= A'} -> lkh n A' B.
Proof. by move=> H AA; apply: lkh_sub H AA _. Qed.

(* Weakening on the right. *)
Lemma weakRight n A B B' : lkh n A B -> {subset B <= B'} -> lkh n A B'.
Proof. by move=> H BB; apply: lkh_sub H _ BB. Qed.

(* Contexts with the same elements on the left. *)
Lemma contractionLeft n A A' B : {subset A <= A'} -> {subset A' <= A} ->
  lkh n A B <-> lkh n A' B.
Proof.
by move=> AA AA'; split=> H; [apply: weakLeft AA|apply: weakLeft AA'].
Qed.

(* Contexts with the same elements on the right. *)
Lemma contractionRight n A B B' : {subset B <= B'} -> {subset B' <= B} ->
  lkh n A B <-> lkh n A B'.
Proof.
by move=> BB BB'; split=> H; [apply: weakRight BB|apply: weakRight BB'].
Qed.

(* Cut elimination for the multiset calculus. *)
Lemma cutElimination' A c B : lk A (c :: B) -> lk (c :: A) B -> lk A B.
Proof.
move=> /gk3c_equi_lk H1 /gk3c_equi_lk H2; apply/gk3c_equi_lk.
exact: cutElimination H1 H2.
Qed.

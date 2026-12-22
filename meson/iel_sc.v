(* The sequent calculus of IEL: weakening, inversion, cut elimination,
   agreement with natural deduction, disjunction property.

   Transcription in mathcomp style of the first half of the file
   decidability.v (and of the context functions of toolbox.v) of
   C. Hagemeier and D. Kirst, "Constructive and Mechanised Meta-Theory of
   IEL and Similar Modal Logics" (Coq development, github uds-psl/
   intuitionistic-epistemic-logic, branch extension).  Private comparison
   copy, not to be published.

   Contexts are sequences used as sets.  Cut elimination ([gen_cut]) is
   proved by induction on the cut formula, then on the two derivations,
   without derivation heights; the height-bounded calculus [genh] is
   kept for its own results (weakening, inversion).

   Definitions:
     remNotK G == the formulas s such that K s is in G
        unK G == G and remNotK G: the context of the premise of the
                 right rule for K
     gen D G s == the cut-free sequent calculus
   genh D n G s == the same, with derivations of height at most n *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Meson Require Import iel_forms iel_nd.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Implicit Types (D : dtype) (G O : seq form) (s t u : form).

Definition remNotK G := pmap (fun f => if f is K s then Some s else None) G.
Definition unK G := G ++ remNotK G.

(* The unboxed formulas of a context. *)
Lemma remNotK_in_iff G s : (s \in remNotK G) = (K s \in G).
Proof.
rewrite mem_pmap; apply/mapP/idP => [[[] // x Hx [->]] //|Hs].
by exists (K s).
Qed.

(* The formulas of [unK G]. *)
Lemma unK_in_iff G s : (s \in unK G) = (s \in G) || (K s \in G).
Proof. by rewrite mem_cat remNotK_in_iff. Qed.

(* [unK] is monotone. *)
Lemma unK_incl G O : {subset G <= O} -> {subset unK G <= unK O}.
Proof.
by move=> GO s; rewrite !unK_in_iff => /orP[/GO|/GO] ->; rewrite ?orbT.
Qed.

(* A context is in its [unK]. *)
Lemma unK_sub G : {subset G <= unK G}.
Proof. by move=> s; rewrite unK_in_iff => ->. Qed.

Definition notK G := [seq f <- G | if f is K _ then false else true].

(* [remNotK] is monotone. *)
Lemma remNotK_subset G O : {subset G <= O} -> {subset remNotK G <= remNotK O}.
Proof. by move=> GO s; rewrite !remNotK_in_iff => /GO. Qed.

(* [remNotK] respects permutations. *)
Lemma remNotK_perm G O : perm_eq G O -> perm_eq (remNotK G) (remNotK O).
Proof. by move=> GO; apply: perm_pmap. Qed.

(* [unK] respects permutations. *)
Lemma unK_perm G O : perm_eq G O -> perm_eq (unK G) (unK O).
Proof. by move=> GO; rewrite perm_cat // remNotK_perm. Qed.

(* A context splits into its unboxed part and its boxed part. *)
Lemma unK_justKNoK G : perm_eq G (notK G ++ map K (remNotK G)).
Proof.
elim: G => // -[a|a b|a b|a b||k] G IH //=; rewrite ?perm_cons //.
by rewrite perm_sym -cat1s perm_catCA /= perm_cons perm_sym.
Qed.

Section Properties.

Variable E : seq form -> form -> Prop.

Definition Monotonicity := forall G O s, {subset G <= O} -> E G s -> E O s.
Definition Reflexivity := forall G s, s \in G -> E G s.
Definition Cut := forall G s t, E G s -> E (s :: G) t -> E G t.
Definition Consistency := exists s, ~ E [::] s.
Definition CharFal := forall G, E G ⊥ <-> forall s, E G s.
Definition CharImp := forall G s t, E G (s ⊃ t) <-> E (s :: G) t.
Definition CharAnd :=
  forall G s t, E G (s ∧ t) <-> forall u, E [:: s, t & G] u -> E G u.
Definition CharOr :=
  forall G s t, E G (s ∨ t) <-> forall u, E (s :: G) u -> E (t :: G) u -> E G u.

End Properties.

Inductive gen D : seq form -> form -> Prop :=
| genV G k : Var k \in G -> gen D G (Var k)
| genF G u : ⊥ \in G -> gen D G u
| genIR G s t : gen D (s :: G) t -> gen D G (s ⊃ t)
| genIL G s t u : s ⊃ t \in G -> gen D G s -> gen D (t :: G) u -> gen D G u
| genAL G s t u : s ∧ t \in G -> gen D [:: s, t & G] u -> gen D G u
| genAR G s t : gen D G s -> gen D G t -> gen D G (s ∧ t)
| genOL G s t u : s ∨ t \in G -> gen D (s :: G) u -> gen D (t :: G) u ->
    gen D G u
| genOR1 G s t : gen D G s -> gen D G (s ∨ t)
| genOR2 G s t : gen D G t -> gen D G (s ∨ t)
| genKI G s : gen D (unK G) s -> gen D G (K s)
| genKB G s : D = normal -> gen D G (K ⊥) -> gen D G s.

Section Gen.

Variable D : dtype.

Local Notation gen := (gen D).

(* Inclusion in an extended context. *)
Lemma sub_cons2 G O x : {subset G <= O} -> {subset x :: G <= x :: O}.
Proof.
by move=> GO u; rewrite !inE => /predU1P[->|/GO->]; rewrite ?eqxx ?orbT.
Qed.

(* Inclusion in an extended context. *)
Lemma sub_cons x G : {subset G <= x :: G}.
Proof. by move=> v Hv; rewrite inE Hv orbT. Qed.

(* Inclusion in a context extended in the middle. *)
Lemma sub_mid x O O' : {subset x :: O' <= x :: O ++ O'}.
Proof.
by move=> v; rewrite !inE mem_cat => /orP[->|->]; rewrite ?orbT.
Qed.

(* Weakening. *)
Lemma gen_mono : Monotonicity gen.
Proof.
move=> G O s GO H; elim: H O GO => {G s} [G k Hk|G u Hu|G s t _ IH|
  G s t u Hi _ IH1 _ IH2|G s t u Ha _ IH|G s t _ IH1 _ IH2|
  G s t u Ho _ IH1 _ IH2|G s t _ IH|G s t _ IH|G s _ IH|G s E _ IH] O GO.
- exact/genV/GO.
- exact/genF/GO.
- exact/genIR/IH/sub_cons2.
- exact: genIL (GO _ Hi) (IH1 _ GO) (IH2 _ (sub_cons2 GO)).
- exact: genAL (GO _ Ha) (IH _ (sub_cons2 (sub_cons2 GO))).
- exact: genAR (IH1 _ GO) (IH2 _ GO).
- exact: genOL (GO _ Ho) (IH1 _ (sub_cons2 GO)) (IH2 _ (sub_cons2 GO)).
- exact/genOR1/IH.
- exact/genOR2/IH.
- exact/genKI/IH/unK_incl.
- exact: genKB E (IH _ GO).
Qed.

Lemma genW G O s : gen G s -> {subset G <= O} -> gen O s.
Proof. by move=> H GO; apply: gen_mono GO H. Qed.

(* Initial sequents hold for all formulas. *)
Lemma genA : Reflexivity gen.
Proof.
move=> G s; elim: s G => [a IHa|a IHa b IHb|a IHa b IHb|a IHa b IHb||k] G Hs.
- by apply/genKI/IHa; rewrite unK_in_iff Hs orbT.
- apply/genIR/(genIL (s := a) (t := b)); first by rewrite inE Hs orbT.
    by apply: IHa; rewrite mem_head.
  by apply: IHb; rewrite mem_head.
- apply: genAL Hs _; apply: genAR; [apply: IHa|apply: IHb];
  by rewrite !inE eqxx ?orbT.
- apply: genOL Hs _ _; [apply/genOR1/IHa|apply/genOR2/IHb]; exact: mem_head.
- exact: genF.
- exact: genV.
Qed.

(* Permuting the context. *)
Lemma genPerm G O s : gen G s -> perm_eq G O -> gen O s.
Proof. by move=> H /perm_mem GO; apply: genW H _ => u; rewrite GO. Qed.

End Gen.

Arguments genW {D G O s}.

Section CutElimination.

Variable D : dtype.

Local Notation gen := (gen D).

(* Inclusion in a context extended with the cut formula. *)
Lemma sub_cut B G O x : {subset G <= B :: O} -> {subset x :: G <= B :: x :: O}.
Proof.
move=> GO u; rewrite !inE => /predU1P[->|/GO]; first by rewrite eqxx orbT.
by rewrite inE => /orP[->|->]; rewrite ?orbT.
Qed.

(* Cut on [B] when [B] is not principal in the right premise: the
   principal cases are the hypotheses [pImp], [pAnd], [pOr] and [pK]. *)
Lemma cut_right B G O A :
  (if B is Var _ then false else B != ⊥) ->
  (forall s t O' A', B = s ⊃ t -> {subset G <= O'} ->
     gen O' s -> gen (t :: O') A' -> gen O' A') ->
  (forall s t O' A', B = s ∧ t -> {subset G <= O'} ->
     gen [:: s, t & O'] A' -> gen O' A') ->
  (forall s t O' A', B = s ∨ t -> {subset G <= O'} ->
     gen (s :: O') A' -> gen (t :: O') A' -> gen O' A') ->
  (forall s O' A', B = K s -> {subset G <= O'} ->
     gen (s :: unK O') A' -> gen (unK O') A') ->
  gen O A -> forall O', {subset O <= B :: O'} -> {subset G <= O'} ->
  gen O' A.
Proof.
move=> hB pImp pAnd pOr pK H; elim: H => {O A} [O k Hk|O u Hu|O s t _ IH|
  O s t u Hi _ IH1 _ IH2|O s t u Ha _ IH|O s t _ IH1 _ IH2|
  O s t u Ho _ IH1 _ IH2|O s t _ IH|O s t _ IH|O s _ IH|O s E _ IH]
  O' OO' GO'.
- by apply: genV; move: (OO' _ Hk); rewrite inE => /predU1P[EB|//];
    rewrite -EB in hB.
- by apply: genF; move: (OO' _ Hu); rewrite inE => /predU1P[EB|//];
    rewrite -EB eqxx in hB.
- by apply/genIR/IH; [apply: sub_cut|move=> v /GO' Hv; rewrite inE Hv orbT].
- have H1 := IH1 _ OO' GO'.
  have H2 : gen (t :: O') u.
    by apply: IH2 (sub_cut OO') _ => v /GO' Hv; rewrite inE Hv orbT.
  case/predU1P: (OO' _ Hi) => [EB|Hi']; first exact: pImp (esym EB) GO' H1 H2.
  exact: genIL Hi' H1 H2.
- have H1 : gen [:: s, t & O'] u.
    by apply: IH (sub_cut (sub_cut OO')) _ => v /GO' Hv; rewrite !inE Hv !orbT.
  case/predU1P: (OO' _ Ha) => [EB|Ha']; first exact: pAnd (esym EB) GO' H1.
  exact: genAL Ha' H1.
- exact: genAR (IH1 _ OO' GO') (IH2 _ OO' GO').
- have H1 : gen (s :: O') u.
    by apply: IH1 (sub_cut OO') _ => v /GO' Hv; rewrite inE Hv orbT.
  have H2 : gen (t :: O') u.
    by apply: IH2 (sub_cut OO') _ => v /GO' Hv; rewrite inE Hv orbT.
  case/predU1P: (OO' _ Ho) => [EB|Ho']; first exact: pOr (esym EB) GO' H1 H2.
  exact: genOL Ho' H1 H2.
- exact/genOR1/IH.
- exact/genOR2/IH.
- have sub v : v \in unK O -> (K v == B) || (v \in B :: unK O').
    rewrite unK_in_iff inE unK_in_iff => /orP[/OO'|/OO'].
      by rewrite inE => /orP[->|->]; rewrite ?orbT.
    by rewrite inE => /orP[->|->]; rewrite ?orbT.
  apply: genKI; case EB: B => [b|||||] in sub *.
    apply: (pK _ _ _ EB GO'); apply: IH => [v /sub|v /GO'/unK_sub].
      by rewrite EB !inE => /orP[/eqP[->]|/orP[->|->]]; rewrite ?eqxx ?orbT.
    by rewrite inE => ->; rewrite orbT.
  1-5: apply: (IH) => [v /sub|v /GO'/unK_sub];
    by rewrite ?EB ?inE // => /orP[]; rewrite ?orbT.
- exact: genKB E (IH _ OO' GO').
Qed.

(* Cut is admissible. *)
Lemma gen_cut : Cut gen.
Proof.
move=> G B; elim: {B}(fsize B).+1 {-2}B (ltnSn (fsize B)) G => // m IHm B.
rewrite ltnS => sB G A HB; elim: HB A sB => {G B} [G k Hk|G u Hu|G s t Hst _|
  G s t u Hi H1 _ _ IH|G s t u Ha _ IH|G s t Hs _ Ht _|
  G s t u Ho _ IH1 _ IH2|G s t Hs _|G s t Ht _|G s Hs _|G s E HK _] A sB HA.
- by apply: (genW HA) => v; rewrite inE => /predU1P[->|].
- exact: genF.
- have [ss st] : fsize s < m /\ fsize t < m.
    by split; apply: leq_trans sB; rewrite /= ltnS ?leq_addr ?leq_addl.
  apply: (@cut_right (s ⊃ t) G _ A _ _ _ _ _ HA G) => //.
  move=> _ _ O' A' [<- <-] GO Hs Ht.
  exact: (IHm _ st _ _ (IHm _ ss _ _ Hs (genW Hst (sub_cons2 GO))) Ht).
- exact: (genIL Hi H1 (IH _ sB (genW HA (@sub_mid _ [:: _] _)))).
- exact: (genAL Ha (IH _ sB (genW HA (@sub_mid _ [:: _; _] _)))).
- have [ss st] : fsize s < m /\ fsize t < m.
    by split; apply: leq_trans sB; rewrite /= ltnS ?leq_addr ?leq_addl.
  apply: (@cut_right (s ∧ t) G _ A _ _ _ _ _ HA G) => //.
  move=> _ _ O' A' [<- <-] GO H.
  have GO' : {subset G <= t :: O'} by move=> v /GO Hv; rewrite inE Hv orbT.
  exact: (IHm _ st _ _ (genW Ht GO) (IHm _ ss _ _ (genW Hs GO') H)).
- exact: (genOL Ho (IH1 _ sB (genW HA (@sub_mid _ [:: _] _)))
                   (IH2 _ sB (genW HA (@sub_mid _ [:: _] _)))).
- have ss : fsize s < m by apply: leq_trans sB; rewrite /= ltnS leq_addr.
  apply: (@cut_right (s ∨ t) G _ A _ _ _ _ _ HA G) => //.
  by move=> _ _ O' A' [<- _] GO H _; apply: (IHm _ ss _ _ (genW Hs GO) H).
- have st : fsize t < m by apply: leq_trans sB; rewrite /= ltnS leq_addl.
  apply: (@cut_right (s ∨ t) G _ A _ _ _ _ _ HA G) => //.
  by move=> _ _ O' A' [_ <-] GO _ H; apply: (IHm _ st _ _ (genW Ht GO) H).
- apply: (@cut_right (K s) G _ A _ _ _ _ _ HA G) => //.
  by move=> _ O' A' [<-] GO H; apply: (IHm _ sB _ _ (genW Hs (unK_incl GO)) H).
- exact: genKB E HK.
Qed.

End CutElimination.

Section Characterisation.

Variable D : dtype.

Local Notation gen := (gen D).

(* Cut against a sequent with a single hypothesis. *)
Lemma genCW G s t : gen G s -> gen [:: s] t -> gen G t.
Proof.
move=> Hs Ht; apply: gen_cut Hs (genW Ht _) => v.
by rewrite inE => /eqP->; rewrite mem_head.
Qed.

(* Falsity entails everything. *)
Lemma gen_fal : CharFal gen.
Proof.
move=> G; split=> [HF s|]; last exact.
by apply: gen_cut HF _; apply/genF/mem_head.
Qed.

(* Implication is characterised by the deduction theorem. *)
Lemma gen_imp : CharImp gen.
Proof.
move=> G s t; split=> [H|]; last exact: genIR.
apply: gen_cut (genW H (@sub_cons _ _)) _.
by apply: (genIL (s := s) (t := t)); rewrite ?mem_head //; apply: genA;
  rewrite !inE eqxx ?orbT.
Qed.

(* Conjunction is characterised by its elimination. *)
Lemma gen_and : CharAnd gen.
Proof.
move=> G s t; split=> [H u Hu|H].
  apply: gen_cut H (genAL (s := s) (t := t) (mem_head _ _) _).
  by apply: (genW Hu) => v; rewrite !inE => /or3P[] ->; rewrite ?orbT.
by apply: H; apply: genAR; apply: genA; rewrite !inE eqxx ?orbT.
Qed.

(* Both conjuncts of a derivable conjunction are derivable. *)
Lemma gen_and_both G s t : gen G (s ∧ t) -> gen G s /\ gen G t.
Proof.
by move=> /gen_and H; split; apply: H; apply: genA; rewrite !inE eqxx ?orbT.
Qed.

(* Disjunction is characterised by its elimination. *)
Lemma gen_or : CharOr gen.
Proof.
move=> G s t; split=> [H u Hs Ht|H].
  apply: gen_cut H (genOL (s := s) (t := t) (mem_head _ _) _ _).
    by apply: (genW Hs) => v; rewrite !inE => /orP[] ->; rewrite ?orbT.
  by apply: (genW Ht) => v; rewrite !inE => /orP[] ->; rewrite ?orbT.
by apply: H; [apply: genOR1|apply: genOR2]; apply/genA/mem_head.
Qed.

(* The sequent calculus is sound for natural deduction. *)
Lemma gen2nd G s : gen G s -> nd D G s.
Proof.
elim=> {G s} [G k Hk|G u Hu|G s t _ IH|G s t u Hi _ IH1 _ IH2|
  G s t u Ha _ IH|G s t _ IH1 _ IH2|G s t u Ho _ IH1 _ IH2|G s t _ IH|
  G s t _ IH|G s _ IH|G s E _ IH].
- exact: ndA.
- exact/ndE/ndA.
- exact: ndII.
- by apply: ndIE (ndII IH2) _; apply: ndIE IH1; apply: ndA.
- have Hs := ndCEL (ndA D Ha); have Ht := ndCER (ndA D Ha).
  exact: ndIE (ndIE (ndII (ndII IH)) Ht) Hs.
- exact: ndCI.
- exact: ndDE (ndA _ Ho) (ndII IH1) (ndII IH2).
- exact: ndDIL.
- exact: ndDIR.
- apply: (ndW (G := G ++ map K (remNotK G))); last first.
    move=> v; rewrite mem_cat; case/orP => // /mapP[w].
    by rewrite remNotK_in_iff => ? ->.
  apply: (ndKKrupski (L1 := remNotK G)); apply: (ndW IH) => v.
  by rewrite unK_in_iff !mem_cat -remNotK_in_iff => /orP[]->; rewrite ?orbT.
- by apply/ndE/(ndIE (ndIntRefl E IH)); apply/ndII/ndA/mem_head.
Qed.

(* Natural deduction is sound for the sequent calculus. *)
Lemma nd2gen G s : nd D G s -> gen G s.
Proof.
elim=> {G s} [G s Hs|G s _ /gen_fal IH|G s t _ IH|G s t _ IH1 _ IH2|
  G s t _ IH|G s _ IH|G s t _ IH|G s t _ IH|G s t _ IH1 _ IH2|G s t _ IH|
  G s t _ IH|G s t u _ IH1 _ IH2 _ IH3|G s E _ IH].
- exact: genA.
- exact: IH.
- exact: genIR.
- exact/(gen_cut IH2)/gen_imp.
- apply/genIR/(gen_cut (genW IH (@sub_cons _ _)))/genKI.
  apply: (genIL (s := s) (t := t)); last by apply/genA/mem_head.
    by rewrite unK_in_iff !inE eqxx !orbT.
  by apply: genA; rewrite unK_in_iff !inE eqxx !orbT.
- by apply/genKI/(genW IH) => v Hv; rewrite unK_in_iff Hv.
- exact: (proj1 (gen_and_both IH)).
- exact: (proj2 (gen_and_both IH)).
- exact: genAR.
- exact: genOR1.
- exact: genOR2.
- apply: (proj1 (gen_or _ _ _) IH1).
    apply: gen_cut (genW IH2 (@sub_cons _ _)) _.
    apply: (genIL (s := s) (t := u)); first by rewrite mem_head.
      by apply: genA; rewrite !inE eqxx ?orbT.
    by apply/genA/mem_head.
  apply: gen_cut (genW IH3 (@sub_cons _ _)) _.
  apply: (genIL (s := t) (t := u)); first by rewrite mem_head.
    by apply: genA; rewrite !inE eqxx ?orbT.
  by apply/genA/mem_head.
- apply/genIR/(gen_cut (genW IH (@sub_cons _ _))).
  apply: (genKB _ E); apply: genKI.
  apply: (genIL (s := s) (t := ⊥)); first by rewrite unK_in_iff !inE eqxx !orbT.
    by apply: genA; rewrite unK_in_iff !inE eqxx !orbT.
  by apply/genF/mem_head.
Qed.

(* Natural deduction and the sequent calculus agree. *)
Lemma ndgen_iff G s : nd D G s <-> gen G s.
Proof. by split=> [/nd2gen|/gen2nd]. Qed.

(* Disjunction property of the sequent calculus. *)
Lemma disjunction_SC s t : gen [::] (s ∨ t) -> gen [::] s \/ gen [::] t.
Proof.
move E1 : [::] => G; move E2 : (s ∨ t) => u H.
case: H E1 E2 => //.
- by move=> ? ? H E; rewrite -E in H.
- by move=> ? ? ? ? H _ _ E; rewrite -E in H.
- by move=> ? ? ? ? H _ E; rewrite -E in H.
- by move=> ? ? ? ? H _ _ E; rewrite -E in H.
- by move=> ? ? ? H _ [-> _]; left.
- by move=> ? ? ? H _ [_ ->]; right.
- by move=> ? ? E H _ _; left; apply: (genKB _ E H).
Qed.

(* Disjunction property of natural deduction. *)
Lemma disjunction_ND s t : nd D [::] (s ∨ t) -> nd D [::] s \/ nd D [::] t.
Proof. by move=> /nd2gen/disjunction_SC[] /gen2nd; [left|right]. Qed.

End Characterisation.

(* The sequent calculus with derivations of bounded height. *)
Inductive genh D : nat -> seq form -> form -> Prop :=
| genhV G k : Var k \in G -> genh D 0 G (Var k)
| genhF G u : ⊥ \in G -> genh D 0 G u
| genhIR n G s t : genh D n (s :: G) t -> genh D n.+1 G (s ⊃ t)
| genhIL n G s t u : s ⊃ t \in G -> genh D n G s -> genh D n (t :: G) u ->
    genh D n.+1 G u
| genhAL n G s t u : s ∧ t \in G -> genh D n [:: s, t & G] u ->
    genh D n.+1 G u
| genhAR n G s t : genh D n G s -> genh D n G t -> genh D n.+1 G (s ∧ t)
| genhOL n G s t u : s ∨ t \in G -> genh D n (s :: G) u ->
    genh D n (t :: G) u -> genh D n.+1 G u
| genhOR1 n G s t : genh D n G s -> genh D n.+1 G (s ∨ t)
| genhOR2 n G s t : genh D n G t -> genh D n.+1 G (s ∨ t)
| genhKI n G s : genh D n (unK G) s -> genh D n.+1 G (K s)
| genhS n G s : genh D n G s -> genh D n.+1 G s
| genhKB n G s : D = normal -> genh D n G (K ⊥) -> genh D n.+1 G s.

Section Height.

Variable D : dtype.

Local Notation genh := (genh D).

(* Weakening preserves the height. *)
Lemma genhW n G O s : genh n G s -> {subset G <= O} -> genh n O s.
Proof.
move=> H; elim: H O => {n G s} [G k Hk|G u Hu|n G s t _ IH|
  n G s t u Hi _ IH1 _ IH2|n G s t u Ha _ IH|n G s t _ IH1 _ IH2|
  n G s t u Ho _ IH1 _ IH2|n G s t _ IH|n G s t _ IH|n G s _ IH|n G s _ IH|
  n G s E _ IH] O GO.
- exact/genhV/GO.
- exact/genhF/GO.
- exact/genhIR/IH/sub_cons2.
- exact: genhIL (GO _ Hi) (IH1 _ GO) (IH2 _ (sub_cons2 GO)).
- exact: genhAL (GO _ Ha) (IH _ (sub_cons2 (sub_cons2 GO))).
- exact: genhAR (IH1 _ GO) (IH2 _ GO).
- exact: genhOL (GO _ Ho) (IH1 _ (sub_cons2 GO)) (IH2 _ (sub_cons2 GO)).
- exact/genhOR1/IH.
- exact/genhOR2/IH.
- exact/genhKI/IH/unK_incl.
- exact/genhS/IH.
- exact: genhKB E (IH _ GO).
Qed.

(* Increasing the bound preserves derivability. *)
Lemma genhInc n1 n2 G s : genh n1 G s -> n1 <= n2 -> genh n2 G s.
Proof.
move=> H /subnK <-; elim: (n2 - n1) => // k IH.
by rewrite addSn; apply: genhS.
Qed.

(* A sequent is derivable if and only if it has a derivation of bounded
   height. *)
Lemma genh_iff_gen G s : gen D G s <-> exists n, genh n G s.
Proof.
split=> [|[n]]; last first.
  elim=> {n G s} [G k Hk|G u Hu|n G s t _ IH|n G s t u Hi _ IH1 _ IH2|
    n G s t u Ha _ IH|n G s t _ IH1 _ IH2|n G s t u Ho _ IH1 _ IH2|
    n G s t _ IH|n G s t _ IH|n G s _ IH|n G s _ IH|n G s E _ IH].
  - exact: genV.
  - exact: genF.
  - exact: genIR.
  - exact: genIL Hi IH1 IH2.
  - exact: genAL Ha IH.
  - exact: genAR.
  - exact: genOL Ho IH1 IH2.
  - exact: genOR1.
  - exact: genOR2.
  - exact: genKI.
  - exact: IH.
  - exact: genKB _ E IH.
have inc n1 n2 G1 G2 s1 s2 : genh n1 G1 s1 -> genh n2 G2 s2 ->
    genh (maxn n1 n2) G1 s1 /\ genh (maxn n1 n2) G2 s2.
  by move=> H1 H2; split; [apply: genhInc H1 (leq_maxl _ _)|
                           apply: genhInc H2 (leq_maxr _ _)].
elim=> {G s} [G k Hk|G u Hu|G s t _ [n IH]|G s t u Hi _ [n1 IH1] _ [n2 IH2]|
  G s t u Ha _ [n IH]|G s t _ [n1 IH1] _ [n2 IH2]|
  G s t u Ho _ [n1 IH1] _ [n2 IH2]|G s t _ [n IH]|G s t _ [n IH]|
  G s _ [n IH]|G s E _ [n IH]].
- by exists 0; apply: genhV.
- by exists 0; apply: genhF.
- by exists n.+1; apply: genhIR.
- by have [H1 H2] := inc _ _ _ _ _ _ IH1 IH2; exists (maxn n1 n2).+1;
    apply: genhIL Hi H1 H2.
- by exists n.+1; apply: genhAL Ha IH.
- by have [H1 H2] := inc _ _ _ _ _ _ IH1 IH2; exists (maxn n1 n2).+1;
    apply: genhAR H1 H2.
- by have [H1 H2] := inc _ _ _ _ _ _ IH1 IH2; exists (maxn n1 n2).+1;
    apply: genhOL Ho H1 H2.
- by exists n.+1; apply: genhOR1.
- by exists n.+1; apply: genhOR2.
- by exists n.+1; apply: genhKI.
- by exists n.+1; apply: genhKB E IH.
Qed.

(* Height-preserving removal of a left formula [B] from a context that
   contains [L], when the left rule of [B] is admissible for such
   contexts. *)
Lemma genh_inv B (L : seq form) n G O C :
  (match B with Var _ | K _ | Bot => false | _ => true end) ->
  (forall s t m O' u, B = s ∧ t -> {subset L <= O'} ->
     genh m [:: s, t & O'] u -> genh m O' u) ->
  (forall s t m O' u, B = s ∨ t -> {subset L <= O'} ->
     genh m (s :: O') u -> genh m (t :: O') u -> genh m O' u) ->
  (forall s t m O' u, B = s ⊃ t -> {subset L <= O'} ->
     genh m O' s -> genh m (t :: O') u -> genh m O' u) ->
  genh n G C -> {subset G <= B :: O} -> {subset L <= O} -> genh n O C.
Proof.
move=> hB pAnd pOr pImp H; elim: H O => {n G C} [G k Hk|G u Hu|n G s t _ IH|
  n G s t u Hi _ IH1 _ IH2|n G s t u Ha _ IH|n G s t _ IH1 _ IH2|
  n G s t u Ho _ IH1 _ IH2|n G s t _ IH|n G s t _ IH|n G s _ IH|n G s _ IH|
  n G s E _ IH] O GO LO.
- by apply: genhV; case/predU1P: (GO _ Hk) => // EB; rewrite -EB in hB.
- by apply: genhF; case/predU1P: (GO _ Hu) => // EB; rewrite -EB in hB.
- apply/genhIR/IH; first exact: sub_cut.
  by move=> v /LO; apply: sub_cons.
- have H1 := IH1 _ GO LO.
  have H2 : genh n (t :: O) u.
    by apply: IH2 (sub_cut GO) _ => v /LO; apply: sub_cons.
  case/predU1P: (GO _ Hi) => [EB|Hi']; last exact: genhIL Hi' H1 H2.
  exact/genhS/(pImp _ _ _ _ _ (esym EB) LO H1 H2).
- have H1 : genh n [:: s, t & O] u.
    by apply: IH (sub_cut (sub_cut GO)) _ => v /LO /sub_cons /sub_cons.
  case/predU1P: (GO _ Ha) => [EB|Ha']; last exact: genhAL Ha' H1.
  exact/genhS/(pAnd _ _ _ _ _ (esym EB) LO H1).
- exact: genhAR (IH1 _ GO LO) (IH2 _ GO LO).
- have H1 : genh n (s :: O) u.
    by apply: IH1 (sub_cut GO) _ => v /LO; apply: sub_cons.
  have H2 : genh n (t :: O) u.
    by apply: IH2 (sub_cut GO) _ => v /LO; apply: sub_cons.
  case/predU1P: (GO _ Ho) => [EB|Ho']; last exact: genhOL Ho' H1 H2.
  exact/genhS/(pOr _ _ _ _ _ (esym EB) LO H1 H2).
- exact/genhOR1/IH.
- exact/genhOR2/IH.
- apply/genhKI/IH => v; last by move=> /LO /unK_sub.
  move=> /[!unK_in_iff] /orP[/GO|/GO].
    by rewrite !inE unK_in_iff => /orP[->|->]; rewrite ?orbT.
  rewrite !inE unK_in_iff => /predU1P[EB|->]; last by rewrite !orbT.
  by rewrite -EB in hB.
- exact/genhS/IH.
- exact: genhKB E (IH _ GO LO).
Qed.

(* Height-preserving inversion of the left rule for conjunction. *)
Lemma inversionAnd G s t C n :
  genh n (s ∧ t :: G) C -> genh n [:: s, t & G] C.
Proof.
move=> H; apply: (genh_inv (B := s ∧ t) (L := [:: s; t])) H _ _ => //.
- move=> _ _ m O' u [<- <-] LO H; apply: (genhW H) => v.
  by rewrite !inE => /or3P[] // /eqP->; apply: LO; rewrite !inE eqxx ?orbT.
- by move=> v; rewrite !inE => /orP[->|->]; rewrite ?orbT.
- by move=> v; rewrite !inE => /orP[] ->; rewrite ?orbT.
Qed.

(* Height-preserving inversion of the left rule for disjunction, left
   branch. *)
Lemma inversionOR1 G s t C n :
  s \in G -> genh n (s ∨ t :: G) C -> genh n G C.
Proof.
move=> sG H; apply: (genh_inv (B := s ∨ t) (L := [:: s])) H _ _ => //.
- move=> _ _ m O' u [<- _] LO H _; apply: (genhW H) => v.
  by rewrite inE => /predU1P[->|//]; apply: LO; rewrite mem_head.
- by move=> v; rewrite inE => /eqP->.
Qed.

(* Height-preserving inversion of the left rule for disjunction, right
   branch. *)
Lemma inversionOR2 G s t C n :
  t \in G -> genh n (s ∨ t :: G) C -> genh n G C.
Proof.
move=> tG H; apply: (genh_inv (B := s ∨ t) (L := [:: t])) H _ _ => //.
- move=> _ _ m O' u [_ <-] LO _ H; apply: (genhW H) => v.
  by rewrite inE => /predU1P[->|//]; apply: LO; rewrite mem_head.
- by move=> v; rewrite inE => /eqP->.
Qed.

(* Height-preserving inversion of the left rule for implication. *)
Lemma inversionIL G s t r n :
  t \in G -> genh n (s ⊃ t :: G) r -> genh n G r.
Proof.
move=> tG H; apply: (genh_inv (B := s ⊃ t) (L := [:: t])) H _ _ => //.
- move=> _ _ m O' u [_ <-] LO _ H; apply: (genhW H) => v.
  by rewrite inE => /predU1P[->|//]; apply: LO; rewrite mem_head.
- by move=> v; rewrite inE => /eqP->.
Qed.

End Height.

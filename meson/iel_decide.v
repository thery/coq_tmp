(* Decidability of IEL through the sequent calculus.

   Transcription in mathcomp style of the second half of the file
   decidability.v of C. Hagemeier and D. Kirst, "Constructive and
   Mechanised Meta-Theory of IEL and Similar Modal Logics" (Coq
   development, github uds-psl/intuitionistic-epistemic-logic, branch
   extension).  Private comparison copy, not to be published.

   The goals of the sequent calculus over the subformulas [U] of the
   input are the pairs of a set of elements of [U] and an element of [U]:
   a finite type.  The derivable goals are the least fixed point
   [Lambda] of a monotone step function, computed by the [fixset] of
   mathcomp; the decision procedure is a boolean with a [reflect] view.

   Definitions:
          subf s == the immediate subformulas of s
     sf_closed G == G is closed under immediate subformulas
          scl1 s == the subformulas of s (with repetitions)
           scl G == the subformulas of the formulas of G
          rep G  == the set of elements of U in G
          ctx A  == the context of the set A
       genb D G s == the decision procedure for gen D G s
        ndb D G s == the decision procedure for nd D G s *)

From mathcomp Require Import all_boot.
From Meson Require Import iel_forms iel_nd iel_sc.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Implicit Types (D : dtype) (G O : seq form) (s t u : form).

Definition subf s :=
  match s with
  | Imp a b | And a b | Or a b => [:: a; b]
  | K a => [:: a]
  | _ => [::]
  end.

Definition sf_closed G := forall u, u \in G -> {subset subf u <= G}.

(* Subformula closure is preserved by concatenation. *)
Lemma sf_closed_app G O : sf_closed G -> sf_closed O -> sf_closed (G ++ O).
Proof.
move=> cG cO u; rewrite mem_cat => /orP[/cG|/cO] H v /H;
  by rewrite mem_cat => ->; rewrite ?orbT.
Qed.

(* Adding a formula whose immediate subformulas are present preserves
   subformula closure. *)
Lemma sf_closed_cons u G :
  {subset subf u <= G} -> sf_closed G -> sf_closed (u :: G).
Proof.
move=> uG cG v; rewrite inE => /predU1P[->|/cG H] w; first by move/uG/sub_cons.
by move/H/sub_cons.
Qed.

Fixpoint scl1 s : seq form :=
  s :: match s with
       | Imp a b | And a b | Or a b => scl1 a ++ scl1 b
       | K a => scl1 a
       | _ => [::]
       end.

(* A formula is among its subformulas. *)
Lemma scl1_in s : s \in scl1 s.
Proof. by case: s => *; apply: mem_head. Qed.

(* The subformulas of a formula are closed under subformulas. *)
Lemma scl1_closed s : sf_closed (scl1 s).
Proof.
elim: s => [a IHa|a IHa b IHb|a IHa b IHb|a IHa b IHb||k] /=.
- apply: sf_closed_cons IHa => v; rewrite inE => /eqP->.
  by rewrite scl1_in.
- apply: sf_closed_cons (sf_closed_app IHa IHb) => v.
  by rewrite !inE mem_cat => /orP[] /eqP->; rewrite scl1_in ?orbT.
- apply: sf_closed_cons (sf_closed_app IHa IHb) => v.
  by rewrite !inE mem_cat => /orP[] /eqP->; rewrite scl1_in ?orbT.
- apply: sf_closed_cons (sf_closed_app IHa IHb) => v.
  by rewrite !inE mem_cat => /orP[] /eqP->; rewrite scl1_in ?orbT.
- by move=> u; rewrite inE => /eqP->.
- by move=> u; rewrite inE => /eqP->.
Qed.

Definition scl G := flatten (map scl1 G).

(* A context is among its subformulas. *)
Lemma scl_incl' G : {subset G <= scl G}.
Proof.
elim: G => // a G IH v; rewrite inE /scl /= mem_cat.
by case/predU1P=> [->|/IH ->]; rewrite ?scl1_in ?orbT.
Qed.

(* A context included in another is among the subformulas of the other. *)
Lemma scl_incl G O : {subset G <= O} -> {subset G <= scl O}.
Proof. by move=> GO v /GO/scl_incl'. Qed.

(* The subformulas of a context are closed under subformulas. *)
Lemma scl_closed G : sf_closed (scl G).
Proof.
elim: G => [u //|a G IH]; rewrite /scl /=.
by apply: sf_closed_app; [apply: scl1_closed|apply: IH].
Qed.

Section Rep.

(* Sets of elements of a list of formulas, as contexts. *)
Variable U : seq form.

Local Notation T := (seq_sub U).

Implicit Types (A : {set T}).

Definition rep G : {set T} := [set x : T | val x \in G].
Definition ctx A : seq form := [seq val x | x in A].

(* Membership in the context of a set. *)
Lemma mem_ctx A x : (val x \in ctx A) = (x \in A).
Proof. by rewrite mem_map ?mem_enum //; apply: val_inj. Qed.

(* The context of the representation of a context is included in it. *)
Lemma ctx_rep G : {subset ctx (rep G) <= G}.
Proof. by move=> v /mapP[x]; rewrite mem_enum inE => + ->. Qed.

(* The context of the representation of a context of [U] is the context. *)
Lemma ctx_repE G : {subset G <= U} -> ctx (rep G) =i G.
Proof.
move=> GU v; apply/idP/idP => [/ctx_rep//|vG].
by rewrite -[v]/(val (SeqSub (GU _ vG))) mem_ctx inE.
Qed.

(* Representations of contexts with the same elements are equal. *)
Lemma rep_eq G O : G =i O -> rep G = rep O.
Proof. by move=> GO; apply/setP => y; rewrite !inE GO. Qed.

(* Extending the context of the representation of a context of [U]. *)
Lemma rep_cat_ctx G (L : seq form) :
  {subset G <= U} -> rep (L ++ ctx (rep G)) = rep (L ++ G).
Proof. by move=> GU; apply: rep_eq => v; rewrite !mem_cat ctx_repE. Qed.

End Rep.

Section FixDecide.

(* Decision of a calculus by a least fixed point on a finite type [T] of
   codes for the sequents of a closed universe [inU]. *)
Variables (S : eqType) (prems : S -> seq (seq S)) (le : S -> S -> Prop).
Variables (T : finType) (f : T -> S) (code : S -> T) (inU : pred S).

Hypotheses (le_refl : forall x, le x x)
  (le_trans : forall x y z, le x y -> le y z -> le x z)
  (mono : liftable prems le)
  (codeP : forall x, inU x -> le x (f (code x)) /\ le (f (code x)) x)
  (inU_f : forall y : T, inU (f y))
  (closed : forall x ps p, inU x -> ps \in prems x -> p \in ps -> inU p).

Definition fstep (X : {set T}) :=
  [set t : T | has (all (fun p => code p \in X)) (prems (f t))].

Definition Lfix := fixset fstep.

(* The step function is monotone. *)
Lemma fstep_mono : {homo fstep : X Y / X \subset Y}.
Proof.
move=> X Y /subsetP XY; apply/subsetP => t; rewrite !inE.
by apply: sub_has => ps; apply: sub_all => p /XY.
Qed.

(* The fixed point is the set of the codes of derivable sequents. *)
Lemma LfixP (t : T) : reflect (derivable prems (f t)) (t \in Lfix).
Proof.
apply: (iffP idP) => [|H].
  case/fix_order_proof => n; elim: n t => [|n IH] t; first by rewrite inE.
  rewrite /= inE => /hasP[ps Hps /allP H]; apply: (Derivable Hps) => p Hp.
  have [_ le2] := codeP (closed (inU_f t) Hps Hp).
  exact: derivable_lift mono le2 (IH _ (H _ Hp)).
move: H; suff /[apply] /(_ t (le_refl _)) : forall x, derivable prems x ->
  forall t : T, le x (f t) -> t \in Lfix by [].
move=> {t} x; elim=> {}x ps Hps _ IH t le_st.
case: (mono le_st Hps) => [[p Hp lep]|[ps' Hps' H']]; first exact: IH Hp _ lep.
rewrite /Lfix -(fixsetK fstep_mono) inE -/Lfix; apply/hasP; exists ps' => //.
apply/allP => p' Hp'; have [p Hp lepp'] := H' _ Hp'.
exact: IH Hp _ (le_trans lepp' (codeP (closed (inU_f t) Hps' Hp')).1).
Qed.

End FixDecide.

Definition pforms (p : premise) := p.1.1 ++ oapp (fun w => [:: w]) [::] p.2.

(* The formulas of the premises of a right rule are subformulas. *)
Lemma rshapes_subf D u p : p \in flatten (rshapes D u) ->
  {subset pforms p <= K ⊥ :: subf u}.
Proof.
case: D; case: u => [c|c d|c d|c d||k]; rewrite /= ?inE //.
all: by do ?case/orP; move/eqP=> ->; apply/allP; rewrite /= ?inE ?eqxx ?orbT.
Qed.

(* The formulas of the premises of a left rule are subformulas. *)
Lemma lshapes_subf u a p : p \in flatten (lshapes u a) ->
  {subset pforms p <= subf a}.
Proof.
case: a => [c|c d|c d|c d||k]; rewrite /= ?inE //; last by case: ifP.
all: by do ?case/orP; move/eqP=> ->; apply/allP; rewrite /= ?inE ?eqxx ?orbT.
Qed.

Section Decidability.

Variables (D : dtype) (A0 : seq form) (s0 : form).

Definition U := scl [:: s0, K ⊥ & A0].

(* The immediate subformulas of an element of [U] are in [U]. *)
Lemma subfU s : s \in U -> {subset subf s <= U}.
Proof. exact: scl_closed. Qed.

Local Notation T := (seq_sub U).

Definition x0 : T := SeqSub (scl_incl' (mem_head s0 _)).

Definition f (g : {set T} * T) := (ctx g.1, val g.2).
Definition code (g : seq form * form) := (rep U g.1, insubd x0 g.2).
Definition inU (g : seq form * form) := all (mem U) g.1 && (g.2 \in U).

(* The premises of a rule on formulas of [U] are on formulas of [U]. *)
Lemma closedU g ps p : inU g -> ps \in prems D g -> p \in ps -> inU p.
Proof.
have KbU : K ⊥ \in U by apply: scl_incl'; rewrite !inE eqxx orbT.
case: g => G u /andP[/allP /= GU uU] /mapP[sh Hsh ->] /mapP[[[L b] v] Hp ->].
suff /= LvU : {subset pforms (L, b, v) <= U}.
  clear Hp; apply/andP; split.
    apply/allP => w; rewrite /= mem_cat => /orP[wL|].
      by apply: LvU; rewrite mem_cat wL.
    case: b {LvU} => /= [/GU//|]; rewrite unK_in_iff => /orP[/GU//|/GU/subfU].
    by apply; apply: mem_head.
  by case: v LvU => [w|//] /(_ w); rewrite mem_cat inE eqxx orbT; apply.
move: Hsh; rewrite mem_cat => /orP[Hr|/flatten_mapP[a /GU/subfU aU] Hl] w.
  have /rshapes_subf sub : (L, b, v) \in flatten (rshapes D u).
    by apply/flattenP; exists sh.
  by move=> /sub; rewrite inE => /predU1P[->//|/(subfU uU)].
have /lshapes_subf sub : (L, b, v) \in flatten (lshapes u a).
  by apply/flattenP; exists sh.
by move=> /sub/aU.
Qed.

(* The code of a sequent of [U] has the same formulas. *)
Lemma codeP g : inU g -> Rsub g (f (code g)) /\ Rsub (f (code g)) g.
Proof.
case: g => G u /andP[/allP GU uU]; rewrite /f /code /= val_insubd uU.
by have E := ctx_repE GU; split; split=> // w; rewrite E.
Qed.

(* A coded sequent is a sequent of [U]. *)
Lemma inU_f (t : {set T} * T) : inU (f t).
Proof.
apply/andP; split; last exact: valP.
by apply/allP => w /mapP[x _ ->]; apply: valP.
Qed.

(* The fixed point decides the input sequent. *)
Lemma lfixP : reflect (gen D A0 s0) (code (A0, s0) \in Lfix (prems D) f code).
Proof.
have inU0 : inU (A0, s0).
  rewrite /inU /= scl_incl' ?mem_head // andbT; apply/allP => w wA.
  by apply: scl_incl'; rewrite !inE wA !orbT.
have [le1 le2] := codeP inU0.
have Rsub_refl g : Rsub g g by split.
have Rsub_trans g1 g2 g3 : Rsub g1 g2 -> Rsub g2 g3 -> Rsub g1 g3.
  by move=> [E12 H12] [E23 H23]; split=> [|w /H12/H23 //]; rewrite E12.
have := LfixP Rsub_refl Rsub_trans (@liftable_sub D) codeP inU_f closedU.
move=> /(_ (code (A0, s0))) H; apply: (iffP H).
  exact: (derivable_lift (@liftable_sub D) le2).
exact: (derivable_lift (@liftable_sub D) le1).
Qed.

End Decidability.

Definition genb D G s := code G s (G, s) \in Lfix (prems D) (@f G s) (code G s).
Definition ndb := genb.

(* The sequent calculus is decidable. *)
Lemma genP D G s : reflect (gen D G s) (genb D G s).
Proof. exact: lfixP. Qed.

(* Natural deduction is decidable. *)
Lemma ndP D G s : reflect (nd D G s) (ndb D G s).
Proof. by apply: (iffP (genP D G s)) => [/gen2nd|/nd2gen]. Qed.

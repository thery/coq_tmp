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

Section Decidability.

Variables (D : dtype) (A0 : seq form) (s0 : form).

Definition U := scl [:: s0, K ⊥ & A0].

(* The subformulas of the input are closed under subformulas. *)
Lemma U_sfc : sf_closed U.
Proof. exact: scl_closed. Qed.

Local Notation T := (seq_sub U).

Definition goal := ({set T} * T)%type.

Implicit Types (A : {set T}) (X : {set goal}).

Local Notation rep := (rep U).

(* The goal of a context and a formula, if the formula is in [U]. *)
Definition ing A s X := if insub s is Some x then (A, x) \in X else false.

Definition step X (g : goal) :=
  let: (A, u) := g in
  [|| match val u with
      | Var _ => u \in A
      | Imp s t => ing (rep (s :: ctx A)) t X
      | And s t => ing A s X && ing A t X
      | Or s t => ing A s X || ing A t X
      | K s => ing (rep (unK (ctx A))) s X
      | Bot => false
      end,
      [exists v in A,
        match val v with
        | Bot => true
        | Imp s t => ing A s X && ((rep (t :: ctx A), u) \in X)
        | And s t => (rep [:: s, t & ctx A], u) \in X
        | Or s t => ((rep (s :: ctx A), u) \in X) &&
                    ((rep (t :: ctx A), u) \in X)
        | _ => false
        end] |
      if D is normal then ing A (K ⊥) X else false].

Definition Lambda := fixset (fun X => [set g | step X g]).

(* The step function is monotone. *)
Lemma step_mono : {homo (fun X => [set g | step X g]) : X Y / X \subset Y}.
Proof.
move=> X Y /subsetP XY; apply/subsetP => -[A u]; rewrite !inE /=.
have ingXY B s : ing B s X -> ing B s Y.
  by rewrite /ing; case: insub => // x /XY.
case/or3P=> [H|/existsP[v /andP[vA H]]|]; last 1 first.
- by case: (D) => // /ingXY ->; rewrite !orbT.
- apply/orP; left; case: (val u) H => //= [a /ingXY//|a b /ingXY//|
    a b /andP[/ingXY-> /ingXY->]//|a b /orP[/ingXY->|/ingXY->]//].
  by rewrite orbT.
apply/or3P/Or32/existsP; exists v; rewrite vA /=.
by case: (val v) H => //= [a b /andP[/ingXY-> /XY->]|a b /XY|
  a b /andP[/XY-> /XY->]].
Qed.

(* A goal is in a set if it is the goal of an element. *)
Lemma ingE A x X : ing A (val x) X = ((A, x) \in X).
Proof. by rewrite /ing valK. Qed.

(* Derivable goals of the fixed point are derivable sequents. *)
Lemma lambda_gen A x : (A, x) \in Lambda -> gen D (ctx A) (val x).
Proof.
case/fix_order_proof=> n; elim: n A x => [|n IH] A x; first by rewrite inE.
rewrite /= inE; set X := iter n _ _.
have IHi B s : ing B s X -> gen D (ctx B) s.
  by rewrite /ing; case: insubP => // y _ <- /IH.
have IHr L y : (rep L, y) \in X -> gen D L (val y).
  by move=> /IH /genW; apply; apply: ctx_rep.
have IHri L s : ing (rep L) s X -> gen D L s.
  by move=> /IHi /genW; apply; apply: ctx_rep.
case/or3P=> [|/existsP[v /andP[vA]]|].
- rewrite -[ssval x]/(val x); case E: (val x) => [a|a b|a b|a b||k] //.
  + by move/IHri; apply: genKI.
  + by move/IHri; apply: genIR.
  + by case/andP=> /IHi Ha /IHi Hb; apply: genAR.
  + by case/orP=> /IHi H; [apply: genOR1|apply: genOR2].
  + by move=> Hx; apply: genV; rewrite -E mem_ctx.
- rewrite -mem_ctx in vA; case E: (val v) vA => [a|a b|a b|a b||k] vA //.
  + by case/andP=> /IHi Ha /IHr Hb; apply: genIL vA Ha Hb.
  + by move/IHr; apply: genAL vA.
  + by case/andP=> /IHr Ha /IHr Hb; apply: genOL vA Ha Hb.
  + by move=> _; apply: genF.
move=> H; have ED : D = normal by move: H; case: (D).
by rewrite ED in H; apply: (genKB _ ED (IHi _ _ H)).
Qed.

(* A formula of [U] all of whose elements give goals is a goal. *)
Lemma ingI A s X : s \in U -> (forall y, val y = s -> (A, y) \in X) ->
  ing A s X.
Proof. by move=> sU H; rewrite /ing; case: insubP => [y _ /H|/negP]. Qed.

(* Unboxing the context of the representation of a context of [U]. *)
Lemma rep_unK_ctx G : {subset G <= U} -> rep (unK (ctx (rep G))) = rep (unK G).
Proof. by move=> GU; apply: rep_eq => v; rewrite !unK_in_iff !ctx_repE. Qed.

(* The immediate subformulas of an element of [U] are in [U]. *)
Lemma subfU s : s \in U -> {subset subf s <= U}.
Proof. exact: U_sfc. Qed.

(* Derivable sequents over [U] are goals of the fixed point. *)
Lemma gen_lambda G x : {subset G <= U} -> gen D G (val x) ->
  (rep G, x) \in Lambda.
Proof.
have KbU : K ⊥ \in U by apply: scl_incl'; rewrite !inE eqxx orbT.
move=> + H; move Eu : (val x) H => u H; elim: H x Eu => {G u} [G k Hk|G u Hu|
  G s t _ IH|G s t u Hi _ IH1 _ IH2|G s t u Ha _ IH|G s t _ IH1 _ IH2|
  G s t u Ho _ IH1 _ IH2|G s t _ IH|G s t _ IH|G s _ IH|G s E _ IH] x Ex GU;
  rewrite /Lambda -(fixsetK step_mono) inE /= -/Lambda -[ssval x]/(val x).
- by apply/or3P/Or31; rewrite Ex inE Ex.
- by apply/or3P/Or32/existsP; exists (SeqSub (GU _ Hu)); rewrite inE Hu.
- have /subfU sub := valP x; rewrite Ex in sub.
  apply/or3P/Or31; rewrite Ex (rep_cat_ctx [:: s] GU).
  apply: ingI (sub _ _) _ => [|y Ey]; first by rewrite !inE eqxx orbT.
  by apply: IH Ey _ => v; rewrite inE => /predU1P[->|/GU//]; apply/sub/mem_head.
- have /subfU sub := GU _ Hi.
  apply/or3P/Or32/existsP; exists (SeqSub (GU _ Hi)); rewrite inE Hi /=.
  apply/andP; split.
    by apply: ingI (sub _ (mem_head _ _)) _ => y /IH1; apply.
  rewrite (rep_cat_ctx [:: t] GU); apply: IH2 Ex _ => v.
  by rewrite inE => /predU1P[->|/GU//]; apply: sub; rewrite !inE eqxx orbT.
- have /subfU sub := GU _ Ha.
  apply/or3P/Or32/existsP; exists (SeqSub (GU _ Ha)); rewrite inE Ha /=.
  rewrite (rep_cat_ctx [:: s; t] GU); apply: IH Ex _ => v.
  rewrite !inE => /or3P[/eqP->|/eqP->|/GU//]; apply: sub;
    by rewrite !inE eqxx ?orbT.
- have /subfU sub := valP x; rewrite Ex in sub.
  apply/or3P/Or31; rewrite Ex; apply/andP; split.
    by apply: ingI (sub _ (mem_head _ _)) _ => y /IH1; apply.
  by apply: ingI (sub _ _) _ => [|y /IH2]; [rewrite !inE eqxx orbT|apply].
- have /subfU sub := GU _ Ho.
  apply/or3P/Or32/existsP; exists (SeqSub (GU _ Ho)); rewrite inE Ho /=.
  rewrite (rep_cat_ctx [:: s] GU) (rep_cat_ctx [:: t] GU).
  apply/andP; split; [apply: IH1 Ex _|apply: IH2 Ex _] => v;
    rewrite inE => /predU1P[->|/GU//]; apply: sub;
    by rewrite !inE eqxx ?orbT.
- have /subfU sub := valP x; rewrite Ex in sub.
  apply/or3P/Or31; rewrite Ex; apply/orP; left.
  by apply: ingI (sub _ (mem_head _ _)) _ => y /IH; apply.
- have /subfU sub := valP x; rewrite Ex in sub.
  apply/or3P/Or31; rewrite Ex; apply/orP; right.
  by apply: ingI (sub _ _) _ => [|y /IH]; [rewrite !inE eqxx orbT|apply].
- have /subfU sub := valP x; rewrite Ex in sub.
  apply/or3P/Or31; rewrite Ex (rep_unK_ctx GU).
  apply: ingI (sub _ (mem_head _ _)) _ => y /IH; apply => v.
  rewrite unK_in_iff => /orP[/GU//|/GU/subfU]; apply; exact: mem_head.
- apply/or3P/Or33; rewrite E.
  by apply: ingI KbU _ => y /IH; apply.
Qed.

(* The fixed point decides the input sequent. *)
Lemma lambdaP : reflect (gen D A0 s0) (ing (rep A0) s0 Lambda).
Proof.
apply: (iffP idP) => [|H].
  rewrite /ing; case: insubP => // y _ <- /lambda_gen /genW; apply.
  exact: ctx_rep.
apply: ingI => [|y Ey]; first by apply: scl_incl'; rewrite mem_head.
apply: gen_lambda; last by rewrite Ey.
by apply: scl_incl => v vA; rewrite !inE vA !orbT.
Qed.

End Decidability.

Definition genb D G s := ing (rep (U G s) G) s (Lambda D G s).
Definition ndb := genb.

(* The sequent calculus is decidable. *)
Lemma genP D G s : reflect (gen D G s) (genb D G s).
Proof. exact: lambdaP. Qed.

(* Natural deduction is decidable. *)
Lemma ndP D G s : reflect (nd D G s) (ndb D G s).
Proof. by apply: (iffP (genP D G s)) => [/gen2nd|/nd2gen]. Qed.

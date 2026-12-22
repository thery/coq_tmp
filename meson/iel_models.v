(* Kripke models of IEL and IEL^-, soundness.

   Transcription in mathcomp style of the file models.v (and of the
   soundness part of modelsClassicalCompleteness.v) of C. Hagemeier and
   D. Kirst, "Constructive and Mechanised Meta-Theory of IEL and Similar
   Modal Logics" (Coq development, github uds-psl/intuitionistic-epistemic-
   logic, branch extension).  Private comparison copy, not to be published.

   Definitions:
          model == a Kripke model: worlds, a preorder [cogn], a relation
                   [verif] included in [cogn] and absorbing [cogn] on the
                   left, a monotone valuation
     evalK s w  == the formula s is forced at the world w
     evalK' G w == every formula of the context G is forced at w
     evalT T w  == every formula of the theory T is forced at w
        isIEL M == every world of M has a [verif]-successor
     entails D G s, entailsT D T s == semantic consequence over the
                   models of IEL^- (D = minus) or IEL (D = normal) *)

From mathcomp Require Import all_boot.
From Meson Require Import iel_forms iel_rules iel_nd.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Record model := Model {
  world : Type;
  cogn : world -> world -> Prop;
  verif : world -> world -> Prop;
  val : world -> nat -> Prop;
  cogn_refl : forall w, cogn w w;
  cogn_trans : forall w1 w2 w3, cogn w1 w2 -> cogn w2 w3 -> cogn w1 w3;
  monotone : forall k w w', cogn w w' -> val w k -> val w' k;
  vericont : forall w w', verif w w' -> cogn w w';
  transvalid : forall w1 w2 w3, cogn w1 w2 -> verif w2 w3 -> verif w1 w3 }.

Arguments cogn {m}.
Arguments verif {m}.
Arguments val {m}.

Implicit Types (M : model) (D : dtype) (G : seq form) (T : theory).

Fixpoint evalK M s (w : world M) : Prop :=
  match s with
  | K a => forall w', verif w w' -> evalK a w'
  | Imp a b => forall w', cogn w w' -> evalK a w' -> evalK b w'
  | And a b => evalK a w /\ evalK b w
  | Or a b => evalK a w \/ evalK b w
  | Bot => False
  | Var k => val w k
  end.

Definition evalK' M G (w : world M) := forall s, s \in G -> evalK s w.
Definition evalT M T (w : world M) := forall s, T s -> evalK s w.

Definition isIEL M := forall w : world M, exists w', verif w w'.

Definition model_constraint D M := if D is normal then isIEL M else True.

Definition entails D G s :=
  forall M, model_constraint D M -> forall w : world M, evalK' G w -> evalK s w.

Definition entailsT D T s :=
  forall M, model_constraint D M -> forall w : world M, evalT T w -> evalK s w.

(* [verif] is transitive. *)
Lemma verif_trans M (w1 w2 w3 : world M) :
  verif w1 w2 -> verif w2 w3 -> verif w1 w3.
Proof. by move/vericont; apply: transvalid. Qed.

(* Forcing is monotone along [cogn]. *)
Lemma eval_monotone M s (w w' : world M) : cogn w w' -> evalK s w -> evalK s w'.
Proof.
elim: s w w' => [a IHa|a IHa b IHb|a IHa b IHb|a IHa b IHb||k] w w' ww' /=.
- by move=> H w'' /(transvalid ww'); apply: H.
- by move=> H w'' /(cogn_trans ww'); apply: H.
- by case=> /(IHa _ _ ww') Ha /(IHb _ _ ww').
- by case=> [/(IHa _ _ ww')|/(IHb _ _ ww')]; [left|right].
- by [].
- exact: monotone.
Qed.

(* Forcing of a context is monotone. *)
Lemma monotone_ctx M G (w w' : world M) :
  cogn w w' -> evalK' G w -> evalK' G w'.
Proof. by move=> ww' H s /H; apply: eval_monotone. Qed.

(* Forcing of a theory is monotone. *)
Lemma monotone_thy M T (w w' : world M) : cogn w w' -> evalT T w -> evalT T w'.
Proof. by move=> ww' H s /H; apply: eval_monotone. Qed.

(* Soundness of natural deduction for contexts. *)
Lemma soundness D G s : nd D G s -> entails D G s.
Proof.
move=> H M HM; elim: H => {G s} [G s Hs|G s _ IH|G s t _ IH|
  G s t _ IH1 _ IH2|G s t _ IH|G s _ IH|G s t _ IH|G s t _ IH|
  G s t _ IH1 _ IH2|G s t _ IH|G s t _ IH|G s t u _ IH1 _ IH2 _ IH3|
  G s E _ IH] w Hw /=.
- exact: Hw.
- by case: (IH w Hw).
- move=> w' ww' Hs; apply: IH => u; rewrite inE => /predU1P[->//|/Hw].
  exact: eval_monotone.
- exact: (IH1 w Hw w (cogn_refl _) (IH2 w Hw)).
- move=> w1 ww1 Hs w2 w12; apply: (IH w Hw) (cogn_refl _) (Hs w2 w12).
  exact: transvalid w12.
- by move=> w' /vericont ww'; apply: IH; apply: monotone_ctx Hw.
- by case: (IH w Hw).
- by case: (IH w Hw).
- by split; [apply: IH1|apply: IH2].
- by left; apply: IH.
- by right; apply: IH.
- by case: (IH1 w Hw) => [/(IH2 w Hw)|/(IH3 w Hw)]; apply; apply: cogn_refl.
- move=> w' ww' Hns; rewrite {}E in HM.
  have [w'' vw''] := HM w'; apply: (Hns w'' (vericont vw'')).
  by apply: (IH w' (monotone_ctx ww' Hw)).
Qed.

(* Soundness of natural deduction for theories. *)
Lemma ndSound D T s : ndT D T s -> entailsT D T s.
Proof.
by case=> L HL /soundness H M HM w Hw; apply: (H M HM w) => u /HL /Hw.
Qed.

(* The one-world model. *)
Definition unoModel : model.
Proof.
by apply: (@Model unit (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)).
Defined.

(* The one-world model satisfies both constraints. *)
Lemma hasConstraint D : model_constraint D unoModel.
Proof. by case: D => //= w; exists tt. Qed.

(* Natural deduction is consistent. *)
Lemma ndConsistent D : ~ nd D [::] ⊥.
Proof. by move=> /soundness/(_ unoModel (hasConstraint D) tt); apply. Qed.

(* The model whose worlds are sets [th w] of elements of a list [V],
   ordered by inclusion, a world seeing the worlds that contain its
   unboxed formulas. *)
Definition set_model (V : seq form) (W : Type) (th : W -> {set seq_sub V}) :
  model.
Proof.
apply: (@Model W (fun w1 w2 => th w1 \subset th w2)
  (fun w1 w2 => {subset unK (ctx (th w1)) <= ctx (th w2)})
  (fun w k => Var k \in ctx (th w))).
- by move=> w; apply: subxx.
- by move=> w1 w2 w3; apply: subset_trans.
- by move=> k w1 w2 /ctx_sub; apply.
- by move=> w1 w2 H; apply: sub_ctx => v Hv; apply/H/unK_sub.
- by move=> w1 w2 w3 /ctx_sub/unK_incl H1 H2 v /H1/H2.
Defined.

(* Intuitionistic propositional sequent proofs checked by reflection: the
   trusted part of [imeson].

   The calculus is Dragalin's multiple-conclusion LJ (G3im in Troelstra
   & Schwichtenberg, Basic Proof Theory, 2nd ed., section 3.5.10 / 6.x;
   LJmc in Kreitz & Schmitt, Information and Computation 162, 2000): a
   sequent [hs |- gs] means that the conjunction of [hs] implies the
   disjunction of [gs]; only the right rule of implication is restricted
   (its conclusion keeps one formula on the right).  Formulas are never
   removed (contraction is free) and new ones are added at the end, so a
   proof refers to a formula by its position: the indices of a proof stay
   valid in its subproofs.  A cut rule is included: the search may use it
   to derive a formula once.  The structure follows Rocq's rtauto
   (Corbineau, [Stdlib/rtauto/Rtauto.v]): a proof type, a boolean checker,
   a soundness theorem without axiom.

   Interface: [flat] (also used by MesonNC.v, IMesonConn.v), [dec_form],
   the checker [ljcheck] and its theorem [imeson_sound]. *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Meson Require Import MesonCore.

(* [flat b f]: the formula [f] (inside [FBool] when [b]) with the atom
   codes of [MesonCore.atom] ([i.*2] for the proposition [i], [i.*2.+1]
   for the boolean [i]) and no [FBool]: the boolean connectives are read
   as the connectives of [Prop]. *)
Fixpoint flat (b : bool) f :=
  match f with
  | FAtom i => FAtom (b + i.*2)
  | FTop => FTop
  | FBot => FBot
  | FAnd x y => FAnd (flat b x) (flat b y)
  | FOr x y => FOr (flat b x) (flat b y)
  | FImp x y => FImp (flat b x) (flat b y)
  | FBool x => flat true x
  end.

(* Boolean equality of formulas. *)
Fixpoint form_eqb f g :=
  match f, g with
  | FAtom i, FAtom j => i == j
  | FTop, FTop | FBot, FBot => true
  | FAnd a b, FAnd c d | FOr a b, FOr c d | FImp a b, FImp c d =>
      form_eqb a c && form_eqb b d
  | FBool a, FBool c => form_eqb a c
  | _, _ => false
  end.

(* [form_eqb] is equality. *)
Lemma form_eqb_eq f g : form_eqb f g -> f = g.
Proof.
elim: f g => [i|||a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa] [j|||c d|c d|c d|c] //=;
  by [move/eqP->|move=> /andP[/IHa-> /IHb->]|move=> /IHa->].
Qed.

(* Sequent proofs; [n] is the position of a hypothesis, [m] of a
   conclusion. *)
Inductive lj :=
| Ax of nat & nat          (* hypothesis n is conclusion m *)
| BotL of nat              (* hypothesis n is False *)
| TopR of nat              (* conclusion m is True *)
| AndL of nat & lj         (* n : A /\ B, add A and B *)
| AndR of nat & lj & lj    (* m : A /\ B, prove A, prove B *)
| OrL of nat & lj & lj     (* n : A \/ B, case A, case B *)
| OrR of nat & lj          (* m : A \/ B, add A and B on the right *)
| ImpL of nat & lj & lj    (* n : A -> B, add A on the right; add B *)
| ImpR of nat & lj         (* m : A -> B, add A, B is the only conclusion *)
| Cut of form & lj & lj.   (* add A on the right; add A *)

(* [ljcheck hs gs p]: [p] proves the sequent [hs |- gs]. *)
Fixpoint ljcheck (hs gs : seq form) (p : lj) : bool :=
  match p with
  | Ax n m => form_eqb (nth FTop hs n) (nth FBot gs m)
  | BotL n => if nth FTop hs n is FBot then true else false
  | TopR m => if nth FBot gs m is FTop then true else false
  | AndL n p =>
      if nth FTop hs n is FAnd a b then ljcheck (rcons (rcons hs a) b) gs p else false
  | AndR m p q =>
      if nth FBot gs m is FAnd a b
      then ljcheck hs (rcons gs a) p && ljcheck hs (rcons gs b) q else false
  | OrL n p q =>
      if nth FTop hs n is FOr a b
      then ljcheck (rcons hs a) gs p && ljcheck (rcons hs b) gs q else false
  | OrR m p =>
      if nth FBot gs m is FOr a b then ljcheck hs (rcons (rcons gs a) b) p else false
  | ImpL n p q =>
      if nth FTop hs n is FImp a b
      then ljcheck hs (rcons gs a) p && ljcheck (rcons hs b) gs q else false
  | ImpR m p =>
      if nth FBot gs m is FImp a b then ljcheck (rcons hs a) [:: b] p else false
  | Cut a p q => ljcheck hs (rcons gs a) p && ljcheck (rcons hs a) gs q
  end.

(* The excluded middle on the atom [k], a hypothesis for a decidable atom. *)
Definition dec_form k := FOr (FAtom k) (FImp (FAtom k) FBot).

Section Soundness.

Variables (env : seq Prop) (benv : seq bool).

Local Notation atom := (atom env benv).

(* The meaning of a formula whose atoms are codes ([MesonCore.atom]). *)
Fixpoint asem f : Prop :=
  match f with
  | FAtom k => atom k
  | FTop => True
  | FBot => False
  | FAnd x y => asem x /\ asem y
  | FOr x y => asem x \/ asem y
  | FImp x y => asem x -> asem y
  | FBool x => asem x
  end.

(* The hypotheses all hold; one of the conclusions holds. *)
Definition hsem hs := forall n, asem (nth FTop hs n).
Definition gsem gs := exists m, asem (nth FBot gs m).

(* [flat] preserves the meaning of a formula. *)
Lemma asem_flat b f : asem (flat b f) <-> @sem env benv b f.
Proof.
by elim: f b => //= [x IHx y IHy|x IHx y IHy|x IHx y IHy] b;
  move: (IHx b) (IHy b); tauto.
Qed.

(* Adding a hypothesis that holds. *)
Lemma hsem_rcons hs a : hsem hs -> asem a -> hsem (rcons hs a).
Proof.
by move=> Hhs Ha n; rewrite nth_rcons; case: ltngtP => // _; apply: Hhs.
Qed.

(* A conclusion added at the end holds, or one of the others. *)
Lemma gsem_rcons gs a : gsem (rcons gs a) -> gsem gs \/ asem a.
Proof.
case=> m; rewrite nth_rcons; case: ltngtP => // [mlt Hm|_ Ha]; last by right.
by left; exists m.
Qed.

(* A conclusion that holds. *)
Lemma gsem_nth gs m : asem (nth FBot gs m) -> gsem gs.
Proof. by exists m. Qed.

(* A checked sequent proof is sound: if the hypotheses hold, one of the
   conclusions holds. *)
Lemma ljcheck_sound p hs gs : ljcheck hs gs p -> hsem hs -> gsem gs.
Proof.
elim: p hs gs => [n m|n|m|n p IH|m p IHp q IHq|n p IHp q IHq|m p IH
                 |n p IHp q IHq|m p IH|a p IHp q IHq] hs gs /=.
- by move=> /form_eqb_eq E Hhs; exists m; rewrite -E.
- by case E: (nth FTop hs n) => // _ /(_ n); rewrite E.
- by case E: (nth FBot gs m) => // _ _; exists m; rewrite E.
- case E: (nth FTop hs n) => [||| a b|||] // /IH Hp Hhs; apply: Hp.
  by move: (Hhs n); rewrite E => -[Ha Hb]; apply: hsem_rcons => //; apply: hsem_rcons.
- case E: (nth FBot gs m) => [||| a b|||] // /andP[/IHp Hp /IHq Hq] Hhs.
  case/gsem_rcons: (Hp Hhs) => // Ha; case/gsem_rcons: (Hq Hhs) => // Hb.
  by exists m; rewrite E.
- case E: (nth FTop hs n) => [|||| a b||] // /andP[/IHp Hp /IHq Hq] Hhs.
  by move: (Hhs n); rewrite E => -[Ha|Hb]; [apply: Hp|apply: Hq]; apply: hsem_rcons.
- case E: (nth FBot gs m) => [|||| a b||] // /IH Hp /Hp.
  by case/gsem_rcons => [/gsem_rcons[//|Ha]|Hb]; exists m; rewrite E; [left|right].
- case E: (nth FTop hs n) => [||||| a b|] // /andP[/IHp Hp /IHq Hq] Hhs.
  case/gsem_rcons: (Hp Hhs) => // Ha; apply: Hq; apply: hsem_rcons => //.
  by move: (Hhs n); rewrite E; apply.
- case E: (nth FBot gs m) => [||||| a b|] // /IH Hp Hhs.
  by exists m; rewrite E => /= Ha; have [[|[|k]]] := Hp (hsem_rcons _ _ Hhs Ha).
- move=> /andP[/IHp Hp /IHq Hq] Hhs; case/gsem_rcons: (Hp Hhs) => // Ha.
  by apply: Hq; apply: hsem_rcons.
Qed.

(* The decided atoms give their excluded-middle hypotheses. *)
Lemma hsem_dec ds : all_dec [seq atom k | k <- ds] -> hsem [seq dec_form k | k <- ds].
Proof.
by elim: ds => [_ n|k ds IH [Hk /IH Hds] [|n] //=]; rewrite nth_nil.
Qed.

End Soundness.

(* The theorem of the tactic: [ds] are the decidable atoms, [W] their
   witnesses; a checked proof of the goal from their excluded-middle
   hypotheses proves the goal, with no axiom. *)
Theorem imeson_sound env benv ds (W : all_dec [seq atom env benv k | k <- ds]) f p :
  ljcheck [seq dec_form k | k <- ds] [:: flat false f] p = true -> fsem env benv f.
Proof.
move=> /ljcheck_sound /(_ (hsem_dec env benv ds W)) [[|m]] /=; last by rewrite nth_nil.
by move=> /asem_flat /fsem_sem.
Qed.

(* Phase A test: classical non-clausal connection proofs (MesonNC.v).

   The certificates are found by a naive search written in Gallina
   (iterative deepening, regularity on the active path), not trusted, and
   checked by [ncheck].  [nmeson] reifies the goal with [meson.reify] and
   applies [nmeson_dec] (decidable atoms, no axiom) or
   [nmeson_sound_dec] with [classic] (Prop atoms). *)

From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Stdlib Require Import Classical_Prop.
From Meson Require Import MesonReify MesonLJ MesonNC.
From Meson.bench Require Import Problems.

(* The positions of the nodes of a formula (the polarity does not change
   the shape of the tree). *)
Fixpoint fpos (f : form) : seq (seq bool) :=
  [::] :: if f is (FAnd a b | FOr a b | FImp a b)
          then map (cons false) (fpos a) ++ map (cons true) (fpos b)
          else [::].

Definition lit_at n x := if kind_at n x is KLit p k then Some (p, k) else None.

(* Proof of the element [x] with the active path [path], depth [fuel]. *)
Fixpoint search (fuel : nat) (n : node) (path : seq (seq bool)) (x : seq bool) :=
  if fuel is fuel.+1 then
    match kind_at n x with
    | KTrue => Some NTrue
    | KAlpha _ _ =>
        if search fuel n path (rcons x false) is Some t then Some (NAlpha false t)
        else if search fuel n path (rcons x true) is Some t then Some (NAlpha true t)
        else None
    | KBeta _ _ =>
        if search fuel n path (rcons x false) is Some t0 then
          if search fuel n path (rcons x true) is Some t1 then Some (NBeta t0 t1)
          else None
        else None
    | KLit p k =>
        if has (fun q => lit_at n q == Some (p, k)) path then None else
        let path' := x :: path in
        let fix all xs :=
          if xs is y :: xs then
            if search fuel n path' y is Some t then
              if all xs is Some ts then Some (NNext t ts) else None
            else None
          else Some NDone in
        let fix conn ys :=
          if ys is y :: ys then
            if all (sibs n path' [::] y) is Some ts then Some (NConn y ts) else conn ys
          else None in
        let ok y := lit_at n y == Some (~~ p, k) in
        conn ([seq y <- path | ok y] ++ [seq y <- fpos n.2 | ok y & y \notin path])
    | _ => None
    end
  else None.

(* Iterative deepening, depths [i] to [i + k - 1]. *)
Fixpoint ids (k i : nat) f :=
  if k is k.+1 then
    if search i (false, f) [::] [::] is Some t then Some t else ids k i.+1 f
  else None.

Definition nsearch f := ids 60 1 f.

Elpi Tactic nmeson.
Elpi Accumulate Db meson.options.
Elpi Accumulate Db meson.reify.
Elpi Accumulate lp:{{

solve (goal Ctx _ G _ _ as Goal) GL :-
  std.rev Ctx RCtx, close-hyps RCtx G P Xs,
  reify P F (pr [] []) (pr Ps Bs), rocq-seq {{ bool }} Bs Benv,
  rocq-seq {{ Prop }} Ps Env,
  coq.reduction.vm.norm {{ nsearch (flat false lp:F) }} _ R,
  if (R = {{ Some lp:T }}) true (coq.ltac.fail _ "nmeson: no proof found"),
  if (std.map Ps dec-witness Ws, all-dec Ws W) (Thm = {{ nmeson_dec lp:Env lp:Benv lp:W }})
     (Thm = {{ nmeson_sound_dec lp:Env lp:Benv (fun k => classic _) }}),
  coq.mk-app {{ lp:Thm lp:F lp:T _ }} Xs Proof,
  refine Proof Goal GL.

}}.

Tactic Notation "nmeson" := intros; elpi nmeson; vm_compute; reflexivity.

(* Pelletier 1-17 (Prop atoms: classical). *)
Lemma t1 : p1. Proof. red; nmeson. Qed.
Lemma t2 : p2. Proof. red; nmeson. Qed.
Lemma t3 : p3. Proof. red; nmeson. Qed.
Lemma t4 : p4. Proof. red; nmeson. Qed.
Lemma t5 : p5. Proof. red; nmeson. Qed.
Lemma t6 : p6. Proof. red; nmeson. Qed.
Lemma t7 : p7. Proof. red; nmeson. Qed.
Lemma t8 : p8. Proof. red; nmeson. Qed.
Lemma t9 : p9. Proof. red; nmeson. Qed.
Lemma t10 : p10. Proof. red; nmeson. Qed.
Lemma t11 : p11. Proof. red; nmeson. Qed.
Lemma t12 : p12. Proof. red; nmeson. Qed.
Lemma t13 : p13. Proof. red; nmeson. Qed.
Lemma t14 : p14. Proof. red; nmeson. Qed.
Lemma t15 : p15. Proof. red; nmeson. Qed.
Lemma t16 : p16. Proof. red; nmeson. Qed.
Lemma t17 : p17. Proof. red; nmeson. Qed.

(* Decidable atoms: no axiom. *)
Lemma peirce_bool (a b : bool) : ((a -> b) -> a) -> a.
Proof. nmeson. Qed.

Lemma pel12_nat (m n p : nat) :
  ((m = n <-> n <= p) <-> m < p) <-> (m = n <-> (n <= p <-> m < p)).
Proof. nmeson. Qed.

(* Not valid: no certificate. *)
Lemma bad (A B : Prop) : (A -> B) -> B.
Proof. Fail nmeson. Abort.

Print Assumptions t12.
Print Assumptions peirce_bool.
Print Assumptions pel12_nat.

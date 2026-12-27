(* The boolean sub-language (src/BoolForm.v, read as connectives by mitauto): the bool goals of itauto's
   test-suite (arith.v, btauto.v) that [mitauto] alone does not prove. *)
From mathcomp Require Import boot.
From ItautoMC Require Import Tactic.

Goal forall b, orb b true = true.
Proof. intros. mitauto. Qed.

Goal forall b, andb b b = b.
Proof. intros. mitauto. Qed.

(* btauto.v *)
Lemma test_neg_involutive b : negb (negb b) = b.
Proof. mitauto. Qed.

(* btauto.v *)
Lemma test_orb a b :
  (if a || b then negb (negb b && negb a) else negb a && negb b) = true.
Proof. mitauto. Qed.

(* arith.v *)
Goal forall b, b = true \/ b = false -> b || true = true.
Proof. intros. mitauto. Qed.

(* Excluded middle on a bool, with [~~]. *)
Lemma bool_em (b : bool) (P : Prop) : (b -> P) -> (~~ b -> P) -> P.
Proof. mitauto. Qed.

(* A wrong statement stays unproved. *)
Goal forall a b, a || b = a && b.
Proof. intros. Fail mitauto. Abort.

Print Assumptions test_orb.

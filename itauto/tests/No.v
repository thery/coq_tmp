(* Theory combination (src/No.v): the goals of itauto's test-suite
   no_test_lia.v (there proved by [smt], itauto's Nelson-Oppen glue
   with lia and congruence), here by [mitauto_smt]. *)
From Stdlib Require Import ZArith Lia.
From ItautoMC Require Import Tactic No.

Open Scope list_scope.
Open Scope Z_scope.

(* lia proves 1 + x = x + 1, congruence the equality of the lists. *)
Goal forall x, 1 + x :: nil = x + 1 :: nil.
Proof. intros; mitauto_smt. Qed.

Close Scope Z_scope.

Goal forall (P : nat -> Prop) x, P (1 + x) -> P (x + 1).
Proof. intros; mitauto_smt. Qed.

Goal forall x, 1 + x = x + 1.
Proof. intros; mitauto_smt. Qed.

Goal forall x y (P : nat -> Prop), x :: nil = y + 1 :: nil -> P (x - y) -> P 1.
Proof. intros; mitauto_smt. Qed.

Section test.
Variable f : nat -> nat.

Goal forall m n, f (m + n) = f (n + m).
Proof. intros; mitauto_smt. Qed.

(* congruence needs m + n = n + m from lia, lia needs
   f (m + n) = f (n + m) from congruence. *)
Goal forall m n, 2 * f (m + n) = f (n + m) * 2.
Proof. intros; mitauto_smt. Qed.

Goal forall m n, n = m -> 2 * f n = f m * 2.
Proof. intros; mitauto_smt. Qed.

Goal forall m n, 2 * f (m + n) = f (m + n) + f (n + m).
Proof. intros; mitauto_smt. Qed.
End test.

Open Scope Z_scope.

Goal forall (h g : Z -> Z) (a d x y : Z),
  g x = g y -> 0 < d -> a < h (g y) -> a < h (g x) + d.
Proof. intros; mitauto_smt. Qed.

(* Reviewer 1, Coq Workshop 2021 (itauto's worst case). *)
Goal forall f x0 x1 x2 x3 x4,
  f (x0 + 0) = 0 -> f (x1 + f x0) = 0 -> f (x2 + f x1) = 0 ->
  f (x3 + f x2) = 0 -> f (x4 + f x3) = 0 -> f x4 = 0.
Proof. intros; mitauto_smt. Qed.

(* A propositional structure with leaves for both theories. *)
Goal forall (f : Z -> Z) (x y : Z) (p q : Prop),
  (p -> x = y + 1) -> (q -> x = 1 + y) -> p \/ q -> f x = f (y + 1).
Proof. intros; mitauto_smt. Qed.

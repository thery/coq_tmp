From mathcomp Require Import boot.
From Stdlib Require Import ZArith Lia.
From ItautoMC Require Import Form Lit Solver Tactic.

Open Scope Z_scope.

(* The tiny example of the paper (Example 3). *)
Lemma tiny (a b c : Prop) : (a -> b /\ c) -> b \/ (a -> c).
Proof. mitauto. Qed.

(* Example 1 of the paper: linear arithmetic at the leaves. *)
Lemma Ex1 (p : Prop) (x : Z) : x = 0 -> (x >= 0 -> p) -> p.
Proof. mitauto lia. Qed.

(* Example 1 of the paper: equality at the leaves. *)
Lemma Ex2 (A : Type) (p : Prop) (a b c : A) : a = b -> b = c -> (a = c -> p) -> p.
Proof. mitauto congruence. Qed.

(* Example 2 of the paper: one theory call is enough. *)
Lemma Ex3 (A : Type) (x y t : A) (p q : Prop) :
  x = y -> p \/ q -> (p -> y = t) -> (q -> y = t) -> x = t.
Proof. mitauto congruence. Qed.

(* Example 5 of the paper: backjumping. *)
Lemma Ex5 (l m n o : Prop) : l \/ m -> n \/ o -> ~ n -> ~ o -> False.
Proof. mitauto. Qed.

(* Booleans are decidable atoms, and [~~ b] is read as the negation of b. *)
Lemma bool_em (b : bool) (P : Prop) : (b -> P) -> (~~ b -> P) -> P.
Proof. mitauto. Qed.

Lemma bool_em' (b : bool) (P : Prop) : (b -> P) -> (~ b -> P) -> P.
Proof. mitauto. Qed.

(* Peirce's law is not intuitionistic. *)
Lemma peirce (a b : Prop) : ((a -> b) -> a) -> a.
Proof. Fail mitauto. Abort.

(* Peirce's law with excluded middle on p as a hypothesis. *)
Lemma peirce_em (p q : Prop) : (p \/ ~ p) -> ((p -> q) -> p) -> p.
Proof. mitauto. Qed.

(* Peirce's law on a bool atom (decidable). *)
Lemma peirce_bool (b : bool) (q : Prop) : ((b -> q) -> b) -> b.
Proof. mitauto. Qed.

Print Assumptions Ex3.
Print Assumptions peirce_em.
Print Assumptions peirce_bool.

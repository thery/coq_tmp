(* itauto's test-suite (test-suite/impl.v, arith.v, btauto.v), the goals
   that are propositional with theory atoms; [itauto tac] becomes
   [mitauto tac].  Each goal is tried; [Succeed] marks those we prove. *)
From mathcomp Require Import boot.
From Stdlib Require Import ZArith Lia.
From ItautoMC Require Import Tactic.

Open Scope Z_scope.

(* impl.v *)
Goal forall (A B C D:Prop), ((A -> C) -> B) -> (A -> D) -> (D -> C) -> B.
Proof. intros. mitauto. Qed.

(* arith.v l1 *)
Lemma l1 : forall (x:Z), x >= 0 -> x <= 0 -> x <> 0 -> False.
Proof. intros. mitauto lia. Qed.

(* arith.v cc *)
Lemma cc : forall (A:Type) (a b c:A) (d e:Z), d >= e -> a = b -> b = c -> a = c.
Proof. intros. mitauto congruence. Qed.

(* arith.v p_impl_p *)
Lemma p_impl_p : forall (p:Prop), p /\ True -> p.
Proof. intros. mitauto. Qed.

(* arith.v comb2 *)
Lemma comb2 : forall (p: Prop) (x: Z), p -> (p -> x = 0) -> x = 0.
Proof. intros. mitauto lia. Qed.

(* arith.v comb3 *)
Lemma comb3 : forall (p: Prop) (x: Z), x >= 0 -> x <= 0 -> (x = 0 -> p) -> p.
Proof. intros. mitauto lia. Qed.

(* arith.v comp_congr *)
Lemma comp_congr : forall (T:Type) (a b c:T) (p:Prop), a = b -> b = c -> (a = c -> p) -> p.
Proof. intros. mitauto congruence. Qed.

(* arith.v discr *)
Lemma discr : forall {A:Type} (a: A), a::nil = nil -> a::nil = a::nil -> False.
Proof. intros. mitauto congruence. Qed.

(* arith.v, case analysis on x = 0 \/ x = 1 (itauto declares equality
   on Z decidable; here lia proves the leaf clauses). *)
Goal forall x y, (x = 0 -> y = 0) -> (x = 1 -> y = 0) ->
   (~ (x = 0 \/ x = 1) -> y = 0) -> y = 0.
Proof. intros. mitauto lia. Qed.

(* arith.v, booleans: the boolean operators are read with their facts (bool.elpi). *)
Goal forall b, orb b true = true.
Proof. intros. mitauto. Qed.

Goal forall b, andb b b = b.
Proof. intros. mitauto. Qed.

(* btauto.v *)
Lemma test_neg_involutive b :  negb (negb b) = b.
Proof. mitauto. Qed.

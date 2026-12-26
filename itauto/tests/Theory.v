(* Goals whose leaves need a theory, proved by [mitauto lia] or
   [mitauto congruence]: the theory step keeps only the premises its proof
   uses (src/theory.elpi), so that one theory clause closes many branches.
   The number of clauses is printed with [Set Mitauto Trace] (bench/thy). *)
From mathcomp Require Import boot.
From Stdlib Require Import ZArith Lia.
From ItautoMC Require Import Tactic.

Open Scope Z_scope.

(* Example 2 of the paper with eight cases: one theory clause,
   [y = t -> x = y -> x = t], instead of one per case. *)
Lemma or8 (x y t : Z) (p1 p2 p3 p4 p5 p6 p7 p8 : Prop) :
  x = y -> p1 \/ p2 \/ p3 \/ p4 \/ p5 \/ p6 \/ p7 \/ p8 ->
  (p1 -> y = t) -> (p2 -> y = t) -> (p3 -> y = t) -> (p4 -> y = t) ->
  (p5 -> y = t) -> (p6 -> y = t) -> (p7 -> y = t) -> (p8 -> y = t) -> x = t.
Proof. mitauto lia. Qed.

(* Case splits the theory does not need: one clause [x = 0 -> x >= 0 \/ r]
   (41 clauses before the minimisation, 30 s). *)
Lemma split4 (x : Z) (r p1 q1 p2 q2 p3 q3 p4 q4 : Prop) :
  x = 0 -> (p1 \/ q1) -> (p2 \/ q2) -> (p3 \/ q3) -> (p4 \/ q4) ->
  (x >= 0 -> r) -> r.
Proof. mitauto lia. Qed.

(* The same with congruence. *)
Lemma csplit4 (A : Type) (a b c : A) (r p1 q1 p2 q2 p3 q3 p4 q4 : Prop) :
  a = b -> (p1 \/ q1) -> (p2 \/ q2) -> (p3 \/ q3) -> (p4 \/ q4) ->
  b = c -> (a = c -> r) -> r.
Proof. mitauto congruence. Qed.

(* A theory clause with a positive literal among several: the leaf
   conclusion [n \/ z \/ p] is proved whole by lia. *)
Lemma sign (x : Z) (n z p : Prop) :
  (x < 0 -> n) -> (x = 0 -> z) -> (0 < x -> p) -> n \/ z \/ p.
Proof. mitauto lia. Qed.

(* Several leaves, each needing its own clause. *)
Lemma max3 (x y z : Z) : (x <= y -> z = y) -> (y < x -> z = x) -> x <= z /\ y <= z.
Proof. mitauto lia. Qed.

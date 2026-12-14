(* Benchmark problems, stated in Prop.
   p1 .. p17: the propositional problems of F. J. Pelletier, "Seventy-five
   problems for testing automatic theorem provers", JAR 2(2), 1986.
   m1 .. m11: propositional goals whose atoms are mathcomp-style
   propositions ([x \in s], [m < n], [a = b], [P x]). *)

From mathcomp Require Import ssreflect ssrbool eqtype ssrnat seq.

Definition p1 := forall p q : Prop, (p -> q) <-> (~ q -> ~ p).
Definition p2 := forall p : Prop, ~ ~ p <-> p.
Definition p3 := forall p q : Prop, ~ (p -> q) -> (q -> p).
Definition p4 := forall p q : Prop, (~ p -> q) <-> (~ q -> p).
Definition p5 := forall p q r : Prop, ((p \/ q) -> (p \/ r)) -> (p \/ (q -> r)).
Definition p6 := forall p : Prop, p \/ ~ p.
Definition p7 := forall p : Prop, p \/ ~ ~ ~ p.
Definition p8 := forall p q : Prop, ((p -> q) -> p) -> p.
Definition p9 := forall p q : Prop,
  ((p \/ q) /\ (~ p \/ q) /\ (p \/ ~ q)) -> ~ (~ p \/ ~ q).
Definition p10 := forall p q r : Prop,
  (q -> r) -> (r -> (p /\ q)) -> (p -> (q \/ r)) -> (p <-> q).
Definition p11 := forall p : Prop, p <-> p.
Definition p12 := forall p q r : Prop, ((p <-> q) <-> r) <-> (p <-> (q <-> r)).
Definition p13 := forall p q r : Prop, (p \/ (q /\ r)) <-> ((p \/ q) /\ (p \/ r)).
Definition p14 := forall p q : Prop, (p <-> q) <-> ((q \/ ~ p) /\ (~ q \/ p)).
Definition p15 := forall p q : Prop, (p -> q) <-> (~ p \/ q).
Definition p16 := forall p q : Prop, (p -> q) \/ (q -> p).
Definition p17 := forall p q r s : Prop,
  ((p /\ (q -> r)) -> s) <-> ((~ p \/ q \/ s) /\ (~ p \/ ~ r \/ s)).

Definition m1 := forall (x : nat) (s1 s2 : seq nat),
  (x \in s1 -> x \in s2) -> ~ x \in s2 -> ~ x \in s1.
Definition m2 := forall m n : nat, m < n \/ ~ m < n.
Definition m3 := forall (P : nat -> Prop) (a b : nat),
  (a = b -> P a) -> ~ P a -> a <> b.
Definition m4 := forall (x : nat) (s1 s2 s3 : seq nat),
  (x \in s1 -> x \in s2) -> (x \in s2 -> x \in s3) -> x \in s1 -> x \in s3.
Definition m5 := forall m n p : nat,
  (m < n -> n < p) -> (n < p -> m < n) -> (m < n <-> n < p).
Definition m6 := forall (P : nat -> Prop) (m n : nat),
  (m <= n -> P m) -> (~ m <= n -> P m) -> P m.
Definition m7 := forall (x : nat) (s1 s2 : seq nat),
  x \in s1 \/ x \in s2 -> ~ x \in s1 -> x \in s2.
Definition m8 := forall a b c : nat,
  (a = b \/ b = c) -> (a = b -> a = c) -> (b = c -> a = c) -> a = c.
Definition m9 := forall (x m n : nat) (s : seq nat),
  ((x \in s -> m < n) -> x \in s) -> x \in s.
Definition m10 := forall (P Q : nat -> Prop) (x y : nat),
  ~ (P x /\ Q y) <-> (~ P x \/ ~ Q y).
Definition m11 := forall (x : nat) (s1 s2 s3 : seq nat),
  (x \in s1 <-> x \in s2) -> (x \in s2 <-> x \in s3) -> (x \in s1 <-> x \in s3).

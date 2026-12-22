(* Level 1-int with the connection checker: tests/Int.v with [imeson_conn]. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq fintype.
From Meson Require Import IMesonConn.

Lemma i1 (A B C : Prop) : (A -> B) -> (B -> C) -> A -> C.
Proof. imeson_conn. Qed.

Lemma i2 (A B : Prop) : A /\ B -> B /\ A.
Proof. imeson_conn. Qed.

Lemma i3 (A B : Prop) : A \/ B -> B \/ A.
Proof. imeson_conn. Qed.

Lemma i4 (A : Prop) : ~ ~ (A \/ ~ A).
Proof. imeson_conn. Qed.

Lemma i5 (A B C : Prop) : ((A \/ B) -> C) <-> ((A -> C) /\ (B -> C)).
Proof. imeson_conn. Qed.

Lemma i6 (A B C : Prop) : (((A -> B) -> C) -> C) -> ((A -> B) -> C) -> (A -> C) -> C.
Proof. imeson_conn. Qed.

Lemma i7 (A B : Prop) : ~ (A \/ B) <-> ~ A /\ ~ B.
Proof. imeson_conn. Qed.

(* Classically valid only: must fail. *)
Lemma f1 (A : Prop) : A \/ ~ A.
Proof. Fail imeson_conn. Abort.

Lemma f2 (A B : Prop) : ((A -> B) -> A) -> A.
Proof. Fail imeson_conn. Abort.

Lemma f3 (A : Prop) : ~ ~ A -> A.
Proof. Fail imeson_conn. Abort.

(* Decidable atoms: classical reasoning on them, no axiom. *)
Lemma d1 (a b : bool) : ((a -> b) -> a) -> a.
Proof. imeson_conn. Qed.

Lemma d2 (m n : nat) : m = n \/ m <> n.
Proof. imeson_conn. Qed.

Lemma d3 (T : eqType) (x y : T) (A : Prop) : (~ x = y -> A) -> (x = y -> A) -> A.
Proof. imeson_conn. Qed.

Lemma d4 (P : nat -> bool) (A : Prop) :
  (~ (forall n, n < 4 -> P n) -> A) -> ~ ~ (forall n, n < 4 -> P n) \/ A.
Proof. imeson_conn. Qed.

Lemma d5 (x y : nat) (s : seq nat) (A : Prop) :
  ((x \in s) -> A) -> (~~ (x \in s) -> x == y) -> A \/ (x == y).
Proof. imeson_conn. Qed.

(* Mixed: A is not decidable, so this still fails. *)
Lemma f4 (b : bool) (A : Prop) : (b -> A) -> A \/ ~ A.
Proof. Fail imeson_conn. Abort.

Print Assumptions i6.
Print Assumptions d1.
Print Assumptions d2.
Print Assumptions d3.
Print Assumptions d4.
Print Assumptions d5.

(* The checker uses no axiom, and imeson_conn does not load Classical_Prop. *)
Print Assumptions iconn_sound.
Fail Check Classical_Prop.classic.

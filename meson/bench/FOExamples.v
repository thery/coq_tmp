(* Examples of [meson [lemmas]] (MesonFO.v). *)
From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.

Lemma t1 (T : Type) (P Q : T -> Prop) (a : T) :
  (forall x, P x -> Q x) -> P a -> Q a.
Proof. meson []. Qed.

Lemma t2 (T : Type) (R : T -> T -> Prop) :
  (forall x y z, R x y -> R y z -> R x z) -> forall a b c d, R a b -> R b c -> R c d -> R a d.
Proof. meson []. Qed.

Lemma t3 (m n p : nat) : m <= n -> n <= p -> m <= p.
Proof. meson [leq_trans]. Qed.

Lemma t4 (T : Type) (P : T -> Prop) (a : T) : P a -> exists x, P x.
Proof. meson []. Qed.

Lemma t5 (T : eqType) (x y : T) : (x == y) = (y == x).
Proof. meson [eq_sym]. Qed.

Print Assumptions t3.

Lemma t6 (T : Type) (P Q : T -> Prop) :
  (exists x, P x) -> (forall x, P x -> Q x) -> exists x, Q x.
Proof. meson []. Qed.

Lemma t7 (T : Type) (R : T -> T -> Prop) (f : T -> T) :
  (forall x y z, R x y -> R y z -> R x z) -> (forall x, R x (f x)) ->
  forall x, R x (f (f (f x))).
Proof. meson []. Qed.

(* An existential premise of a lemma is a universal variable. *)
Lemma t8 (T : Type) (P Q : T -> Prop) (a : T) :
  ((exists x, P x) -> Q a) -> P a -> Q a.
Proof. meson []. Qed.

(* Types may be empty: without a term of type T, the instance needed is
   rejected. *)
Lemma t9 (T : Type) (P : T -> Prop) (Q : Prop) :
  (forall x : T, P x) -> (forall x : T, P x -> Q) -> Q.
Proof. Fail meson []. Abort.

(* Step 0: decidable atoms through the classical checker, no axiom. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq fintype.
From Meson Require Import Meson.

(* Peirce on booleans and on nat equality. *)
Lemma peirce_bool (a b : bool) : ((a -> b) -> a) -> a.
Proof. meson. Qed.

Lemma peirce_eq (m n p : nat) : ((m = n -> p = 0) -> m = n) -> m = n.
Proof. meson. Qed.

(* mathcomp booleans: == and <= and membership. *)
Lemma em_mix (x y : nat) (s : seq nat) :
  (x == y) || ~~ (x == y) /\ ((x \in s) -> (x <= y) \/ ~ (x <= y)).
Proof. meson. Qed.

Lemma contra_eq (T : eqType) (x y z : T) : (~ (x = y) -> z = x) -> ~ (z = x) -> x = y.
Proof. meson. Qed.

(* Bounded quantifiers and finType quantifiers as atoms. *)
Lemma bounded (P : nat -> bool) :
  (forall n, n < 5 -> P n) \/ ~ (forall n, n < 5 -> P n).
Proof. meson. Qed.

Lemma fin_dn (P : 'I_3 -> bool) (q : bool) :
  (~ (forall x, P x) -> q) -> (q -> exists x, P x) -> (exists x, P x) \/ (forall x, P x).
Proof. meson. Qed.

(* An undecidable atom: classical. *)
Lemma peirce_prop (A B : Prop) : ((A -> B) -> A) -> A.
Proof. meson. Qed.

Print Assumptions peirce_bool.
Print Assumptions peirce_eq.
Print Assumptions em_mix.
Print Assumptions contra_eq.
Print Assumptions bounded.
Print Assumptions fin_dn.
Print Assumptions peirce_prop.

(* meson_dec uses no axiom, meson_sound only classic. *)
Print Assumptions meson_dec.
Print Assumptions meson_sound.

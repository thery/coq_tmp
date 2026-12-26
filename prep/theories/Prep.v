(* The Rocq definitions and lemmas of the preprocessor (prep/): the
   explicit application and the helper facts of the booleans of
   prep/elpi/ho.elpi.  No axiom. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype.

(* [prep_app f x] is [f x]: the explicit application (Meng and Paulson's
   hAPP), a first-order function symbol of two arguments, so that a
   variable of function type can be an argument of a symbol and be
   applied (prep/elpi/ho.elpi). *)
Definition prep_app {A B : Type} (f : A -> B) (x : A) : B := f x.

(* The helper facts of the booleans: the boolean constants and
   connectives, [==] and the equality of booleans read as propositions
   (prep/elpi/ho.elpi, section 2). *)
Lemma prep_true : is_true true.
Proof. by []. Qed.

Lemma prep_false : ~ is_true false.
Proof. by []. Qed.

Lemma prep_andb : forall a b : bool, is_true a /\ is_true b <-> is_true (a && b).
Proof. by move=> a b; apply: rwP andP. Qed.

Lemma prep_orb : forall a b : bool, is_true a \/ is_true b <-> is_true (a || b).
Proof. by move=> a b; apply: rwP orP. Qed.

Lemma prep_negb : forall a : bool, ~ is_true a <-> is_true (~~ a).
Proof. by move=> a; apply: rwP negP. Qed.

Lemma prep_implb : forall a b : bool, (is_true a -> is_true b) <-> is_true (a ==> b).
Proof. by move=> a b; apply: rwP implyP. Qed.

Lemma prep_eqP (T : eqType) : forall x y : T, x = y <-> is_true (x == y).
Proof. by move=> x y; apply: rwP eqP. Qed.

Lemma prep_bool_ext : forall a b : bool, a = b <-> (is_true a <-> is_true b).
Proof. by move=> [] [] /=; split=> // -[H1 H2]; [move: (H1 erefl) | move: (H2 erefl)]. Qed.

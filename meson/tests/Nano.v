(* Tests of the tactic nano (MesonNano.v). *)
From elpi Require Import elpi.
From mathcomp Require Import ssreflect.
From Meson Require Import MesonFCheck MesonNano.

Section Tests.

Variable T : Type.
Variable t0 : T.

(* The drinker's paradox. *)
Lemma drinker (P : T -> Prop) : exists y, forall x, P y -> P x.
Proof. nano. Qed.

(* Functions, and facts given to the tactic. *)
Lemma facts (f : T -> T) (P : T -> Prop) (a : T) :
  (forall x, P x -> P (f x)) -> P a -> P (f (f (f a))).
Proof. nano. Qed.

Lemma facts2 (f : T -> T) (P : T -> Prop) (a : T)
  (Hf : forall x, P x -> P (f x)) (Ha : P a) : P (f (f a)).
Proof. nano [Hf; Ha]. Qed.

(* Atoms that are not applications of a symbol to the domain: [R x 3]
   is the predicate [fun x => R x 3] (3 is not in the domain T). *)
Lemma other_args (R : T -> nat -> Prop) :
  (forall x, R x 3) -> exists y, R y 3.
Proof. nano. Qed.

(* Equality.  The checker has no equality: [x = y] is an atom like any
   other (the predicate [@eq T]).  Goals that need the equality axioms get
   them as facts, Rocq lemmas (eq_refl, eq_sym, eq_trans, f_equal and the
   congruence of the predicates); an application given as a fact is
   written in parentheses. *)
Lemma eq_congr (P : T -> Prop) x y : x = y -> P x -> P y.
Proof. by move->. Qed.

(* Pelletier 48. *)
Lemma p48 (a b c d : T) :
  (a = b \/ c = d) /\ (a = c \/ b = d) -> a = d \/ b = c.
Proof. nano [(@eq_sym T); (@eq_trans T)]. Qed.

(* Pelletier 49: nano finds no proof in 900 s with the facts
   [(@eq_sym T); (@eq_trans T); (@eq_congr P)].
Lemma p49 (P : T -> Prop) (a b : T) :
  (exists x y : T, forall z, z = x \/ z = y) /\ P a /\ P b /\ a <> b ->
  forall x, P x. *)

(* Pelletier 51. *)
Lemma p51 (P : T -> T -> Prop) :
  (exists z w, forall x y, P x y <-> x = z /\ y = w) ->
  exists z, forall x, (exists w, forall y, P x y <-> y = w) <-> x = z.
Proof. nano [(@eq_refl T); (@eq_sym T); (@eq_trans T)]. Qed.

(* A congruence of a function. *)
Lemma fcongr (f : T -> T) (a b c : T) : a = b -> b = c -> f a = f c.
Proof. nano [(@eq_trans T); (@f_equal T T f)]. Qed.

(* The problems of nanocheck/gaps.elpi: nanoCoP's step into a one-clause
   matrix (g6), the same step with a matrix that is not a whole child of
   a beta node (g7, fcheck's FBetaOne), a lemma (g7b, FLem).  For g7 and
   g7b the certificate is checked to contain the step. *)
Lemma g6 (a : T -> Prop) (l : Prop) (c d : T) :
  (a c \/ l) /\ (l -> a d) /\ (forall y, a y -> l) -> (exists x, a x) /\ l.
Proof. nano. Qed.

Lemma g7 (a : T -> Prop) (l m k : Prop) (c d : T) :
  (a c \/ l) /\ (l -> a d) /\ (forall y, a y -> l) /\ m /\ k ->
  ((exists x, a x) /\ m) /\ (l /\ k).
Proof. elpi nano. match goal with |- context [FBetaOne] => idtac end. nano_check. Qed.

Lemma g7b (a : T -> Prop) (l m : Prop) (c d : T) :
  (a c \/ l) /\ (l -> a d) /\ (forall y, a y -> l) /\ m -> ((exists x, a x) /\ m) /\ l.
Proof. elpi nano. match goal with |- context [FLem] => idtac end. nano_check. Qed.

End Tests.

Print Assumptions drinker.
Print Assumptions p48.
Print Assumptions g7b.

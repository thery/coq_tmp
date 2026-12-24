(* Tests of the tactic nano (MesonNano.v). *)
From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrbool.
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

(* Equality.  [x = y] on the domain is the predicate [@eq T]; when the
   goal has it, the tactic adds the equality axioms (reflexivity,
   [x = y -> x = z -> y = z], the congruences of the function and
   predicate symbols), Rocq lemmas with their proofs.  Pelletier's
   problems with equality: 48, 51, 52, 54, 56, 58, 61 are proved; 49 and
   53 are not (nano finds no proof). *)

(* Pelletier 48. *)
Lemma p48 (a b c d : T) :
  (a = b \/ c = d) /\ (a = c \/ b = d) -> a = d \/ b = c.
Proof. nano. Qed.

(* Pelletier 51. *)
Lemma p51 (P : T -> T -> Prop) :
  (exists z w, forall x y, P x y <-> x = z /\ y = w) ->
  exists z, forall x, (exists w, forall y, P x y <-> y = w) <-> x = z.
Proof. nano. Qed.

(* Pelletier 52. *)
Lemma p52 (F : T -> T -> Prop) :
  (exists z w, forall x y, F x y <-> x = z /\ y = w) ->
  exists w, forall y, (exists z, forall x, F x y <-> x = z) <-> y = w.
Proof. nano. Qed.

(* Pelletier 54 (Montague's paradox of grounded classes). *)
Lemma p54 (F : T -> T -> Prop) :
  (forall y, exists z, forall x, F x z <-> x = y) ->
  ~ exists w, forall x, F x w <-> forall u, F x u -> exists y, F y u /\ ~ exists z, F z u /\ F z y.
Proof. nano. Qed.

(* Pelletier 56. *)
Lemma p56 (F : T -> Prop) (f : T -> T) :
  (forall x, (exists y, F y /\ x = f y) -> F x) <-> (forall x, F x -> F (f x)).
Proof. nano. Qed.

(* Pelletier 58. *)
Lemma p58 (f g : T -> T) :
  (forall x y, f x = g y) -> forall x y, f (f x) = f (g y).
Proof. nano. Qed.

(* Pelletier 61. *)
Lemma p61 (f : T -> T -> T) :
  (forall x y z, f x (f y z) = f (f x y) z) ->
  forall x y z w, f x (f y (f z w)) = f (f (f x y) z) w.
Proof. nano. Qed.

(* A congruence of a function, without quantifier: the domain is the type
   of the equality. *)
Lemma fcongr (f : T -> T) (a b c : T) : a = b -> b = c -> f a = f c.
Proof. nano. Qed.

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

(* Variables over a sort ([forall P Q : Prop]) are introduced first: the
   statement of mathcomp's [contra_not]. *)
Lemma contra_not_nano : forall P Q : Prop, (Q -> P) -> ~ P -> ~ Q.
Proof. nano. Qed.
Check (contra_not_nano : forall P Q : Prop, (Q -> P) -> (~ P -> ~ Q)).
Check (@ssrbool.contra_not : forall P Q : Prop, (Q -> P) -> (~ P -> ~ Q)).

(* The element of the domain: the first variable of the goal when the
   context has none, or a constant of the goal. *)
Lemma no_element (U : Type) (R : U -> U -> Prop) :
  forall x : U, (forall y, R y y) -> exists z, R x z.
Proof. nano. Qed.

Lemma constant_element : exists n : nat, n = 0.
Proof. nano. Qed.

Print Assumptions drinker.
Print Assumptions p48.
Print Assumptions g7b.
Print Assumptions contra_not_nano.

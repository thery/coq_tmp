(* The tactic nano on goals over several types (sorts), with the lighter
   guards (prep/types.elpi, nanom_sound): a sort with an element known
   has no guard, the others keep theirs, and only the functions into
   them have typing axioms.  Axiom: classic. *)
From mathcomp Require Import ssreflect ssrbool seq.
From Meson Require Import MesonFTerm MesonNano.

(* Both sorts have an element: no guard, no typing axiom. *)
Lemma both_mono (A B : Type) (a : A) (b : B) (R : A -> B -> Prop) :
  (forall x y, R x y) -> R a b.
Proof. nano. Qed.

(* A has an element, B has none: B keeps its guard, f into B its typing axiom. *)
Lemma mixed (A B : Type) (a : A) (f : A -> B) (P : B -> Prop) :
  (forall y, P y) -> exists x, P (f x).
Proof. nano. Qed.

(* A sort known only through an intermediate term: h (g x) with g x in B. *)
Lemma middle_sort (A B C : Type) (g : A -> B) (h : B -> C) (P : A -> Prop) (Q : C -> Prop) :
  (forall x, P x -> Q (h (g x))) -> forall x, P x -> exists z, Q z.
Proof. nano. Qed.

(* Classical, over two sorts with elements: the drinker in B of the
   property "P z y for all z in A". *)
Lemma drinker2 (A B : Type) (a : A) (b : B) (P : A -> B -> Prop) :
  exists y, forall x, (forall z, P z y) -> forall z, P z x.
Proof. nano. Qed.

(* Equality on a sort with an element (A) and on one without (B): f
   into B keeps its typing axiom. *)
Lemma eq_mixed (A B : Type) (a : A) (f : A -> B) : forall x y : A, x = y -> f x = f y.
Proof. nano. Qed.

(* No element known: the sort unit is added, A and B keep their guards. *)
Lemma no_elements (A B : Type) (f : A -> B) (g : B -> A) :
  (forall x, g (f x) = x) -> forall x y, f x = f y -> x = y.
Proof. nano. Qed.

(* Negative: false when B is empty, and no element of B is known. *)
Lemma empty_sort (A B : Type) (a : A) (P : B -> Prop) : (forall y, P y) -> exists y, P y.
Proof. Fail nano. Abort.

(* Negative: not valid (R a b need not hold). *)
Lemma not_valid (A B : Type) (a : A) (b : B) (R : A -> B -> Prop) :
  (exists x y, R x y) -> R a b.
Proof. Fail nano. Abort.

(* Negative, the checker: [wsf] refuses a variable of sort 0 at an
   argument of sort 1 (the premise of nanom_sound is then false). *)
Lemma wsf_refuses :
  @wsf (fun _ => nat) [:: existT _ 0 0] [:: [:: 1]] [::] [::] 1 [::]
    (XAll 0 (XAtom 0 [:: TVar 0])) = false.
Proof. by []. Qed.

Print Assumptions both_mono.
Print Assumptions mixed.
Print Assumptions no_elements.

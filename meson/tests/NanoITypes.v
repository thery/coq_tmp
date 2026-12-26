(* The tactics nanoi and nanoi_kripke on first-order goals over several
   types (sorts), or over one type without an element in the context:
   the goal is read in the sum of its types, each quantifier guarded by
   "of sort i", the function symbols with their typing axioms
   (nanocheck/nanoi-sorts.elpi).  nanoi: proof term, no axiom; nanoi_kripke:
   ficheck, axiom classic. *)
From mathcomp Require Import ssreflect ssrbool seq.
From Meson Require Import MesonNanoI MesonNanoIKripke.

(* Two sorts: a relation between A and B, instantiated at an element of A. *)
Lemma sorts2 (A B : Type) (a : A) (R : A -> B -> Prop) :
  (forall x y, R x y) -> forall y, R a y.
Proof. nanoi. Qed.

(* The same with the Kripke checker. *)
Lemma sorts2_k (A B : Type) (a : A) (R : A -> B -> Prop) :
  (forall x y, R x y) -> forall y, R a y.
Proof. nanoi_kripke. Qed.

(* A function from A to B: its typing axiom puts [f a] in B. *)
Lemma sorts_fun (A B : Type) (f : A -> B) (P : B -> Prop) (a : A) :
  (forall y, P y) -> P (f a).
Proof. nanoi. Qed.

(* The same with the Kripke checker. *)
Lemma sorts_fun_k (A B : Type) (f : A -> B) (P : B -> Prop) (a : A) :
  (forall y, P y) -> P (f a).
Proof. nanoi_kripke. Qed.

(* An existential over B with a witness built by a function from A. *)
Lemma sorts_ex (A B : Type) (f : A -> B) (P : B -> Prop) (Q : A -> Prop) :
  (forall x, Q x -> P (f x)) -> (exists x, Q x) -> exists y, P y.
Proof. nanoi. Qed.

(* The same with the Kripke checker. *)
Lemma sorts_ex_k (A B : Type) (f : A -> B) (P : B -> Prop) (Q : A -> Prop) :
  (forall x, Q x -> P (f x)) -> (exists x, Q x) -> exists y, P y.
Proof. nanoi_kripke. Qed.

(* nat and bool, no element in the context: O and true are the elements. *)
Lemma nat_bool (f : nat -> bool) (P : bool -> Prop) :
  (forall b, P b) -> forall n, P (f n).
Proof. nanoi. Qed.

(* Three sorts and facts given to the tactic. *)
Lemma three_sorts (A B C : Type) (g : A -> B) (h : B -> C) (P : A -> Prop) (Q : C -> Prop)
  (H1 : forall x, P x -> Q (h (g x))) : forall x, P x -> exists z, Q z.
Proof. nanoi [H1]. Qed.

(* The same with the Kripke checker. *)
Lemma three_sorts_k (A B C : Type) (g : A -> B) (h : B -> C) (P : A -> Prop) (Q : C -> Prop)
  (H1 : forall x, P x -> Q (h (g x))) : forall x, P x -> exists z, Q z.
Proof. nanoi_kripke [H1]. Qed.

(* One type without an element in the context: valid, the sort may be empty. *)
Lemma no_element (U : Type) (R : U -> U -> Prop) :
  (forall x y, R x y) -> forall x, exists y, R x y.
Proof. nanoi. Qed.

(* The same with the Kripke checker. *)
Lemma no_element_k (U : Type) (R : U -> U -> Prop) :
  (forall x y, R x y) -> forall x, exists y, R x y.
Proof. nanoi_kripke. Qed.

(* A variable of a function sort applied and given as an argument: the
   explicit application (hAPP). *)
Lemma hol_app (T : Type) (a : pred T) (x : T)
    (H : forall (b : pred T) (y : T), b y -> has b [:: y]) : a x -> has a [:: x].
Proof. nanoi [H]. Qed.

(* The same with the Kripke checker. *)
Lemma hol_app_k (T : Type) (a : pred T) (x : T)
    (H : forall (b : pred T) (y : T), b y -> has b [:: y]) : a x -> has a [:: x].
Proof. nanoi_kripke [H]. Qed.

(* [size s] and [size (f s)] in the sort nat; the equality axioms. *)
Lemma closed_terms (T : Type) (s : seq T) (f : seq T -> seq T) (P : nat -> Prop)
    (H : forall t, f t = t) : P (size s) -> P (size (f s)).
Proof. nanoi [H]. Qed.

(* The same with the Kripke checker. *)
Lemma closed_terms_k (T : Type) (s : seq T) (f : seq T -> seq T) (P : nat -> Prop)
    (H : forall t, f t = t) : P (size s) -> P (size (f s)).
Proof. nanoi_kripke [H]. Qed.

(* B has no element in the context, but [f a] is one. *)
Lemma reached_sort (A B : Type) (a : A) (f : A -> B) (P : B -> Prop) :
  (forall x, P (f x)) -> exists y, P y.
Proof. nanoi. Qed.

(* Negative: false when U is empty (no element known): both refuse it. *)
Lemma empty_sort (U : Type) (P : U -> Prop) : (forall x, P x) -> exists x, P x.
Proof. Fail nanoi. Fail nanoi_kripke. Abort.

(* Negative: the drinker over two sorts is not intuitionistically valid. *)
Lemma drinker2 (A B : Type) (a : A) (b : B) (P : A -> B -> Prop) :
  exists x, P x b -> forall y, P y b.
Proof. Fail nanoi. Fail nanoi_kripke. Abort.

(* Negative: excluded middle on an atom over two sorts. *)
Lemma em2 (A B : Type) (a : A) (b : B) (R : A -> B -> Prop) : forall x y, R x y \/ ~ R x y.
Proof. Fail nanoi. Fail nanoi_kripke. Abort.

Print Assumptions sorts2.
Print Assumptions sorts_fun.
Print Assumptions sorts_ex.
Print Assumptions nat_bool.
Print Assumptions three_sorts.
Print Assumptions no_element.
Print Assumptions sorts2_k.
Print Assumptions three_sorts_k.
Print Assumptions hol_app.
Print Assumptions closed_terms.
Print Assumptions closed_terms_k.

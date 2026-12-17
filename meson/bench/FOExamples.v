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

(* Options (Meson.v): each one changes the outcome. *)

(* Meson Unfold: [involutive f] is [cancel f f], that is
   [forall x, f (f x) = x]; both constants must be allowed. *)
Lemma u1 (T : Type) (f : T -> T) x : involutive f -> f (f x) = x.
Proof. meson []. Qed.

Section UnfoldOnly.
Local Set Meson Unfold "none".
Lemma u2 (T : Type) (f : T -> T) x : involutive f -> f (f x) = x.
Proof. Fail meson []. Abort.
Local Set Meson Unfold "cancel".
Lemma u3 (T : Type) (f : T -> T) x : involutive f -> f (f x) = x.
Proof. Fail meson []. Abort.
Local Set Meson Unfold "involutive cancel".
Lemma u4 (T : Type) (f : T -> T) x : involutive f -> f (f x) = x.
Proof. meson []. Qed.
End UnfoldOnly.

(* Meson Views: [eqP] is read as [x = y <-> x == y]. *)
Lemma v1 (T : eqType) (x y : T) : x == y -> x = y.
Proof. meson [@eqP]. Qed.

Section NoViews.
Local Unset Meson Views.
Lemma v2 (T : eqType) (x y : T) : x == y -> x = y.
Proof. Fail meson [@eqP]. Abort.
End NoViews.

(* Meson Conversion: [eq_irrelevance] is stated on an [eqType]; Rocq's
   unification finds [nat_eqType] for [nat] (canonical structure). *)
Section Conversion.
Local Set Meson Conversion "syntactic".
Lemma c1 (x y : nat) (e1 e2 : x = y) : e1 = e2.
Proof. Fail meson [@eq_irrelevance]. Abort.
Lemma c3 (A B C : Type) (f : B -> C) (g : A -> B) :
  injective f -> injective g -> injective (f \o g).
Proof. Fail meson []. Abort.
Local Set Meson Conversion "unification".
Lemma c2 (x y : nat) (e1 e2 : x = y) : e1 = e2.
Proof. meson [@eq_irrelevance]. Qed.
(* The goal is unfolded too: [injective (f \o g)] is introduced; [(f \o g) x]
   is [f (g x)] by conversion only. *)
Lemma c4 (A B C : Type) (f : B -> C) (g : A -> B) :
  injective f -> injective g -> injective (f \o g).
Proof. meson []. Qed.
End Conversion.

Print Assumptions u4.
Print Assumptions v1.
Print Assumptions c2.
Print Assumptions c4.

(* Meson Budget: the number of inference steps of a search. *)
Section Budget.
Local Set Meson Budget 10.
Lemma b1 (T : Type) (R : T -> T -> Prop) (f : T -> T) :
  (forall x y z, R x y -> R y z -> R x z) -> (forall x, R x (f x)) ->
  forall x, R x (f (f (f x))).
Proof. Fail meson []. Abort.
End Budget.

(* Meson Term Size: the atoms [R x (f (f x))] have more than 5 nodes. *)
Section TermSize.
Local Set Meson Term Size 5.
Lemma s1 (T : Type) (R : T -> T -> Prop) (f : T -> T) :
  (forall x y z, R x y -> R y z -> R x z) -> (forall x, R x (f x)) ->
  forall x, R x (f (f (f x))).
Proof. Fail meson []. Abort.
End TermSize.

(* Unknowns left by Rocq's unification (Meson Conversion "unification",
   the default).  Rocq's unification of [g x = y] (canLR) with [t = g s]
   or of the view below with the unfolded goal leaves Rocq evars in the
   atom, for example the domain [?T] of [fun _ : ?T => t]; an evar whose
   context was extended, [?e@{x := u}], is seen by Elpi as a unification
   variable applied to the term u, outside the pattern fragment of its
   unification, and meson used to stop with the Elpi error "Unification
   problem outside the pattern fragment" (held-out test: perm.cast_perm_sym,
   morphism.mem_morphpre).  The match is now kept only when it leaves no
   unknown: e1 fails without the equality axioms (meson needs the symmetry
   of [=]; with the default Meson Equality "retry" it is proved, q1 below),
   e2 and e3 are proved; none of them stops with an error. *)
Section Unknowns.
Lemma e1 (A B : Type) (f : A -> B) (g : B -> A) :
  cancel f g -> forall (s : B) (t : A), s = f t -> t = g s.
Proof. Local Set Meson Equality "off". Fail meson [@canLR]. Abort.

Lemma e2 (A B : Type) (f : A -> B) (g : B -> A) :
  cancel f g -> forall (s : B) (t : A), s = f t -> g s = t.
Proof. meson [@canLR]. Qed.

(* With the equality axioms (option Meson Equality, "on" or the default
   "retry"), e1 is proved, from the hypothesis [cancel f g] alone. *)
Lemma q1 (A B : Type) (f : A -> B) (g : B -> A) :
  cancel f g -> forall (s : B) (t : A), s = f t -> t = g s.
Proof. Local Set Meson Equality "on". meson []. Qed.
Lemma q2 (f : nat -> nat) (a b c : nat) : a = b -> b = c -> f c = f a.
Proof. Local Set Meson Equality "on". meson []. Qed.
Print Assumptions q2.

Lemma preP (T rT : finType) (D : {set T}) (f : T -> rT) (R : {set rT}) x :
  reflect (x \in D /\ f x \in R) (x \in D :&: f @^-1: R).
Proof. by rewrite !inE; apply: andP. Qed.

Definition pre {T rT : finType} (f : T -> rT) (D : {set T}) (R : {set rT}) :=
  D :&: f @^-1: R.

Lemma e3 (T rT : finType) (D : {set T}) (f : T -> rT) (R : {set rT}) x :
  x \in D -> f x \in R -> x \in pre f D R.
Proof. meson [@preP]. Qed.
End Unknowns.

(* Universals in premises: the premise [{subset A <= C}] (an atom that
   unfolds to [forall x, x \in A -> x \in C]) gets the definition
   [forall A C, (forall x, x \in A -> x \in C) -> {subset A <= C}],
   Skolemized for the search, and proved by a case split on the Skolem
   term (k1; no element of T is needed).  An explicit universal premise is
   treated the same way (k2).  With [Set Meson Unfold "none"] k1 fails:
   the definition comes from unfolding. *)
Lemma k1 (T : eqType) (A B C : {pred T}) (P : Prop) :
  ({subset A <= C} -> P) -> {subset A <= B} -> {subset B <= C} -> P.
Proof. meson []. Qed.

Lemma k1n (T : eqType) (A B C : {pred T}) (P : Prop) :
  ({subset A <= C} -> P) -> {subset A <= B} -> {subset B <= C} -> P.
Proof. Set Meson Unfold "none". Fail meson []. Abort.

Lemma k2 (T : Type) (Q U S : T -> Prop) (P : Prop) :
  ((forall x, Q x -> S x) -> P) -> (forall x, Q x -> U x) -> (forall x, U x -> S x) -> P.
Proof. meson []. Qed.

Print Assumptions k1.
Print Assumptions k2.

(* The same problem in bench/MesonWhy.v (9 goals of the held-out test
   printed no reason): the atoms of a statement were computed after its
   variables were replaced by unification variables, so Rocq typed [f (g
   a)] with [f] of unknown type and gave back a variable applied to [g a]
   (Elpi error "Non deterministic pruning"); they are now computed under
   the variables, which are replaced at the end.  And a predicate
   variable at the head of an atom ([P x y] in [{all2 P}]) was taken for
   a constant (Rocq error "gref part is illformed"). *)
From elpi Require Import elpi.
From Meson Require Import MesonWhy.

Lemma w1 (Q : Prop)
  (L : forall (B C : Type) (g : B -> nat) (f : nat -> C) (a : B) (c : C), f (g a) = c -> Q) :
  Q.
Proof. elpi meson_why "w1" (L). elpi meson_why "w2" (@in2W). Abort.

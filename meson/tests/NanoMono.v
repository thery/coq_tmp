(* Tests of the monomorphisation of the facts of nano (prep/elpi/mono.elpi):
   a fact with type parameters ([T : Type], [T : eqType]) is replaced by
   its instances at the types of the goal and of the other facts. *)
From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Meson Require Import MesonFCheck MesonNano.

(* revK stated as a first-order equation over any type A (revK itself is
   [cancel rev rev], a constant nano does not unfold). *)
Lemma revK' (A : Type) (l : seq A) : rev (rev l) = l.
Proof. exact: revK. Qed.

(* A parameter of sort Type, found from the type [seq nat] of l. *)
Lemma mono_revK (P : seq nat -> Prop) (l : seq nat) : P l -> P (rev (rev l)).
Proof. nano [revK']. Qed.

(* Two polymorphic facts of seq.v (catA, cats0) at the type [seq bool]. *)
Lemma mono_catA (s1 s2 s3 : seq bool) : s1 ++ (s2 ++ s3 ++ [::]) = (s1 ++ s2) ++ s3.
Proof. nano [@catA; @cats0]. Qed.

(* One fact (cats0) used at two types, [seq nat] and [seq bool]. *)
Lemma mono_cats0_two (s1 : seq nat) (s2 : seq bool) :
  size (s1 ++ [::]) = size s1 /\ s2 ++ [::] = s2.
Proof. nano [@cats0]. Qed.

(* size_cat with the element type of the lists, under a predicate. *)
Lemma mono_size_cat (s1 s2 : seq nat) (P : nat -> Prop) :
  P (size s1 + size s2) -> P (size (s1 ++ s2)).
Proof. nano [@size_cat]. Qed.

(* A structure parameter ([T : eqType] of eq_refl): the instances for
   [nat] and [seq nat] come from the canonical structures. *)
Lemma mono_eq_refl (x : nat) (s : seq nat) : x == x /\ s == s.
Proof. nano [@eq_refl]. Qed.

(* revK itself, a [cancel], as a first-order fact over any type: a
   function, whose instances are beta-reduced terms; at [seq nat] and at
   [seq bool]. *)
Lemma mono_revK_fun (s : seq nat) (t : seq bool) (P : seq nat -> Prop) :
  P s -> P (rev (rev s)) /\ rev (rev t) = t.
Proof. nano [(fun (A : Type) (l : seq A) => revK l)]. Qed.

(* eq_sym ([T : eqType]) at nat's eqType, from the symbol [==] of the
   goal. *)
Lemma mono_eq_sym (x y : nat) (P : bool -> Prop) : P (x == y) -> P (y == x).
Proof. nano [@eq_sym]. Qed.

(* A fact given at its instance is left as it is. *)
Lemma mono_given (P : seq nat -> Prop) (l : seq nat) : P l -> P (rev (rev l)).
Proof. nano [(revK' nat)]. Qed.

(* A fact whose instance is needed only at a type that appears in the
   instance of another fact: [seq (seq nat)] comes from hA at [nat], in
   round 1, and gives hB its instance in round 2. *)
Section Rounds.
Variable R : forall T : Type, T -> Prop.
Hypothesis hA : forall (T : Type) (s : seq T), R (seq (seq T)) [:: s].
Hypothesis hB : forall (T : Type) (ss : seq (seq T)), R (seq (seq T)) ss -> R nat 0.

Lemma mono_round2 (s : seq nat) (P : seq nat -> Prop) (Q : Prop) :
  P s -> (forall n : nat, R nat n -> Q) -> Q.
Proof. nano [hA; hB]. Qed.
End Rounds.

(* Negative tests: the messages name the parameter refused. *)

(* No type of the goal matches the parameter of catA ([seq ?T] against
   [nat] only). *)
Lemma mono_no_instance (x : nat) : x = x.
Proof.
Fail nano [@catA].
Abort.

(* mem_cat has an instance at nat (its symbols [in_mem], [mem] at nat's
   eqType); its terms [mem s] are of type [mem_pred nat], a sort of a
   higher universe than seq.v's lists: the table of the sorts is a match
   (prep/elpi/types.elpi, ts-sort-table), so it is accepted. *)
Lemma mono_mem_cat (x : nat) (s1 s2 : seq nat) :
  x \in s1 ++ s2 = (x \in s1) || (x \in s2).
Proof. nano [@mem_cat]. Qed.

(* A type parameter under a connective of a fact is not instantiated. *)
Lemma mono_inner (P : nat -> Prop) (n : nat) :
  (P n -> forall T : Type, forall l : seq T, rev (rev l) = l) -> True.
Proof.
Fail nano.
Abort.

(* With one round, hB has no instance (the type [seq (seq nat)] would
   come in round 2). *)
Elpi Accumulate nano lp:{{ :before "prep-mono-rounds" prep-mono-rounds 1 :- !. }}.
Section OneRound.
Variable R : forall T : Type, T -> Prop.
Hypothesis hA : forall (T : Type) (s : seq T), R (seq (seq T)) [:: s].
Hypothesis hB : forall (T : Type) (ss : seq (seq T)), R (seq (seq T)) ss -> R nat 0.

Lemma mono_one_round (s : seq nat) (P : seq nat -> Prop) (Q : Prop) :
  P s -> (forall n : nat, R nat n -> Q) -> Q.
Proof.
Fail nano [hA; hB].
Abort.
End OneRound.

(* The same preprocessing in front of meson (tag [mono]): meson's own
   unification already finds these instances, the tag gives it the
   instances instead of the polymorphic lemmas. *)
From Meson Require Import MesonFO.

(* catA and cats0 at [seq bool], given as instances to meson. *)
Lemma meson_mono_catA (s1 s2 s3 : seq bool) : s1 ++ (s2 ++ s3 ++ [::]) = (s1 ++ s2) ++ s3.
Proof. meson mono [@catA; @cats0]. Qed.

(* The same goal without the tag: meson instantiates the type itself. *)
Lemma meson_catA (s1 s2 s3 : seq bool) : s1 ++ (s2 ++ s3 ++ [::]) = (s1 ++ s2) ++ s3.
Proof. meson [@catA; @cats0]. Qed.

(* A structure parameter for meson: eq_refl at nat and [seq nat]. *)
Lemma meson_mono_eq_refl (x : nat) (s : seq nat) : x == x /\ s == s.
Proof. meson mono [@eq_refl]. Qed.

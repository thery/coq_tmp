(* Tests of the higher-order parts of the preprocessor (prep/elpi/ho.elpi) and
   of the monomorphisation of facts whose type parameter is not their
   first binder (prep/elpi/mono.elpi), with nano and nanoi. *)
From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Meson Require Import MesonFCheck MesonNano MesonNanoI.

(* nano's step budget (MesonNano.v, nano-budget). *)
Elpi Accumulate nano lp:{{ :before "nano-budget" nano-budget 20000 :- !. }}.

(* 1. Definitions of formulas: [commutative addn], [cancel], [=i] are
   unfolded (in the facts and in the goal). *)
Lemma ho_commutative (m n p : nat) : m + n + p = n + (p + m).
Proof. Time nano [@addnC; @addnCA]. Qed.

Lemma ho_cancel (s : seq nat) (P : seq nat -> Prop) : P s -> P (rev (rev s)).
Proof. Time nano [@revK]. Qed.

(* The instance of mem_cat has terms [mem s] of type [mem_pred T]: the
   table of the sorts is a match, so a sort may be in any universe. *)
Lemma ho_eq_mem (T : eqType) (s1 s2 : seq T) : s1 ++ s2 =i s2 ++ s1.
Proof. Time nano [@mem_cat; @orbC]. Qed.

(* 2. bool: the boolean connectives and [==] related to the logical ones
   (helper facts). *)
Lemma ho_negb (n : nat) : (n < n) = false.
Proof. Time nano [@ltnNge; @leqnn]. Qed.

Lemma ho_andb (a b : bool) : a && b -> b.
Proof. nano. Qed.

Lemma ho_eqP (x y : nat) : x == y -> y = x.
Proof. nano. Qed.

Lemma ho_andb_i (a b : bool) : a && b -> b.
Proof. Time nanoi. Qed.

(* 3. Explicit application: [a x] with [a] bound in a fact. *)
Lemma ho_app (T : Type) (a : pred T) (s : seq T) (x : T) :
  has a (rcons s x) = a x || has a s.
Proof. Time nano [@cats1; @has_cat; @has_seq1; @orbC]. Qed.

(* 4. Equations of definitions: [rot] (a definition), [size] and [addn]
   (fixpoints, by constructor: [size], [last], [addn]). *)
Lemma ho_rot0 (T : Type) (s : seq T) : rot 0 s = s.
Proof. Time nano [@drop0; @take0; @cats0]. Qed.

Lemma ho_size1 (T : Type) (x : T) : size [:: x] = 1.
Proof. Time nano. Qed.

Lemma ho_last1 (T : Type) (x z : T) : last x [:: z] = z.
Proof. Time nano. Qed.

Lemma ho_add1n (n : nat) : 1 + n = n.+1.
Proof. Time nano. Qed.

(* Monomorphisation: [cat_take_drop : forall (n0 : nat) (T : Type) (s :
   seq T), ..], the type parameter after a variable of its section. *)
Lemma ho_mono_late (T : Type) (n : nat) (s : seq T) (P : seq T -> Prop) :
  P s -> P (take n s ++ drop n s).
Proof. Time nano [@cat_take_drop]. Qed.

(* A variable of the context used applied ([f x]) and as an argument
   ([has f ..]): both written with prep_app. *)
Lemma ho_ctx_fun (f : nat -> bool) (x : nat) : f x -> has f [:: x].
Proof. Time nano [@has_seq1]. Qed.

Print Assumptions ho_app.
Print Assumptions ho_rot0.
Print Assumptions ho_andb_i.

(* 4. A function written as a lambda over a variable of the fact: [cardC]
   has [[predC A]], a lambda over A; it is lifted to [(fun A => ..) A]
   (prep/elpi/ho.elpi, part 7), a symbol applied to A. *)
From mathcomp Require Import choice fintype.
Lemma ho_lift (T : finType) (A : {pred T}) : #|A| <= #|T|.
Proof. nano [(@cardC T); leq_addr]. Qed.

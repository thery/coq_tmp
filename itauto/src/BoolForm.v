(* The boolean operators read as connectives: [&&], [||], [==>], [negb],
   [if then else], [true], [false] under [is_true], and the equalities
   on bool.  The reader (bool.elpi, called by [mitauto]) turns
   [is_true (a || ~~ b)] into [is_true a \/ ~ is_true b] and so on, down
   to the bool atoms, which the solver sees as decidable atoms (itauto
   reads the same operators as connectives of its formulas, Formula.v
   to_formula); the proof that the two statements are equivalent is
   built from the lemmas below.  No number is used: this layer does not
   depend on the representation of atoms and sets. *)

From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* ------------------------------------------------------------------ *)
(* The operators as connectives *)

(* [a && b] holds iff [a] and [b] hold. *)
Lemma itp_andb a b : a && b <-> a /\ b.
Proof. by split=> /andP. Qed.

(* [a || b] holds iff [a] or [b] holds. *)
Lemma itp_orb a b : a || b <-> a \/ b.
Proof. by split=> /orP. Qed.

(* [a ==> b] holds iff [a] implies [b]. *)
Lemma itp_implb a b : a ==> b <-> (a -> b).
Proof. by split=> /implyP. Qed.

(* [~~ a] holds iff [a] does not hold. *)
Lemma itp_negb a : ~~ a <-> ~ a.
Proof. by split=> /negP. Qed.

(* [if c then a else b] holds iff [a] holds when [c] does, and [c] or
   [b] holds (itauto, Formula.v to_formula, case ITE). *)
Lemma itp_ifb (c a b : bool) : (if c then a else b) <-> (c -> a) /\ (c \/ b).
Proof.
case: c; split.
- by move=> ->; split=> //; left.
- by case=> /(_ isT).
- by move=> ->; split=> //; right.
- by case=> _ [].
Qed.

(* [true] holds. *)
Lemma itp_true : true <-> True.
Proof. by []. Qed.

(* [false] does not hold. *)
Lemma itp_false : false <-> False.
Proof. by []. Qed.

(* [x = false] is [~ x]. *)
Lemma itp_eq_false x : x = false <-> ~ x.
Proof. by case: x; split=> // /(_ isT). Qed.

(* [x = y] on bool holds iff [x] and [y] are equivalent. *)
Lemma itp_eq_bool (x y : bool) : x = y <-> (x <-> y).
Proof. by split=> [->|[xy yx]] //; apply/idP/idP. Qed.

(* ------------------------------------------------------------------ *)
(* Equivalence under the connectives *)

(* Equivalent conjuncts give equivalent conjunctions. *)
Lemma itp_iff_and A A' B B' : A <-> A' -> B <-> B' -> A /\ B <-> A' /\ B'.
Proof. tauto. Qed.

(* Equivalent disjuncts give equivalent disjunctions. *)
Lemma itp_iff_or A A' B B' : A <-> A' -> B <-> B' -> A \/ B <-> A' \/ B'.
Proof. tauto. Qed.

(* Equivalent premises and conclusions give equivalent implications. *)
Lemma itp_iff_imp A A' B B' : A <-> A' -> B <-> B' -> (A -> B) <-> (A' -> B').
Proof. tauto. Qed.

(* Equivalent propositions have equivalent negations. *)
Lemma itp_iff_not A A' : A <-> A' -> ~ A <-> ~ A'.
Proof. tauto. Qed.

(* Equivalent sides give equivalent equivalences. *)
Lemma itp_iff_iff A A' B B' : A <-> A' -> B <-> B' -> (A <-> B) <-> (A' <-> B').
Proof. tauto. Qed.

(* Two equivalences in a row. *)
Lemma itp_iff_trans A B C : A <-> B -> B <-> C -> A <-> C.
Proof. tauto. Qed.

(* An equivalence used from left to right. *)
Lemma itp_iff_l A B : A <-> B -> A -> B.
Proof. by case. Qed.

(* An equivalence used from right to left. *)
Lemma itp_iff_r A B : A <-> B -> B -> A.
Proof. by case. Qed.

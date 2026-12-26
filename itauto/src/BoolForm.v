(* The boolean sub-language: [&&], [||], [==>], [negb], [if then else],
   [true], [false] and the equalities on bool.  The reader (bool.elpi)
   adds, for each operator met in the goal, the facts below as one
   hypothesis; the solver sees [is_true b] as a decidable atom, so these
   facts are all it needs to reason on the operators.  Each fact is
   proved here: Rocq checks the link between the operators and the
   atoms of the table.  No number is used: this layer does not depend on
   the representation of atoms and sets. *)

From elpi Require Import elpi.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* [a && b] holds iff [a] and [b] hold. *)
Lemma itp_andb a b : (a && b -> a) /\ (a && b -> b) /\ (a -> b -> a && b).
Proof. by split=> [/andP[]|]; [|split=> [/andP[]|-> ->]]. Qed.

(* [a || b] holds iff [a] or [b] holds. *)
Lemma itp_orb a b : (a || b -> a \/ b) /\ (a -> a || b) /\ (b -> a || b).
Proof. by split=> [/orP|]; [|split=> ->; rewrite ?orbT]. Qed.

(* [a ==> b] holds iff [a] implies [b]. *)
Lemma itp_implb a b : (a ==> b -> a -> b) /\ ((a -> b) -> a ==> b).
Proof. by split=> /implyP. Qed.

(* [~~ a] holds iff [a] does not hold. *)
Lemma itp_negb a : (~~ a -> ~ a) /\ (~ a -> ~~ a).
Proof. by split=> /negP. Qed.

(* [if c then a else b] is [a] when [c] holds, [b] otherwise. *)
Lemma itp_ifb (c a b : bool) :
  ((if c then a else b) -> c -> a) /\ ((if c then a else b) -> ~ c -> b) /\
  (c -> a -> if c then a else b) /\ (~ c -> b -> if c then a else b).
Proof. by case: c; do ?split=> //=. Qed.

(* [true] holds. *)
Lemma itp_true : is_true true.
Proof. by []. Qed.

(* [false] does not hold. *)
Lemma itp_false : ~ is_true false.
Proof. by []. Qed.

(* [x = true] is [x]. *)
Lemma itp_eq_true x : (x = true -> x) /\ (x -> x = true).
Proof. by []. Qed.

(* [x = false] is [~ x]. *)
Lemma itp_eq_false x : (x = false -> ~ x) /\ (~ x -> x = false).
Proof. by split=> [->|/negP/negbTE]. Qed.

(* [x = y] on bool holds iff [x] and [y] are equivalent. *)
Lemma itp_eq_bool (x y : bool) :
  (x = y -> x -> y) /\ (x = y -> y -> x) /\ ((x -> y) -> (y -> x) -> x = y).
Proof. by split=> [->|]; [|split=> [->|xy yx]]; last by apply/idP/idP. Qed.

From ItautoMC Extra Dependency "bool.elpi" as bool_elpi.

Elpi Tactic itp_bool.
Elpi Accumulate File bool_elpi.
Elpi Accumulate lp:{{

% The facts of the operators met in the goal and its hypotheses, added
% as one hypothesis.
solve (goal Ctx _ Ty _ _ as G) GL :-
  std.fold Ctx [] hyp-bool-props Acc,
  bool-props Ty Acc Bs,
  std.map-filter Bs bool-def Ps,
  if (Ps = []) (GL = [seal G])
     (conj-proofs Ps P D, refine {{ (fun _ : lp:D => _) lp:P }} G GL).

}}.

(* Literals and search results.  This file contains the literals [Pos i]
   and [Neg i] on node i (with their eqType instance, negation and node)
   and the result of a search.  Nodes are named by keys of any type K:
   numbers in the tactic, keys of a NUM instance in the solver (Num.v). *)

From HB Require Import structures.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* [Pos i]: node i holds; [Neg i]: node i does not hold.  In a clause,
   [Neg i] reads "i ->" and [Pos i] reads "i \/" (itauto's literal). *)
Variant lit (K : Type) := Pos of K | Neg of K.
Arguments Pos {K}.
Arguments Neg {K}.

Section Lit.

Variable K : Type.

(* The opposite literal. *)
Definition neg (l : lit K) := match l with Pos i => Neg i | Neg i => Pos i end.

(* The node of a literal. *)
Definition var (l : lit K) := match l with Pos i | Neg i => i end.

(* The literal on the node f i, of the same sign. *)
Definition lmap K' (f : K -> K') (l : lit K) :=
  match l with Pos i => Pos (f i) | Neg i => Neg (f i) end.

End Lit.

(* Two literals are equal when they have the same sign and node. *)
Definition eqlit (K : eqType) (l1 l2 : lit K) :=
  match l1, l2 with
  | Pos i, Pos j | Neg i, Neg j => i == j
  | _, _ => false
  end.

(* [eqlit] is the equality of literals. *)
Lemma eqlitP (K : eqType) : Equality.axiom (@eqlit K).
Proof.
case=> [i|i] [j|j] /=; try by constructor.
  by apply: (iffP eqP) => [->|[]].
by apply: (iffP eqP) => [->|[]].
Qed.

(* Literals on keys with an equality have an equality (direct, so that
   comparisons are cheap in the VM). *)
HB.instance Definition _ (K : eqType) := hasDecEq.Build (lit K) (@eqlitP K).

(* The result of a search: proved from the decision literals d
   ([Valid d]), stuck on a branch (the literals a theory may refute, see
   [leaf]), or out of fuel. *)
Variant result (K : Type) := Valid of seq (lit K) | Stuck of seq (lit K) | OutOfFuel.
Arguments OutOfFuel {K}.

(* The result with the nodes renamed by f. *)
Definition rmap K K' (f : K -> K') (r : result K) : result K' :=
  match r with
  | Valid d => Valid (map (lmap f) d)
  | Stuck d => Stuck (map (lmap f) d)
  | OutOfFuel => OutOfFuel
  end.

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

(* A literal is a sign and a node. *)
Definition lit_code (l : lit K) := match l with Pos i => (true, i) | Neg i => (false, i) end.
Definition lit_decode (c : bool * K) := let: (b, i) := c in if b then Pos i else Neg i.

(* The sign and the node give back the literal. *)
Lemma lit_codeK : cancel lit_code lit_decode.
Proof. by case. Qed.

End Lit.

(* Literals on keys with an equality have an equality. *)
HB.instance Definition _ (K : eqType) := Equality.copy (lit K) (can_type (@lit_codeK K)).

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

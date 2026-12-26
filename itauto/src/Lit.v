(* Literals and search results. *)

From HB Require Import structures.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* [Pos i]: node i holds; [Neg i]: node i does not hold.  In a clause,
   [Neg i] reads "i ->" and [Pos i] reads "i \/" (itauto's literal). *)
Variant lit := Pos of nat | Neg of nat.

Definition lit_code l := match l with Pos i => (true, i) | Neg i => (false, i) end.
Definition lit_decode c := let: (b, i) := c in if b then Pos i else Neg i.
Lemma lit_codeK : cancel lit_code lit_decode. Proof. by case. Qed.
HB.instance Definition _ := Countable.copy lit (can_type lit_codeK).

Definition neg l := match l with Pos i => Neg i | Neg i => Pos i end.
Definition var l := match l with Pos i | Neg i => i end.

(* The result of a search: proved from the decision literals d
   ([Valid d]), stuck on a branch (the literals a theory may refute, see
   [leaf]), or out of fuel. *)
Variant result := Valid of seq lit | Stuck of seq lit | OutOfFuel.

(* A search result that is stuck is not a proof. *)
Lemma Stuck_Valid (l d : seq lit) : Stuck l <> Valid d. Proof. by []. Qed.

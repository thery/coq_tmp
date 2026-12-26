(* Numbers and finite maps for the solver: an interface with its
   specification, and the instance on [nat] keys and binary tries
   (Trie.v).  The machine-integer instance is in NumInt.v.  The solver
   uses only the operations below and, in its proofs, only their
   specification, so that the instances can be swapped.

   The formulas are tables indexed by [nat] (Form.v); the solver turns
   the indices into keys once, with [key_of], after checking with
   [small] that the table is small enough for the conversion to be
   exact. *)

From mathcomp Require Import boot.
From ItautoMC Require Import Trie.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Module Type NUM.

(* Keys, with a decidable equality. *)
Parameter key : eqType.

(* From numbers to keys and back; [small n]: the keys up to n are exact. *)
Parameter key_of : nat -> key.
Parameter nat_of : key -> nat.
Parameter small : nat -> bool.

(* Every key comes from its number. *)
Axiom nat_ofK : cancel nat_of key_of.

(* A small number is the number of its key. *)
Axiom key_ofK : forall n, small n -> nat_of (key_of n) = n.

(* Below a small number, numbers are small. *)
Axiom small_leq : forall m n, m <= n -> small n -> small m.

(* Finite maps from keys. *)
Parameter map : Type -> Type.
Parameter empty : forall A, map A.
Parameter find : forall A, key -> map A -> option A.
Parameter upd : forall A, key -> option A -> map A -> map A.
Parameter union : forall A, map A -> map A -> map A.
Parameter is_empty : forall A, map A -> bool.

(* The empty map holds nothing. *)
Axiom find_empty : forall A k, find k (empty A) = None.

(* Updating key k' changes the value at k' only. *)
Axiom find_upd : forall A k k' (o : option A) m,
  find k (upd k' o m) = if k == k' then o else find k m.

(* The union looks in the first map, then in the second. *)
Axiom find_union : forall A k (m1 m2 : map A),
  find k (union m1 m2) = if find k m1 is Some v then Some v else find k m2.

(* A map that tests empty holds nothing. *)
Axiom is_emptyP : forall A (m : map A), is_empty m -> forall k, find k m = None.

End NUM.

(* The instance on [nat]: keys are the numbers themselves, so comparing
   two keys takes time linear in the keys. *)
Module NatNum <: NUM.

Definition key : eqType := nat.
Definition key_of (n : nat) : key := n.
Definition nat_of (k : key) : nat := k.
Definition small (n : nat) := true.

(* Every key comes from its number. *)
Lemma nat_ofK : cancel nat_of key_of.
Proof. by []. Qed.

(* A small number is the number of its key. *)
Lemma key_ofK n : small n -> nat_of (key_of n) = n.
Proof. by []. Qed.

(* Below a small number, numbers are small. *)
Lemma small_leq m n : m <= n -> small n -> small m.
Proof. by []. Qed.

Definition map := trie.
Definition empty A : map A := TLeaf A.
Definition find A (k : key) (m : map A) := tfind k m.
(* [tupd] needs a bound on the depth: key k itself bounds it, as k < 2 ^ k. *)
Definition upd A (k : key) (o : option A) (m : map A) := tupd k k o m.
Definition union A (m1 m2 : map A) := tunion m1 m2.
Definition is_empty A (m : map A) := tempty m.

(* The empty map holds nothing. *)
Lemma find_empty A k : find k (empty A) = None.
Proof. by []. Qed.

(* Updating key k' changes the value at k' only. *)
Lemma find_upd A k k' (o : option A) m :
  find k (upd k' o m) = if k == k' then o else find k m.
Proof. by apply: tfind_upd; rewrite ltn_expl. Qed.

(* The union looks in the first map, then in the second. *)
Lemma find_union A k (m1 m2 : map A) :
  find k (union m1 m2) = if find k m1 is Some v then Some v else find k m2.
Proof. exact: tfind_union. Qed.

(* A map that tests empty holds nothing. *)
Lemma is_emptyP A (m : map A) : is_empty m -> forall k, find k m = None.
Proof. exact: tfind_empty. Qed.

End NatNum.

(* The instance of NUM (Num.v) on the primitive 63-bit integers: keys are
   machine integers, compared in one step; maps are the binary tries of
   Trie.v walked with [lsr] and [is_even].  Every operation is specified
   by its counterpart on [nat] through [to_nat], so the lemmas of Trie.v
   are reused as they are.  This file brings the axioms of the primitive
   integers (Uint63Axioms), as itauto does. *)

From Stdlib Require Import ZArith Uint63.
From HB Require Import structures.
From mathcomp Require Import boot.
From ItautoMC Require Import Trie Num.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* ------------------------------------------------------------------ *)
(* The arithmetic of Stdlib in mathcomp terms *)

(* [Nat.pow] is [expn]. *)
Lemma Nat_powE m n : Nat.pow m n = m ^ n.
Proof. by elim: n => //= n ->; rewrite expnS. Qed.

(* [Nat.div] is [divn]. *)
Lemma Nat_divE m n : Nat.div m n = m %/ n.
Proof.
case: n => // n; apply/esym/(Nat.div_unique _ _ _ (m %% n.+1)).
  by apply/ltP; rewrite ltn_mod.
by rewrite multE plusE mulnC -divn_eq.
Qed.

(* [Nat.modulo] is [modn]. *)
Lemma Nat_modE m n : Nat.modulo m n = m %% n.
Proof.
case: n => // n; apply/esym/(Nat.mod_unique _ _ (m %/ n.+1)).
  by apply/ltP; rewrite ltn_mod.
by rewrite multE plusE mulnC -divn_eq.
Qed.

(* ------------------------------------------------------------------ *)
(* Machine integers seen through [to_nat] *)

(* Equality of machine integers is decidable by [eqb]. *)
Lemma int_eqP : Equality.axiom Uint63.eqb.
Proof. by move=> x y; apply: (iffP idP) => /eqb_spec. Qed.

HB.instance Definition _ := hasDecEq.Build int int_eqP.

(* [eqb] is the equality of the eqType. *)
Lemma eqbE (i j : int) : (i =? j)%uint63 = (i == j).
Proof. by []. Qed.

(* The integer value of a machine integer is its number. *)
Lemma to_ZE k : to_Z k = Z.of_nat (to_nat k).
Proof. by rewrite Z2Nat.id //; case: (to_Z_bounded k). Qed.

(* Every machine integer is the integer of its number. *)
Lemma to_natK : cancel (fun k => to_nat k) (fun n => of_nat n).
Proof. by move=> k; rewrite -to_ZE of_to_Z. Qed.

(* Two machine integers with the same number are equal. *)
Lemma to_nat_inj : injective (fun k => to_nat k).
Proof. exact: can_inj to_natK. Qed.

(* The number of a machine integer is below 2 ^ 63. *)
Lemma to_nat_lt k : to_nat k < 2 ^ 63.
Proof.
rewrite -Nat_powE; apply/ltP/Nat2Z.inj_lt; rewrite Nat2Z.inj_pow -to_ZE.
by case: (to_Z_bounded k).
Qed.

(* A number below 2 ^ 63 is the number of its machine integer. *)
Lemma of_natK n : n < 2 ^ 63 -> to_nat (of_nat n) = n.
Proof.
rewrite -Nat_powE => /ltP/Nat2Z.inj_lt; rewrite Nat2Z.inj_pow => lt_n.
by rewrite of_Z_spec Z.mod_small ?Nat2Z.id //; split; [exact: Zle_0_nat | exact: lt_n].
Qed.

(* A machine integer is zero iff its number is. *)
Lemma eqb0E k : (k =? 0)%uint63 = (to_nat k == 0).
Proof. by rewrite eqbE -(inj_eq to_nat_inj). Qed.

(* Shifting a machine integer right by p divides its number by 2 ^ p. *)
Lemma to_nat_lsr k p : to_nat (k >> p) = to_nat k %/ 2 ^ to_nat p.
Proof.
apply: Nat2Z.inj; rewrite -Nat_powE -Nat_divE Nat2Z.inj_div Nat2Z.inj_pow -!to_ZE.
exact: lsr_spec.
Qed.

(* Shifting a machine integer right by one halves its number. *)
Lemma to_nat_lsr1 k : to_nat (k >> 1) = (to_nat k)./2.
Proof. by rewrite to_nat_lsr divn2. Qed.

(* A machine integer is even iff its number is. *)
Lemma is_evenE k : is_even k = ~~ odd (to_nat k).
Proof.
have := is_even_spec k.
rewrite to_ZE -[2%Z]/(Z.of_nat 2) -Nat2Z.inj_mod Nat_modE modn2 Nat2Z.id.
by case: is_even; case: odd.
Qed.

(* ------------------------------------------------------------------ *)
(* Tries walked with machine integers *)

Section IntTrie.

Variable A : Type.

(* The value at key k ([tfind] on the number of k). *)
Fixpoint ifind (k : int) (t : trie A) : option A :=
  if t is TNode v l r then
    if (k =? 0)%uint63 then v else ifind (k >> 1) (if is_even k then l else r)
  else None.

(* The trie t with o at key k ([tupd] on the number of k). *)
Fixpoint iupd (f : nat) (k : int) (o : option A) (t : trie A) : trie A :=
  if (k =? 0)%uint63 then TNode o (tleft t) (tright t) else
  if f is f'.+1 then
    if is_even k then TNode (tval t) (iupd f' (k >> 1) o (tleft t)) (tright t)
    else TNode (tval t) (tleft t) (iupd f' (k >> 1) o (tright t))
  else t.

(* [ifind] is [tfind] on the number of the key. *)
Lemma ifindE k t : ifind k t = tfind (to_nat k) t.
Proof.
elim: t k => [//|v l IHl r IHr] k; rewrite [ifind _ _]/= eqb0E is_evenE.
rewrite (fun_if (ifind _)) IHl IHr to_nat_lsr1.
by case: (to_nat k) => //= n; case: odd.
Qed.

(* [iupd] is [tupd] on the number of the key. *)
Lemma iupdE f k o t : iupd f k o t = tupd f (to_nat k) o t.
Proof.
elim: f k t => [|f IH] k t; rewrite [iupd _ _ _ _]/= eqb0E; first by case: (to_nat k).
rewrite is_evenE !IH to_nat_lsr1.
by case: (to_nat k) => //= n; case: odd.
Qed.

End IntTrie.

(* ------------------------------------------------------------------ *)
(* The instance *)

Module IntNum <: NUM.

Definition key : eqType := int.
Definition key_of (n : nat) : key := of_nat n.
Definition nat_of (k : key) : nat := to_nat k.

(* n < 2 ^ 63, tested by halving 63 times, without computing 2 ^ 63. *)
Definition small (n : nat) := iter 63 half n == 0.

(* Halving i times divides by 2 ^ i. *)
Lemma iter_half i n : iter i half n = n %/ 2 ^ i.
Proof.
elim: i => [|i IH]; first by rewrite divn1.
by rewrite iterS IH -divn2 -divnMA expnS mulnC.
Qed.

(* A number is small iff it is below 2 ^ 63. *)
Lemma smallE n : small n = (n < 2 ^ 63).
Proof. by rewrite /small iter_half -leqn0 leqNgt divn_gt0 ?expn_gt0 // -ltnNge. Qed.

(* Every key comes from its number. *)
Lemma nat_ofK : cancel nat_of key_of.
Proof. exact: to_natK. Qed.

(* A small number is the number of its key. *)
Lemma key_ofK n : small n -> nat_of (key_of n) = n.
Proof. by rewrite smallE; apply: of_natK. Qed.

(* Below a small number, numbers are small. *)
Lemma small_leq m n : m <= n -> small n -> small m.
Proof. by rewrite !smallE; apply: leq_ltn_trans. Qed.

Definition map := trie.
Definition empty A : map A := TLeaf A.
Definition find A (k : key) (m : map A) := ifind k m.
Definition upd A (k : key) (o : option A) (m : map A) := iupd 63 k o m.
Definition union A (m1 m2 : map A) := tunion m1 m2.
Definition is_empty A (m : map A) := tempty m.

(* The empty map holds nothing. *)
Lemma find_empty A k : find k (empty A) = None.
Proof. by []. Qed.

(* Updating key k' changes the value at k' only. *)
Lemma find_upd A k k' (o : option A) m :
  find k (upd k' o m) = if k == k' then o else find k m.
Proof.
rewrite /find /upd !ifindE iupdE tfind_upd ?to_nat_lt //.
by rewrite (inj_eq to_nat_inj).
Qed.

(* The union looks in the first map, then in the second. *)
Lemma find_union A k (m1 m2 : map A) :
  find k (union m1 m2) = if find k m1 is Some v then Some v else find k m2.
Proof. by rewrite /find !ifindE tfind_union. Qed.

(* A map that tests empty holds nothing. *)
Lemma is_emptyP A (m : map A) : is_empty m -> forall k, find k m = None.
Proof. by move=> em k; rewrite /find ifindE tfind_empty. Qed.

End IntNum.

(* Binary tries on the bits of a natural number, least significant bit
   first: the value of key 0 sits at the root, key n > 0 is looked up in
   the right subtrie when n is odd, in the left one otherwise, with key
   n./2.  The machine-integer keys (NumInt.v) walk the same tries with
   [lsr] and [land]; the lemmas here are their specification. *)

From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* Two numbers of the same parity are equal iff their halves are. *)
Lemma half_eq a b : odd a = odd b -> (a./2 == b./2) = (a == b).
Proof.
move=> oab; apply/eqP/eqP => [hab|-> //].
by rewrite -[a]odd_double_half -[b]odd_double_half oab hab.
Qed.

Section Trie.

Variable A : Type.

Inductive trie := TLeaf | TNode of option A & trie & trie.

(* The root value and the two subtries (a leaf has none). *)
Definition tval t := if t is TNode v _ _ then v else None.
Definition tleft t := if t is TNode _ l _ then l else TLeaf.
Definition tright t := if t is TNode _ _ r then r else TLeaf.

(* The subtrie of the keys of parity b. *)
Definition tchild (b : bool) t := if b then tright t else tleft t.

(* The value at key n. *)
Fixpoint tfind (n : nat) (t : trie) : option A :=
  if t is TNode v l r then
    if n is 0 then v else tfind n./2 (if odd n then r else l)
  else None.

(* The trie t with o at key n, for n < 2 ^ f. *)
Fixpoint tupd (f n : nat) (o : option A) (t : trie) : trie :=
  if n is 0 then TNode o (tleft t) (tright t) else
  if f is f'.+1 then
    if odd n then TNode (tval t) (tleft t) (tupd f' n./2 o (tright t))
    else TNode (tval t) (tupd f' n./2 o (tleft t)) (tright t)
  else t.

(* The union of two tries, the first one first. *)
Fixpoint tunion (t1 t2 : trie) : trie :=
  match t1, t2 with
  | TLeaf, _ => t2
  | _, TLeaf => t1
  | TNode v1 l1 r1, TNode v2 l2 r2 =>
    TNode (if v1 is Some _ then v1 else v2) (tunion l1 l2) (tunion r1 r2)
  end.

(* The trie holds no value. *)
Fixpoint tempty (t : trie) : bool :=
  if t is TNode v l r then (if v is None then true else false) && tempty l && tempty r
  else true.

(* Looking up a key n > 0 is looking up n./2 in the subtrie of its parity. *)
Lemma tfindS n t : tfind n.+1 t = tfind n.+1./2 (tchild (odd n.+1) t).
Proof. by case: t => [|v l r] /=; case: (odd n). Qed.

(* The empty trie holds nothing. *)
Lemma tfind_leaf n : tfind n TLeaf = None.
Proof. by []. Qed.

(* Updating key 0 changes the value at the root only. *)
Lemma tfind_upd0 f m o t : tfind m (tupd f 0 o t) = if m == 0 then o else tfind m t.
Proof.
by case: f => [|f]; case: t => [|v l r]; case: m => //= m; case: ifP.
Qed.

(* Updating key n changes the value at n only. *)
Lemma tfind_upd f m n o t : n < 2 ^ f ->
  tfind m (tupd f n o t) = if m == n then o else tfind m t.
Proof.
elim: f m n t => [|f IH] m [|n] t; rewrite ?tfind_upd0 //.
rewrite expnS mul2n -ltn_half_double => lt_n.
case: m => [|m]; first by rewrite /=; case: ifP; case: t.
rewrite !tfindS eqSS /=.
have [omn|omn] := eqVneq (odd m) (odd n).
  have half_mn : (uphalf m == uphalf n) = (m == n).
    by rewrite -[m == n]eqSS -(half_eq (_ : odd m.+1 = odd n.+1)) //= omn.
  by rewrite -half_mn omn; case: (odd n) => /=; rewrite IH.
have mn : m != n by apply: contraNneq omn => ->.
by rewrite (negPf mn); move: omn; case: (odd n); case: (odd m).
Qed.

(* The union looks in the first trie, then in the second. *)
Lemma tfind_union m t1 t2 :
  tfind m (tunion t1 t2) = if tfind m t1 is Some v then Some v else tfind m t2.
Proof.
elim: t1 m t2 => [|v1 l1 IHl r1 IHr] m [|v2 l2 r2] //=.
  by case: m => [|m]; [case: v1 | case: tfind].
case: m => [|m]; first by case: v1.
by case: (odd m.+1); [apply: IHr | apply: IHl].
Qed.

(* An empty trie holds no value. *)
Lemma tfind_empty t : tempty t -> forall m, tfind m t = None.
Proof.
elim: t => [//|[v|] l IHl r IHr] //= /andP[el er] [|m] //.
by case: (odd m.+1); [apply: IHr | apply: IHl].
Qed.

End Trie.

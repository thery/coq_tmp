(* Formulas as a table.  This file contains the nodes of a table (node i
   may only point to nodes j < i), the n-ary connectives [ands], [ors],
   [imps] and their reflection lemmas, the meaning [sem] of a table
   computed node by node, and the decidability flags [decs] of its nodes.
   Besson's itauto uses hash-consed trees instead (theories/Formula.v
   HCons, LForm). *)

From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* A node: False, a Prop atom, a bool atom, an n-ary and, or, implication. *)
Inductive node :=
  | NFF
  | NAt of nat
  | NB of nat
  | NAnd of seq nat
  | NOr of seq nat
  | NImp of seq nat & nat.

(* The nodes a node points to. *)
Definition children (n : node) : seq nat :=
  match n with
  | NAnd l | NOr l => l
  | NImp l r => rcons l r
  | _ => [::]
  end.

(* The children of an implication are its conclusion and its premises. *)
Lemma mem_children_imp l r j : (j \in children (NImp l r)) = (j == r) || (j \in l).
Proof. by rewrite /= mem_rcons inE. Qed.

(* ------------------------------------------------------------------ *)
(* Bounded quantifiers over a list *)

Section BoundedQuantifiers.

Variables (I : eqType) (P : I -> Prop).

(* [P] holds on all of [i :: l] iff it holds on [i] and on all of [l]. *)
Lemma all_in_cons i l :
  (forall k, k \in i :: l -> P k) <-> P i /\ (forall k, k \in l -> P k).
Proof.
split=> [H|[Pi H] k]; last by rewrite inE => /predU1P[->|/H].
by split=> [|k kl]; apply: H; rewrite inE ?eqxx ?kl ?orbT.
Qed.

(* [P] holds on some of [i :: l] iff it holds on [i] or on some of [l]. *)
Lemma ex_in_cons i l :
  (exists2 k, k \in i :: l & P k) <-> P i \/ exists2 k, k \in l & P k.
Proof.
split=> [[k]|[Pi|[k kl Pk]]]; last by exists k; rewrite // inE kl orbT.
  by rewrite inE => /predU1P[-> Pi|kl Pk]; [left | right; exists k].
by exists i; rewrite ?mem_head.
Qed.

End BoundedQuantifiers.

(* ------------------------------------------------------------------ *)
(* n-ary connectives *)

(* n-ary connectives, written so that [ands [:: A; B; C]] is
   [A /\ (B /\ C)] and [imps [:: A; B] C] is [A -> B -> C]. *)
Fixpoint ands (l : seq Prop) : Prop :=
  if l is P :: l' then (if l' is [::] then P else P /\ ands l') else True.

Fixpoint ors (l : seq Prop) : Prop :=
  if l is P :: l' then (if l' is [::] then P else P \/ ors l') else False.

Fixpoint imps (l : seq Prop) (R : Prop) : Prop :=
  if l is P :: l' then P -> imps l' R else R.

(* [ands (P :: l)] is [P /\ ands l], also when [l] is empty. *)
Lemma ands_cons P l : ands (P :: l) <-> P /\ ands l.
Proof. by case: l => [|Q l] //=; split=> // [[]]. Qed.

(* [ors (P :: l)] is [P \/ ors l], also when [l] is empty. *)
Lemma ors_cons P l : ors (P :: l) <-> P \/ ors l.
Proof. by case: l => [|Q l] //=; split; [left | case]. Qed.

Section Connectives.

Variables (I : eqType) (p : I -> Prop).

(* [ands] holds iff each element holds. *)
Lemma andsP l : ands (map p l) <-> forall i, i \in l -> p i.
Proof.
elim: l => [|i l IH] /=; first by [].
apply: iff_trans (ands_cons _ _) (iff_trans _ (iff_sym (all_in_cons _ _ _))).
exact: and_iff_compat_l.
Qed.

(* [ors] holds iff some element holds. *)
Lemma orsP l : ors (map p l) <-> exists2 i, i \in l & p i.
Proof.
elim: l => [|i l IH] /=; first by split=> // [[]].
apply: iff_trans (ors_cons _ _) (iff_trans _ (iff_sym (ex_in_cons _ _ _))).
exact: or_iff_compat_l.
Qed.

(* [imps] holds iff all the premises give the conclusion. *)
Lemma impsP l R : imps (map p l) R <-> ((forall i, i \in l -> p i) -> R).
Proof.
elim: l => [|i l IH] /=; first by split=> [r _|]; last apply.
split=> [H /all_in_cons[/H /IH]|H pi]; first exact.
by apply/IH => pl; apply/H/all_in_cons.
Qed.

End Connectives.

(* ------------------------------------------------------------------ *)
(* Tables *)

(* A function computed node by node: entry i from the entries before it. *)
Definition tfold T (d : T) (f : (nat -> T) -> node -> T) (t : seq node) :=
  foldl (fun xs n => rcons xs (f (nth d xs) n)) [::] t.

(* A table is well formed when each node points only to earlier nodes. *)
Definition wf (t : seq node) : bool :=
  all (fun i => all (fun j => j < i) (children (nth NFF t i))) (iota 0 (size t)).

(* In a well-formed table, the children of node i are below i. *)
Lemma wf_children t i j : wf t -> i < size t -> j \in children (nth NFF t i) -> j < i.
Proof.
move=> /allP/(_ i) wft lti; have /allP : all (fun j => j < i) (children (nth NFF t i)).
  by apply: wft; rewrite mem_iota add0n lti.
exact.
Qed.

Section TFold.

Variables (T : Type) (d : T) (f : (nat -> T) -> node -> T).

(* [f] reads its function only at the children of the node. *)
Hypothesis f_ext : forall p q n,
  (forall j, j \in children n -> p j = q j) -> f p n = f q n.

(* Adding a node at the end adds one entry. *)
Lemma tfold_rcons t n : tfold d f (rcons t n) = rcons (tfold d f t) (f (nth d (tfold d f t)) n).
Proof. by rewrite /tfold -cats1 foldl_cat. Qed.

(* There is one entry per node. *)
Lemma size_tfold t : size (tfold d f t) = size t.
Proof. by elim/last_ind: t => [//|t n IH]; rewrite tfold_rcons !size_rcons IH. Qed.

(* The entries of a prefix are those of the whole table. *)
Lemma nth_tfold_cat t1 t2 i : i < size t1 ->
  nth d (tfold d f (t1 ++ t2)) i = nth d (tfold d f t1) i.
Proof.
move=> lti; elim/last_ind: t2 => [|t2 n IH]; first by rewrite cats0.
by rewrite -rcons_cat tfold_rcons nth_rcons size_tfold size_cat ltn_addr // IH.
Qed.

(* In a well-formed table, entry i is [f] of node i, read on the whole table. *)
Lemma nth_tfold t i : wf t ->
  nth d (tfold d f t) i = if i < size t then f (nth d (tfold d f t)) (nth NFF t i) else d.
Proof.
move=> wft; case: ltnP => [lti|lei]; last by rewrite nth_default ?size_tfold.
rewrite -[t in LHS](cat_take_drop i.+1) nth_tfold_cat ?size_takel //.
rewrite (take_nth NFF) // tfold_rcons nth_rcons size_tfold size_takel ?ltnn ?eqxx 1?ltnW //.
apply: f_ext => j /(wf_children wft lti) ltji.
by rewrite -[t in RHS](cat_take_drop i) nth_tfold_cat // size_takel // ltnW.
Qed.

End TFold.

(* ------------------------------------------------------------------ *)
(* Meaning *)

Section Sem.

Variables (env : seq Prop) (benv : seq bool).

(* The meaning of a node, given the meanings [p] of the other nodes. *)
Definition sem_node (p : nat -> Prop) (n : node) : Prop :=
  match n with
  | NFF => False
  | NAt a => nth True env a
  | NB a => nth false benv a
  | NAnd l => ands (map p l)
  | NOr l => ors (map p l)
  | NImp l r => imps (map p l) (p r)
  end.

(* The meanings of all the nodes of a table. *)
Definition sem (t : seq node) : seq Prop := tfold False sem_node t.

(* [sem_node] reads [p] only at the children. *)
Lemma sem_node_ext p q n :
  (forall j, j \in children n -> p j = q j) -> sem_node p n = sem_node q n.
Proof.
case: n => //= [l|l|l r] pq.
- by congr ands; apply/eq_in_map.
- by congr ors; apply/eq_in_map.
rewrite pq ?mem_children_imp ?eqxx //; congr imps; apply/eq_in_map => j jl.
by apply: pq; rewrite mem_children_imp jl orbT.
Qed.

(* The meaning of node i of a well-formed table is [sem_node] of its entry
   (False outside the table). *)
Lemma sem_agree t i : wf t ->
  nth False (sem t) i = sem_node (nth False (sem t)) (nth NFF t i).
Proof.
move=> wft; rewrite /sem (nth_tfold False (@sem_node_ext) i wft) -/(sem t).
by case: ltnP => // le; rewrite nth_default.
Qed.

End Sem.

(* ------------------------------------------------------------------ *)
(* Decidable nodes *)

(* A node is decidable when its atoms are bool atoms (or it has no atom). *)
Definition dec_node (ds : nat -> bool) (n : node) : bool :=
  match n with
  | NFF | NB _ => true
  | NAt _ => false
  | NAnd l | NOr l => all ds l
  | NImp l r => all ds l && ds r
  end.

(* The decidability flags of all the nodes of a table. *)
Definition decs (t : seq node) : seq bool := tfold false dec_node t.

(* [dec_node] reads its flags only at the children. *)
Lemma dec_node_ext p q n :
  (forall j, j \in children n -> p j = q j) -> dec_node p n = dec_node q n.
Proof.
case: n => //= [l|l|l r] pq; try exact: eq_in_all.
rewrite pq ?mem_children_imp ?eqxx //; congr andb; apply/eq_in_all => j jl.
by apply: pq; rewrite mem_children_imp jl orbT.
Qed.

(* Excluded middle for a proposition. *)
Definition decidable (P : Prop) := P \/ ~ P.

Section Decidable.

Variables (I : eqType) (p : I -> Prop).

(* "For all i in l, p i" is decidable when each [p i] is. *)
Lemma dec_all (l : seq I) :
  (forall i, i \in l -> decidable (p i)) -> decidable (forall i, i \in l -> p i).
Proof.
elim: l => [|i l IH] dil; first by left.
case/all_in_cons: dil => dpi /IH dpl.
have [pi|npi] := dpi; last by right=> /all_in_cons[].
have [pl|npl] := dpl; first by left; apply/all_in_cons.
by right=> /all_in_cons[].
Qed.

(* "For some i in l, p i" is decidable when each [p i] is. *)
Lemma dec_ex (l : seq I) :
  (forall i, i \in l -> decidable (p i)) -> decidable (exists2 i, i \in l & p i).
Proof.
elim: l => [|i l IH] dil; first by right=> -[].
case/all_in_cons: dil => dpi /IH dpl.
have [pi|npi] := dpi; first by left; apply/ex_in_cons; left.
have [pl|npl] := dpl; first by left; apply/ex_in_cons; right.
by right=> /ex_in_cons[].
Qed.

End Decidable.

(* In a well-formed table, a node flagged decidable has a decidable meaning. *)
Lemma decsP env benv t i : wf t ->
  nth false (decs t) i -> decidable (nth False (sem env benv t) i).
Proof.
move=> wft; set p := nth False _; elim/ltn_ind: i => i IH.
rewrite /decs (nth_tfold false (@dec_node_ext) i wft) -/(decs t).
case: ltnP => // lti; rewrite /p sem_agree // -/p.
have dch j : j \in children (nth NFF t i) -> nth false (decs t) j -> decidable (p j).
  by move=> /(wf_children wft lti); apply: IH.
case: (nth NFF t i) dch => /= [_|a _|a _|l|l|l r] dch //.
- by right.
- by case: (nth false benv a); [left | right].
- move=> /allP dl; have [pl|npl] := dec_all (fun j jl => dch j jl (dl j jl)).
    by left; apply/andsP.
  by right=> /andsP.
- move=> /allP dl; have [pl|npl] := dec_ex (fun j jl => dch j jl (dl j jl)).
    by left; apply/orsP.
  by right=> /orsP.
case/andP => /allP dl dr.
have dpl j : j \in l -> decidable (p j).
  by move=> jl; apply: dch (dl j jl); rewrite mem_children_imp jl orbT.
have rr : r \in children (NImp l r) by rewrite mem_children_imp eqxx.
have [pr|npr] := dch r rr dr; first by left; apply/impsP.
have [pl|npl] := dec_all dpl; last by left; apply/impsP.
by right=> /impsP /(_ pl).
Qed.

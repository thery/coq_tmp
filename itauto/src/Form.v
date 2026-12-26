(* Formulas as a table: node i may only point to nodes j < i.  The
   meaning of a table is computed node by node (Besson's itauto uses
   hash-consed trees instead, theories/Formula.v HCons, LForm). *)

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

(* n-ary connectives, written so that [ands [:: A; B; C]] is
   [A /\ (B /\ C)] and [imps [:: A; B] C] is [A -> B -> C]. *)
Fixpoint ands (l : seq Prop) : Prop :=
  if l is P :: l' then (if l' is [::] then P else P /\ ands l') else True.

Fixpoint ors (l : seq Prop) : Prop :=
  if l is P :: l' then (if l' is [::] then P else P \/ ors l') else False.

Fixpoint imps (l : seq Prop) (R : Prop) : Prop :=
  if l is P :: l' then P -> imps l' R else R.

(* Unfolding [ands] and [ors] at a head element. *)
Lemma ands_cons P l : ands (P :: l) <-> P /\ ands l.
Proof. by case: l => [|Q l] //=; split=> // [[]]. Qed.

Lemma ors_cons P l : ors (P :: l) <-> P \/ ors l.
Proof. by case: l => [|Q l] //=; split; [left | case]. Qed.

(* [ands] holds iff each element holds. *)
Lemma andsP (I : eqType) (p : I -> Prop) (l : seq I) :
  ands (map p l) <-> forall i, i \in l -> p i.
Proof.
elim: l => [|i l IH] /=; first by split.
apply: iff_trans (ands_cons _ _) _; split=> [[pi /IH H] k|H].
  by rewrite inE => /orP[/eqP->//|]; apply: H.
by split=> [|]; [apply: H; rewrite mem_head | apply/IH => k kl; apply: H; rewrite inE kl orbT].
Qed.

(* [ors] holds iff some element holds. *)
Lemma orsP (I : eqType) (p : I -> Prop) (l : seq I) :
  ors (map p l) <-> exists2 i, i \in l & p i.
Proof.
elim: l => [|i l IH] /=; first by split=> // [[]].
apply: iff_trans (ors_cons _ _) _; split=> [[pi|/IH[k kl pk]]|[k]].
- by exists i; rewrite ?mem_head.
- by exists k; rewrite // inE kl orbT.
by rewrite inE => /orP[/eqP-> pi|kl pk]; [left|right; apply/IH; exists k].
Qed.

(* [imps] holds iff all the premises give the conclusion. *)
Lemma impsP (I : eqType) (p : I -> Prop) (l : seq I) R :
  imps (map p l) R <-> ((forall i, i \in l -> p i) -> R).
Proof.
elim: l => [|i l IH] /=; first by split=> [r _|H]; [|apply: H].
split=> [H H1|H pi].
  have /IH := H (H1 i (mem_head _ _)); apply=> k kl; apply: H1; by rewrite inE kl orbT.
apply/IH => H1; apply: H => k; rewrite inE => /orP[/eqP->//|]; exact: H1.
Qed.

(* ------------------------------------------------------------------ *)
(* Tables *)

(* A function computed node by node: entry i from the entries before it. *)
Definition tfold T (d : T) (f : (nat -> T) -> node -> T) (t : seq node) :=
  foldl (fun xs n => rcons xs (f (nth d xs) n)) [::] t.

(* A table is well formed when each node points only to earlier nodes. *)
Definition wf (t : seq node) : bool :=
  all (fun i => all (fun j => j < i) (children (nth NFF t i))) (iota 0 (size t)).

Section TFold.

Variables (T : Type) (d : T) (f : (nat -> T) -> node -> T).

(* [f] reads its function only at the children of the node. *)
Hypothesis f_ext : forall p q n,
  (forall j, j \in children n -> p j = q j) -> f p n = f q n.

(* Adding a node at the end adds one entry. *)
Lemma tfold_rcons t n : tfold d f (rcons t n) = rcons (tfold d f t) (f (nth d (tfold d f t)) n).
Proof. by rewrite /tfold -cats1 foldl_cat. Qed.

(* One entry per node. *)
Lemma size_tfold t : size (tfold d f t) = size t.
Proof.
by elim/last_ind: t => [//|t n IH]; rewrite tfold_rcons !size_rcons IH.
Qed.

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
move=> /allP wft; case: ltnP => [lti|lei]; last by rewrite nth_default ?size_tfold.
have := wft i; rewrite mem_iota add0n lti => /(_ isT) /allP chi.
rewrite -[t in LHS](cat_take_drop i.+1) nth_tfold_cat ?size_takel //.
rewrite (take_nth NFF) // tfold_rcons nth_rcons size_tfold size_takel ?ltnn ?eqxx 1?ltnW //.
apply: f_ext => j /chi ltji.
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
case: n => //= [l|l|l r] H; try by congr ands; apply/eq_in_map.
  by congr ors; apply/eq_in_map.
rewrite H ?mem_rcons ?mem_head //; congr imps; apply/eq_in_map => j jl.
by apply: H; rewrite mem_rcons inE jl orbT.
Qed.

(* The meaning of node i in a well-formed table (False outside). *)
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
case: n => //= [l|l|l r] H; try by apply/eq_in_all.
rewrite H ?mem_rcons ?mem_head //; congr andb; apply/eq_in_all => j jl.
by apply: H; rewrite mem_rcons inE jl orbT.
Qed.

(* Excluded middle for a proposition. *)
Definition decidable (P : Prop) := P \/ ~ P.

(* A conjunction, a disjunction, an implication of decidable propositions
   is decidable. *)
Lemma dec_all (I : eqType) (p : I -> Prop) (l : seq I) :
  (forall i, i \in l -> decidable (p i)) -> decidable (forall i, i \in l -> p i).
Proof.
elim: l => [|i l IH] H; first by left.
have [pi|npi] := H i (mem_head _ _); last by right=> /(_ i (mem_head _ _)).
have [all|nall] := IH (fun k kl => H k (mem_behead (s:= i :: l) kl)).
  by left=> k; rewrite inE => /orP[/eqP->//|]; apply: all.
by right=> A; apply: nall => k kl; apply: A; rewrite inE kl orbT.
Qed.

Lemma dec_ex (I : eqType) (p : I -> Prop) (l : seq I) :
  (forall i, i \in l -> decidable (p i)) -> decidable (exists2 i, i \in l & p i).
Proof.
elim: l => [|i l IH] H; first by right=> [[]].
have [pi|npi] := H i (mem_head _ _); first by left; exists i; rewrite ?mem_head.
have [[k kl pk]|nex] := IH (fun k kl => H k (mem_behead (s:= i :: l) kl)).
  by left; exists k; rewrite // inE kl orbT.
by right=> [[k]]; rewrite inE => /orP[/eqP->//|kl pk]; apply: nex; exists k.
Qed.

(* In a well-formed table, a node flagged decidable has a decidable meaning. *)
Lemma decsP env benv t i : wf t ->
  nth false (decs t) i -> decidable (nth False (sem env benv t) i).
Proof.
move=> wft; set p := nth False _; elim/ltn_ind: i => i IH.
rewrite /decs (nth_tfold false (@dec_node_ext) i wft) -/(decs t).
case: ltnP => // lti; rewrite /p sem_agree // -/p.
have /allP chi : all (fun j => j < i) (children (nth NFF t i)).
  by move/allP: wft; apply; rewrite mem_iota add0n lti.
have IHc j : j \in children (nth NFF t i) -> nth false (decs t) j -> decidable (p j).
  by move=> /chi; apply: IH.
case: (nth NFF t i) IHc => /= [_|a _|a _|l|l|l r] IHc //.
- by right.
- by case: (nth false benv a); [left|right].
- move=> /allP dl; have [H|H] := dec_all (fun j jl => IHc j jl (dl j jl)).
    by left; apply/andsP.
  by right=> /andsP.
- move=> /allP dl; have [H|H] := dec_ex (fun j jl => IHc j jl (dl j jl)).
    by left; apply/orsP.
  by right=> /orsP.
- case/andP => /allP dl dr.
  have IHl j : j \in l -> decidable (p j).
    by move=> jl; apply: IHc; [rewrite mem_rcons inE jl orbT | apply: dl].
  have rch : r \in rcons l r by rewrite mem_rcons mem_head.
  have [pr|npr] := IHc r rch dr.
    by left; apply/impsP.
  have [H|H] := dec_all IHl; last by left; apply/impsP.
  by right=> /impsP /(_ H).
Qed.

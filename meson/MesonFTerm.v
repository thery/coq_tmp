(* First-order terms with Skolem terms, and the choice of Skolem witnesses
   (step 1 of FO-CHECK.md).

   A term is a variable (a de Bruijn index), a function symbol applied to
   terms, or a Skolem term [TSk q ts]: [q] the position of a δ node of
   the formula, [ts] the values of the γ variables above it.  The
   certificates of the first-order checker (MesonFCheck.v) hold finitely
   many ground terms.

   [witness] is the lemma that gives the Skolem terms an interpretation
   without a choice axiom: for a finite list of terms and a property [W]
   of an interpretation at a term that only reads the interpretation at
   smaller terms, if each term can be given a value that satisfies [W],
   one interpretation satisfies [W] at all the terms of the list.  The
   proof is an induction on the size bound, the terms of the same size
   being updated one after the other: no axiom. *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From HB Require Import structures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* Positions in a formula tree: the directions from the root. *)
Definition pos := seq bool.

Inductive term :=
| TVar of nat
| TFun of nat & seq term
| TSk of pos & seq term.

(* Induction on terms, through the lists of arguments. *)
Section TermInd.

Variable P : term -> Prop.

Definition all_P (ts : seq term) := foldr (fun t A => P t /\ A) True ts.

Hypotheses (HV : forall i, P (TVar i))
  (HF : forall f ts, all_P ts -> P (TFun f ts))
  (HS : forall q ts, all_P ts -> P (TSk q ts)).

Fixpoint term_ind' t : P t :=
  let fix args ts : all_P ts :=
    if ts is u :: us then conj (term_ind' u) (args us) else I in
  match t with
  | TVar i => HV i
  | TFun f ts => HF f (args ts)
  | TSk q ts => HS q (args ts)
  end.

End TermInd.

(* Terms have a decidable equality, through generic trees. *)
Fixpoint tenc t : GenTree.tree (nat + pos) :=
  match t with
  | TVar i => GenTree.Leaf (inl i)
  | TFun f ts => GenTree.Node 0 (GenTree.Leaf (inl f) :: map tenc ts)
  | TSk q ts => GenTree.Node 1 (GenTree.Leaf (inr q) :: map tenc ts)
  end.

Lemma tenc_inj : injective tenc.
Proof.
have Hmap ts us : all_P (fun t => forall u, tenc t = tenc u -> t = u) ts ->
    map tenc ts = map tenc us -> ts = us.
  elim: ts us => [|t ts IH] [|u us] //= [Ht Hts] [] /Ht -> /(IH _ Hts) -> //.
elim/term_ind' => [i|f ts IH|q ts IH] [j|g us|r us] //=.
- by case=> ->.
- by case=> -> /(Hmap _ _ IH) ->.
- by case=> -> /(Hmap _ _ IH) ->.
Qed.

HB.instance Definition _ := Equality.copy term (inj_type tenc_inj).

(* The size of a term; a Skolem term also counts the length of its
   position, so that the Skolem terms of the δ nodes above are smaller. *)
Fixpoint tsize t :=
  match t with
  | TVar _ => 1
  | TFun _ ts => (sumn (map tsize ts)).+1
  | TSk q ts => (size q + sumn (map tsize ts)).+1
  end.

Lemma tsize_arg t ts : t \in ts -> tsize t <= sumn (map tsize ts).
Proof.
elim: ts => //= u ts IH; rewrite inE => /orP[/eqP->|/IH H]; first exact: leq_addr.
by rewrite (leq_trans H) // leq_addl.
Qed.

(* The choice of witnesses. *)
Section Witness.

Variables (T : eqType) (D : Type) (m : T -> nat) (W : (T -> D) -> T -> Prop).

(* [W f t] only reads [f] at [t] and at the elements smaller than [t]. *)
Hypothesis W_local : forall f g t,
  (forall u, m u < m t -> f u = g u) -> f t = g t -> W f t -> W g t.

(* Each element can be given a value that satisfies [W]. *)
Hypothesis W_ex : forall f t, exists d, W (fun u => if u == t then d else f u) t.

(* One interpretation satisfies [W] at all the elements of a finite list. *)
Lemma witness (f0 : T -> D) (L : seq T) : exists f, forall t, t \in L -> W f t.
Proof.
have Hm t : t \in L -> m t <= sumn (map m L).
  elim: L => //= u L IH; rewrite inE => /orP[/eqP->|/IH H]; first exact: leq_addr.
  by rewrite (leq_trans H) // leq_addl.
suff [f Hf] : exists f, forall t, t \in L -> m t < (sumn (map m L)).+1 -> W f t.
  by exists f; move=> t tL; apply: Hf (tL) _; rewrite ltnS Hm.
elim: (sumn (map m L)).+1 => [|N [f Hf]]; first by exists f0.
(* The elements of size N, one after the other. *)
have [g [Hgf Hg]] : exists g, (forall u, m u < N -> g u = f u) /\
    forall t, t \in [seq t <- L | m t == N] -> W g t.
  have : forall t, t \in [seq t <- L | m t == N] -> m t = N.
    by move=> t; rewrite mem_filter => /andP[/eqP].
  elim: [seq t <- L | m t == N] => [|k K IH] HK; first by exists f.
  have [|g [Hgf Hg]] := IH; first by move=> t tK; apply: HK; rewrite inE tK orbT.
  have Hk : m k = N by apply: HK; rewrite inE eqxx.
  have [d Hd] := W_ex g k.
  exists (fun u => if u == k then d else g u); split.
    by move=> u Hu; case: eqP => [Eu|_]; [move: Hu; rewrite Eu Hk ltnn|apply: Hgf].
  move=> t; rewrite inE => /orP[/eqP->//|tK].
  have Ht : m t = N by apply: HK; rewrite inE tK orbT.
  case: (t =P k) => [->//|Htk].
  apply: W_local (Hg t tK).
    by move=> u Hu; case: eqP => // Eu; move: Hu; rewrite Eu Hk Ht ltnn.
  by case: eqP.
exists g; move=> t tL; rewrite ltnS leq_eqVlt => /orP[/eqP Ht|Ht].
  by apply: Hg; rewrite mem_filter Ht eqxx.
apply: W_local (Hf t tL Ht); last by rewrite Hgf.
by move=> u Hu; rewrite Hgf // (ltn_trans Hu).
Qed.

End Witness.

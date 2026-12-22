(* Decidability of IEL through the sequent calculus.

   Transcription in mathcomp style of the second half of the file
   decidability.v of C. Hagemeier and D. Kirst, "Constructive and
   Mechanised Meta-Theory of IEL and Similar Modal Logics" (Coq
   development, github uds-psl/intuitionistic-epistemic-logic, branch
   extension).  Private comparison copy, not to be published.

   The goals of the sequent calculus over the subformulas [U] of the
   input are the pairs of a set of elements of [U] and an element of [U]:
   a finite type.  The derivable goals are the least fixed point
   [Lambda] of a monotone step function, computed by the [fixset] of
   mathcomp; the decision procedure is a boolean with a [reflect] view.

   Definitions:
          subf s == the immediate subformulas of s
     sf_closed G == G is closed under immediate subformulas
          scl1 s == the subformulas of s (with repetitions)
           scl G == the subformulas of the formulas of G
          rep G  == the set of elements of U in G
          ctx A  == the context of the set A
       genb D G s == the decision procedure for gen D G s
        ndb D G s == the decision procedure for nd D G s *)

From mathcomp Require Import all_boot.
From Meson Require Import iel_forms iel_nd iel_rules iel_sc.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Implicit Types (D : dtype) (G O : seq form) (s t u : form).




Definition pforms (p : premise) := p.1.1 ++ oapp (fun w => [:: w]) [::] p.2.

(* The formulas of the premises of a right rule are subformulas. *)
Lemma rshapes_subf D u p : p \in flatten (rshapes D u) ->
  {subset pforms p <= K ⊥ :: subf u}.
Proof.
case: D; case: u => [c|c d|c d|c d||k]; rewrite /= ?inE //.
all: by do ?case/orP; move/eqP=> ->; apply/allP; rewrite /= ?inE ?eqxx ?orbT.
Qed.

(* The formulas of the premises of a left rule are subformulas. *)
Lemma lshapes_subf u a p : p \in flatten (lshapes u a) ->
  {subset pforms p <= subf a}.
Proof.
case: a => [c|c d|c d|c d||k]; rewrite /= ?inE //; last by case: ifP.
all: by do ?case/orP; move/eqP=> ->; apply/allP; rewrite /= ?inE ?eqxx ?orbT.
Qed.

Section Decidability.

Variables (D : dtype) (A0 : seq form) (s0 : form).

Definition U := scl [:: s0, K ⊥ & A0].

(* The immediate subformulas of an element of [U] are in [U]. *)
Lemma subfU s : s \in U -> {subset subf s <= U}.
Proof. exact: scl_closed. Qed.

(* The immediate subformulas of an element of [U] are in [U]. *)
Lemma subfU_all s : s \in U -> all (mem U) (subf s).
Proof. by move=> /subfU sub; apply/allP. Qed.

(* The input formulas are in [U]. *)
Lemma s0U : s0 \in U.
Proof. exact/scl_incl'/mem_head. Qed.

Lemma A0U : {subset A0 <= U}.
Proof. by move=> v vA; apply: scl_incl'; rewrite !inE vA !orbT. Qed.

(* [K ⊥] and [⊥] are in [U]. *)
Lemma KbU : K ⊥ \in U.
Proof. by apply: scl_incl'; rewrite !inE eqxx orbT. Qed.

Lemma botU : ⊥ \in U.
Proof. exact: subfU KbU _ (mem_head _ _). Qed.

(* The unboxed formulas of a context of [U] are in [U]. *)
Lemma unK_U G : {subset G <= U} -> {subset unK G <= U}.
Proof.
move=> GU v; rewrite unK_in_iff => /orP[/GU //|/GU/subfU]; apply.
exact: mem_head.
Qed.

Local Notation T := (seq_sub U).

Definition x0 : T := SeqSub s0U.

Definition f (g : {set T} * T) := (ctx g.1, val g.2).
Definition code (g : seq form * form) := (rep U g.1, insubd x0 g.2).
Definition inU (g : seq form * form) := all (mem U) g.1 && (g.2 \in U).

(* The premises of a rule on formulas of [U] are on formulas of [U]. *)
Lemma closedU g ps p : inU g -> ps \in prems D g -> p \in ps -> inU p.
Proof.
case: g => G u /andP[/allP /= GU uU] /mapP[sh Hsh ->] /mapP[[[L b] v] Hp ->].
suff /= LvU : {subset pforms (L, b, v) <= U}.
  clear Hp; apply/andP; split.
    apply/allP => w; rewrite /= mem_cat => /orP[wL|].
      by apply: LvU; rewrite mem_cat wL.
    case: b {LvU} => /= [/GU//|]; rewrite unK_in_iff => /orP[/GU//|/GU/subfU].
    by apply; apply: mem_head.
  by case: v LvU => [w|//] /(_ w); rewrite mem_cat inE eqxx orbT; apply.
move: Hsh; rewrite mem_cat => /orP[Hr|/flatten_mapP[a /GU/subfU aU] Hl] w.
  have /rshapes_subf sub : (L, b, v) \in flatten (rshapes D u).
    by apply/flattenP; exists sh.
  by move=> /sub; rewrite inE => /predU1P[->|/(subfU uU)//]; apply: KbU.
have /lshapes_subf sub : (L, b, v) \in flatten (lshapes u a).
  by apply/flattenP; exists sh.
by move=> /sub/aU.
Qed.

(* The code of a sequent of [U] has the same formulas. *)
Lemma codeP g : inU g -> Rsub g (f (code g)) /\ Rsub (f (code g)) g.
Proof.
case: g => G u /andP[/allP GU uU]; rewrite /f /code /= val_insubd uU.
by have E := ctx_repE GU; split; split=> // w; rewrite E.
Qed.

(* A coded sequent is a sequent of [U]. *)
Lemma inU_f (t : {set T} * T) : inU (f t).
Proof.
apply/andP; split; last exact: valP.
by apply/allP => w /mapP[x _ ->]; apply: valP.
Qed.

(* The fixed point decides the input sequent. *)
Lemma lfixP : reflect (gen D A0 s0) (code (A0, s0) \in Lfix (prems D) f code).
Proof.
have Rsub_trans g1 g2 g3 : Rsub g1 g2 -> Rsub g2 g3 -> Rsub g1 g3.
  by move=> [E12 H12] [E23 H23]; split=> [|w /H12/H23 //]; rewrite E12.
apply: (Lfix_code _ Rsub_trans (@liftable_sub D) codeP inU_f closedU).
  by move=> g; split.
by rewrite /inU /= s0U andbT; apply/allP/A0U.
Qed.

End Decidability.

Definition genb D G s := code G s (G, s) \in Lfix (prems D) (@f G s) (code G s).
Definition ndb := genb.

(* The sequent calculus is decidable. *)
Lemma genP D G s : reflect (gen D G s) (genb D G s).
Proof. exact: lfixP. Qed.

(* Natural deduction is decidable. *)
Lemma ndP D G s : reflect (nd D G s) (ndb D G s).
Proof. by apply: (iffP (genP D G s)) => [/gen2nd|/nd2gen]. Qed.

(* Derivability is stable under double negation. *)
Lemma nd_stable D G A : ~ ~ nd D G A -> nd D G A.
Proof. by case: (ndP D G A) => // H /(_ H). Qed.

(* The sequent calculus is stable under double negation. *)
Lemma gen_stable D G A : ~ ~ gen D G A -> gen D G A.
Proof. by case: (genP D G A) => // H /(_ H). Qed.

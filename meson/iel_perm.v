(* A sequent calculus for IEL on multisets: permutation, weakening,
   contraction, height-preserving inversion, cut elimination.

   Transcription in mathcomp style of the files permutationScIEL.v and
   structuralProperties.v of C. Hagemeier and D. Kirst, "Constructive and
   Mechanised Meta-Theory of IEL and Similar Modal Logics" (Coq
   development, github uds-psl/intuitionistic-epistemic-logic, branch
   extension).  Private comparison copy, not to be published.

   Contexts are sequences up to [perm_eq] (their file uses a permutation
   solver, here the [perm_eq] lemmas of mathcomp suffice).  The structural
   properties are not proved by induction on the multiset calculus: the
   calculus with heights is translated to and from the set calculus [genh]
   of iel_sc.v at the same height, where weakening, contraction and
   inversion hold, and cut elimination comes from [gen_cut].

   Definitions:
      IELGM G a == the multiset calculus
   IELGMd n G a == the multiset calculus with derivations of height at
                   most n *)

From mathcomp Require Import all_boot.
From Meson Require Import iel_forms iel_nd iel_sc.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Implicit Types (G E L : seq form) (a b c : form).

Inductive IELGM : seq form -> form -> Prop :=
| ielgmA k G : Var k \in G -> IELGM G (Var k)
| ielgmBotVar G a : ⊥ \in G -> IELGM G a
| ielgmAL G G1 G2 a b c : perm_eq G1 [:: a, b & G] ->
    perm_eq G2 (a ∧ b :: G) -> IELGM G1 c -> IELGM G2 c
| ielgmAR G a b : IELGM G a -> IELGM G b -> IELGM G (a ∧ b)
| ielgmOL G G1 G2 G3 a b c : perm_eq G1 (a :: G) -> perm_eq G2 (b :: G) ->
    perm_eq G3 (a ∨ b :: G) -> IELGM G1 c -> IELGM G2 c -> IELGM G3 c
| ielgmOR1 G a b : IELGM G a -> IELGM G (a ∨ b)
| ielgmOR2 G a b : IELGM G a -> IELGM G (b ∨ a)
| ielgmIL G G1 G2 G3 a b c : perm_eq G1 (a ⊃ b :: G) ->
    perm_eq G2 (b :: G) -> perm_eq G3 (a ⊃ b :: G) ->
    IELGM G1 a -> IELGM G2 c -> IELGM G3 c
| ielgmIR G a b : IELGM (a :: G) b -> IELGM G (a ⊃ b)
| ielgmKI G L a E G' : IELGM G a -> perm_eq G (E ++ L ++ map K L) ->
    perm_eq G' (E ++ map K L) -> IELGM G' (K a)
| ielgmKB G a : IELGM G (K ⊥) -> IELGM G a.

Inductive IELGMd : nat -> seq form -> form -> Prop :=
| ielgmdA k G : Var k \in G -> IELGMd 0 G (Var k)
| ielgmdBotVar G a : ⊥ \in G -> IELGMd 0 G a
| ielgmdAL G G1 G2 a b c n : perm_eq G1 [:: a, b & G] ->
    perm_eq G2 (a ∧ b :: G) -> IELGMd n G1 c -> IELGMd n.+1 G2 c
| ielgmdAR G a b n : IELGMd n G a -> IELGMd n G b -> IELGMd n.+1 G (a ∧ b)
| ielgmdOL G G1 G2 G3 a b c n : perm_eq G1 (a :: G) ->
    perm_eq G2 (b :: G) -> perm_eq G3 (a ∨ b :: G) ->
    IELGMd n G1 c -> IELGMd n G2 c -> IELGMd n.+1 G3 c
| ielgmdOR1 G a b n : IELGMd n G a -> IELGMd n.+1 G (a ∨ b)
| ielgmdOR2 G a b n : IELGMd n G a -> IELGMd n.+1 G (b ∨ a)
| ielgmdIL G G1 G2 G3 a b c n : perm_eq G1 (a ⊃ b :: G) ->
    perm_eq G2 (b :: G) -> perm_eq G3 (a ⊃ b :: G) ->
    IELGMd n G1 a -> IELGMd n G2 c -> IELGMd n.+1 G3 c
| ielgmdIR G a b n : IELGMd n (a :: G) b -> IELGMd n.+1 G (a ⊃ b)
| ielgmdKI G L a E n G' : IELGMd n G a -> perm_eq G (E ++ L ++ map K L) ->
    perm_eq G' (E ++ map K L) -> IELGMd n.+1 G' (K a)
| ielgmdKB G a n : IELGMd n G (K ⊥) -> IELGMd n.+1 G a
| ielgmdStep G a n : IELGMd n G a -> IELGMd n.+1 G a.

(* Derivations of the multiset calculus are derivations of the set
   calculus of the same height. *)
Lemma ielgmd_genh n G a : IELGMd n G a -> genh normal n G a.
Proof.
have Kinj : injective K by move=> ? ? [].
elim=> {n G a} [k G Hk|G a Ha|G G1 G2 a b c n p1 p2 _ IH|G a b n _ IH1 _ IH2|
  G G1 G2 G3 a b c n p1 p2 p3 _ IH1 _ IH2|G a b n _ IH|G a b n _ IH|
  G G1 G2 G3 a b c n p1 p2 p3 _ IH1 _ IH2|G a b n _ IH|
  G L a E n G' _ IH p1 p2|G a n _ IH|G a n _ IH].
- exact: genhV.
- exact: genhF.
- have sG v : v \in G -> v \in G2.
    by rewrite (perm_mem p2) inE => ->; rewrite orbT.
  apply: (genhAL (s := a) (t := b)); first by rewrite (perm_mem p2) mem_head.
  by apply: (genhW IH) => v; rewrite (perm_mem p1) !inE => /or3P[->|->|/sG->];
    rewrite ?orbT.
- exact: genhAR.
- have sG v : v \in G -> v \in G3.
    by rewrite (perm_mem p3) inE => ->; rewrite orbT.
  apply: (genhOL (s := a) (t := b)); first by rewrite (perm_mem p3) mem_head.
    by apply: (genhW IH1) => v; rewrite (perm_mem p1) !inE => /orP[->|/sG->];
      rewrite ?orbT.
  by apply: (genhW IH2) => v; rewrite (perm_mem p2) !inE => /orP[->|/sG->];
    rewrite ?orbT.
- exact: genhOR1.
- exact: genhOR2.
- have sG v : v \in G -> v \in G3.
    by rewrite (perm_mem p3) inE => ->; rewrite orbT.
  apply: (genhIL (s := a) (t := b)); first by rewrite (perm_mem p3) mem_head.
    by apply: (genhW IH1) => v; rewrite (perm_mem p1) (perm_mem p3).
  by apply: (genhW IH2) => v; rewrite (perm_mem p2) !inE => /orP[->|/sG->];
    rewrite ?orbT.
- exact: genhIR.
- apply/genhKI/(genhW IH) => v; rewrite (perm_mem p1) unK_in_iff.
  rewrite !(perm_mem p2) !mem_cat.
  by case/or3P=> [->|vL|->]; rewrite ?orbT // (mem_map Kinj) vL !orbT.
- exact: genhKB.
- exact: genhS.
Qed.

(* Derivations of the set calculus are derivations of the multiset
   calculus of the same height. *)
Lemma genh_ielgmd n G a : genh normal n G a -> IELGMd n G a.
Proof.
have ax G' u : [::] \in shapes normal G' u -> IELGMd 0 G' u.
  rewrite mem_cat => /orP[|/flatten_mapP[[b|s t|s t|s t||k] aG]] //=.
  - by case: u => //= *; rewrite !inE.
  - by move=> _; apply: ielgmdBotVar.
  by case: eqP => // -> _; apply: ielgmdA.
elim: n G a => [|n IHn] G u /genhE[sh Hsh].
  by move=> Esh; subst sh; apply: ax.
have [Esh _|] := eqVneq sh [::].
  by subst sh; apply/ielgmdStep/IHn/(genhInc (genh_ax Hsh)).
move: Hsh; rewrite mem_cat => /orP[|/flatten_mapP[[b|s t|s t|s t||k] aG]] //=;
  rewrite ?inE; last 2 first.
- by move=> ->.
- by case: eqP => // _; rewrite inE => ->.
2-4: move=> /eqP-> _ /=.
- case/orP=> [/eqP-> _|Hsh _]; first by move=> /= [/IHn H _]; apply: ielgmdKB.
  move: Hsh; case: u => //= [s|s t|s t|s t]; rewrite ?inE.
  + move=> /eqP-> /= [/IHn H _]; apply: (ielgmdKI H _ (unK_justKNoK G)).
    apply: perm_trans (perm_cat (unK_justKNoK G) (perm_refl _)) _.
    by rewrite -catA perm_cat2l perm_catC.
  + by move=> /eqP-> /= [/IHn H _]; apply: ielgmdIR.
  + by move=> /eqP-> /= [/IHn H1 [/IHn H2 _]]; apply: ielgmdAR.
  by case/orP=> /eqP-> /= [/IHn H _]; [apply: ielgmdOR1|apply: ielgmdOR2].
- move=> /= [/IHn H1 [H2 _]]; have p := perm_to_rem aG.
  apply: (ielgmdIL (G := rem (s ⊃ t) G) p _ p H1) => //.
  apply/IHn/(inversionIL (s := s) (mem_head _ _))/(genhW H2) => v.
  by rewrite !inE (perm_mem p) inE; case/or3P=> ->; rewrite ?orbT.
- move=> /= [H _]; have p := perm_to_rem aG.
  apply: (ielgmdAL (G := rem (s ∧ t) G) (perm_refl _) p); apply: IHn.
  have /inversionAnd H' : genh normal n [:: s ∧ t, s, t & rem (s ∧ t) G] u.
    by apply: (genhW H) => v; rewrite !inE (perm_mem p) inE;
      case/or4P=> ->; rewrite ?orbT.
  by apply: (genhW H') => v; rewrite !inE; case/or4P=> [->|->|->|/orP[]->];
    rewrite ?orbT.
move=> /= [H1 [H2 _]]; have p := perm_to_rem aG.
have sub x : {subset x :: G <= [:: s ∨ t, x & rem (s ∨ t) G]}.
  by move=> v; rewrite !inE (perm_mem p) inE; case/or3P=> ->; rewrite ?orbT.
apply: (ielgmdOL (G := rem (s ∨ t) G) (perm_refl _) (perm_refl _) p).
  exact/IHn/(inversionOR1 (t := t) (mem_head _ _))/(genhW H1 (sub s)).
exact/IHn/(inversionOR2 (s := s) (mem_head _ _))/(genhW H2 (sub t)).
Qed.

(* The multiset calculus with heights is the set calculus with heights. *)
Lemma ielgmd_iff n G a : IELGMd n G a <-> genh normal n G a.
Proof. by split=> [/ielgmd_genh|/genh_ielgmd]. Qed.

(* Derivations of the multiset calculus with heights are derivations of
   the multiset calculus. *)
Lemma ielgmdToIelg a G n : IELGMd n G a -> IELGM G a.
Proof.
elim=> {n G a} [k G Hk|G a Ha|G G1 G2 a b c n p1 p2 _ IH|G a b n _ IH1 _ IH2|
  G G1 G2 G3 a b c n p1 p2 p3 _ IH1 _ IH2|G a b n _ IH|G a b n _ IH|
  G G1 G2 G3 a b c n p1 p2 p3 _ IH1 _ IH2|G a b n _ IH|
  G L a E n G' _ IH p1 p2|G a n _ IH|G a n _ IH] //.
- exact: ielgmA.
- exact: ielgmBotVar.
- exact: ielgmAL p1 p2 IH.
- exact: ielgmAR.
- exact: ielgmOL p1 p2 p3 IH1 IH2.
- exact: ielgmOR1.
- exact: ielgmOR2.
- exact: ielgmIL p1 p2 p3 IH1 IH2.
- exact: ielgmIR.
- exact: ielgmKI IH p1 p2.
exact: ielgmKB.
Qed.

(* Heights can be raised. *)
Lemma ielgmdLower n m G a : IELGMd n G a -> n <= m -> IELGMd m G a.
Proof. by move=> /ielgmd_iff H nm; apply/ielgmd_iff/(genhInc H). Qed.

(* Derivations of the multiset calculus have a height. *)
Lemma ielgmToIelgmd a G : IELGM G a -> exists h, IELGMd h G a.
Proof.
have inc n1 n2 G1 G2 a1 a2 : IELGMd n1 G1 a1 -> IELGMd n2 G2 a2 ->
    IELGMd (maxn n1 n2) G1 a1 /\ IELGMd (maxn n1 n2) G2 a2.
  by move=> H1 H2; split; [apply: ielgmdLower H1 (leq_maxl _ _)|
                           apply: ielgmdLower H2 (leq_maxr _ _)].
elim=> {G a} [k G Hk|G a Ha|G G1 G2 a b c p1 p2 _ [n IH]|
  G a b _ [n1 IH1] _ [n2 IH2]|G G1 G2 G3 a b c p1 p2 p3 _ [n1 IH1] _ [n2 IH2]|
  G a b _ [n IH]|G a b _ [n IH]|
  G G1 G2 G3 a b c p1 p2 p3 _ [n1 IH1] _ [n2 IH2]|G a b _ [n IH]|
  G L a E G' _ [n IH] p1 p2|G a _ [n IH]].
- by exists 0; apply: ielgmdA.
- by exists 0; apply: ielgmdBotVar.
- by exists n.+1; apply: ielgmdAL p1 p2 IH.
- by have [H1 H2] := inc _ _ _ _ _ _ IH1 IH2; exists (maxn n1 n2).+1;
    apply: ielgmdAR.
- by have [H1 H2] := inc _ _ _ _ _ _ IH1 IH2; exists (maxn n1 n2).+1;
    apply: ielgmdOL p1 p2 p3 H1 H2.
- by exists n.+1; apply: ielgmdOR1.
- by exists n.+1; apply: ielgmdOR2.
- by have [H1 H2] := inc _ _ _ _ _ _ IH1 IH2; exists (maxn n1 n2).+1;
    apply: ielgmdIL p1 p2 p3 H1 H2.
- by exists n.+1; apply: ielgmdIR.
- by exists n.+1; apply: ielgmdKI IH p1 p2.
by exists n.+1; apply: ielgmdKB.
Qed.

(* The multiset calculus is the set calculus of IEL. *)
Lemma ielgm_gen G a : IELGM G a <-> gen normal G a.
Proof.
split=> [/ielgmToIelgmd[n /ielgmd_iff H]|/genh_iff_gen[n /ielgmd_iff]].
  by apply/genh_iff_gen; exists n.
exact: ielgmdToIelg.
Qed.

(* The multiset calculus is natural deduction for IEL. *)
Lemma ielgm_nd G a : IELGM G a <-> nd normal G a.
Proof. by split=> [/ielgm_gen/ndgen_iff|/ndgen_iff/ielgm_gen]. Qed.

(* Weakening preserves heights. *)
Lemma ielgmdWeakening n G a :
  IELGMd n G a -> forall G', {subset G <= G'} -> IELGMd n G' a.
Proof. by move=> /ielgmd_iff H G' GG'; apply/ielgmd_iff/(genhW H). Qed.

(* Weakening. *)
Lemma ielgmWeakening G a :
  IELGM G a -> forall G', {subset G <= G'} -> IELGM G' a.
Proof. by move=> /ielgm_gen H G' GG'; apply/ielgm_gen/(genW H). Qed.

(* Contexts with the same elements prove the same formulas, at the same
   height. *)
Lemma contractionDepth G G' a n : G =i G' -> IELGMd n G a <-> IELGMd n G' a.
Proof.
by move=> E; split=> H; apply: (ielgmdWeakening H) => v; rewrite E.
Qed.

(* Contexts with the same elements prove the same formulas. *)
Lemma contractionMS G G' a : G =i G' -> IELGM G a <-> IELGM G' a.
Proof. by move=> E; split=> H; apply: (ielgmWeakening H) => v; rewrite E. Qed.

(* Permuted contexts prove the same formulas, at the same height. *)
Lemma ielgmdMultiset n G1 a G2 :
  IELGMd n G1 a -> perm_eq G1 G2 -> IELGMd n G2 a.
Proof. by move=> H /perm_mem E; apply/(contractionDepth _ _ E). Qed.

(* Permuted contexts prove the same formulas. *)
Lemma ielgmMultiset G1 a G2 : IELGM G1 a -> perm_eq G1 G2 -> IELGM G2 a.
Proof. by move=> H /perm_mem E; apply/(contractionMS _ E). Qed.

(* The two first formulas of a context can be swapped. *)
Lemma ielgmdSwap n a b G c :
  IELGMd n [:: a, b & G] c <-> IELGMd n [:: b, a & G] c.
Proof. by apply: contractionDepth => v; rewrite !inE orbCA. Qed.

(* Weakening by one formula preserves heights. *)
Lemma dwWeakening n G w a : IELGMd n G a -> IELGMd n (w :: G) a.
Proof.
by move=> H; apply: (ielgmdWeakening H) => v Hv; rewrite inE Hv orbT.
Qed.

(* Contraction preserves heights. *)
Lemma contraction G a c n : IELGMd n [:: a, a & G] c -> IELGMd n (a :: G) c.
Proof. by apply: (contractionDepth _ _ _).1 => v; rewrite !inE orbA orbb. Qed.

(* Removing duplicates preserves derivations and heights. *)
Lemma undup_prove G n a : IELGMd n G a <-> IELGMd n (undup G) a.
Proof. by apply: contractionDepth => v; rewrite mem_undup. Qed.

(* Rules with the principal formula in front are admissible. *)
Lemma ielgmdOAL G a b c n :
  IELGMd n [:: a, b & G] c -> IELGMd n.+1 (a ∧ b :: G) c.
Proof. exact: ielgmdAL. Qed.

Lemma ielgmOAL G a b c : IELGM [:: a, b & G] c -> IELGM (a ∧ b :: G) c.
Proof. exact: ielgmAL. Qed.

Lemma ielgmdOOL G a b c n : IELGMd n (a :: G) c -> IELGMd n (b :: G) c ->
  IELGMd n.+1 (a ∨ b :: G) c.
Proof. exact: ielgmdOL. Qed.

Lemma ielgmOOL G a b c :
  IELGM (a :: G) c -> IELGM (b :: G) c -> IELGM (a ∨ b :: G) c.
Proof. exact: ielgmOL. Qed.

Lemma ielgmdOIL G a b c n : IELGMd n (a ⊃ b :: G) a ->
  IELGMd n (b :: G) c -> IELGMd n.+1 (a ⊃ b :: G) c.
Proof. exact: ielgmdIL. Qed.

Lemma ielgmOIL G a b c :
  IELGM (a ⊃ b :: G) a -> IELGM (b :: G) c -> IELGM (a ⊃ b :: G) c.
Proof. exact: ielgmIL. Qed.

Lemma ielgmdOKI G n L a :
  IELGMd n (G ++ L ++ map K L) a -> IELGMd n.+1 (G ++ map K L) (K a).
Proof. by move=> H; apply: ielgmdKI H _ _. Qed.

Lemma ielgmOKI G L a :
  IELGM (G ++ L ++ map K L) a -> IELGM (G ++ map K L) (K a).
Proof. by move=> H; apply: ielgmKI H _ _. Qed.

(* Height-preserving inversion of the left conjunction rule. *)
Lemma inversionAnd' G a b c n :
  IELGMd n (a ∧ b :: G) c -> IELGMd n [:: a, b & G] c.
Proof. by move=> /ielgmd_iff/inversionAnd/ielgmd_iff. Qed.

(* Height-preserving inversion of the left disjunction rule, left part. *)
Lemma inversionOR1' G a b c n :
  IELGMd n (a ∨ b :: G) c -> IELGMd n (a :: G) c.
Proof.
move=> /ielgmd_iff H; apply/ielgmd_iff/(inversionOR1 (t := b) (mem_head _ _)).
by apply: (genhW H) => v; rewrite !inE; case/orP=> ->; rewrite ?orbT.
Qed.

(* Height-preserving inversion of the left disjunction rule, right part. *)
Lemma inversionOR2' G a b c n :
  IELGMd n (a ∨ b :: G) c -> IELGMd n (b :: G) c.
Proof.
move=> /ielgmd_iff H; apply/ielgmd_iff/(inversionOR2 (s := a) (mem_head _ _)).
by apply: (genhW H) => v; rewrite !inE; case/orP=> ->; rewrite ?orbT.
Qed.

(* Height-preserving inversion of the left implication rule, right
   premise. *)
Lemma inversionI G a b c n : IELGMd n (a ⊃ b :: G) c -> IELGMd n (b :: G) c.
Proof.
move=> /ielgmd_iff H; apply/ielgmd_iff/(inversionIL (s := a) (mem_head _ _)).
by apply: (genhW H) => v; rewrite !inE; case/orP=> ->; rewrite ?orbT.
Qed.

(* A formula can be moved to the front of the context. *)
Lemma splitConsR G1 G2 a c :
  IELGM (G1 ++ a :: G2) c <-> IELGM (a :: G1 ++ G2) c.
Proof. by apply: contractionMS => v; rewrite !(inE, mem_cat) orbCA. Qed.

(* Cut elimination for the multiset calculus. *)
Lemma cutElim G1 G2 a c : IELGM G1 a -> IELGM (a :: G2) c -> IELGM (G1 ++ G2) c.
Proof.
move=> /ielgm_gen H1 /ielgm_gen H2; apply/ielgm_gen/(gen_cut (s := a)).
  by apply: (genW H1) => v Hv; rewrite mem_cat Hv.
by apply: (genW H2) => v; rewrite !inE mem_cat => /orP[->|->]; rewrite ?orbT.
Qed.

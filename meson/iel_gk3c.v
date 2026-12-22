(* The classical modal logic K: a multi-succedent sequent calculus, with
   weakening, height-preserving inversion, cut elimination and
   decidability.

   Transcription in mathcomp style of the file decidabilityK.v of
   C. Hagemeier and D. Kirst, "Constructive and Mechanised Meta-Theory of
   IEL and Similar Modal Logics" (Coq development, github uds-psl/
   intuitionistic-epistemic-logic, branch extension).  Private comparison
   copy, not to be published.

   Cut elimination ([cutElimination]) is proved by induction on the cut
   formula, then on the two derivations, without heights.  Decidability
   computes, as in iel_decide.v, a least fixed point [fixset] on the
   finite type of pairs of sets of subformulas.

   Definitions:
          gk3c A B == the cut-free sequent calculus for K
      gk3ch n A B == the same, with derivations of height at most n
        gk3cb A B == the decision procedure *)

From mathcomp Require Import all_boot.
From Meson Require Import iel_forms iel_nd iel_sc iel_decide.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Implicit Types (A B L : seq form) (s t u : form).

Inductive gk3c : seq form -> seq form -> Prop :=
| gk3cC A B k : Var k \in A -> Var k \in B -> gk3c A B
| gk3cF A B : ⊥ \in A -> gk3c A B
| gk3cIL A B s t : s ⊃ t \in A -> gk3c A (s :: B) -> gk3c (t :: A) B ->
    gk3c A B
| gk3cIR A B s t : s ⊃ t \in B -> gk3c (s :: A) (t :: B) -> gk3c A B
| gk3cAL A B s t : s ∧ t \in A -> gk3c [:: s, t & A] B -> gk3c A B
| gk3cAR A B s t : s ∧ t \in B -> gk3c A (s :: B) -> gk3c A (t :: B) ->
    gk3c A B
| gk3cOL A B s t : s ∨ t \in A -> gk3c (s :: A) B -> gk3c (t :: A) B ->
    gk3c A B
| gk3cOR A B s t : s ∨ t \in B -> gk3c A [:: s, t & B] -> gk3c A B
| gk3cKI A B s : K s \in B -> gk3c (remNotK A) [:: s] -> gk3c A B.

Inductive gk3ch : nat -> seq form -> seq form -> Prop :=
| gk3chC A B k : Var k \in A -> Var k \in B -> gk3ch 0 A B
| gk3chF A B : ⊥ \in A -> gk3ch 0 A B
| gk3chIL n A B s t : s ⊃ t \in A -> gk3ch n A (s :: B) ->
    gk3ch n (t :: A) B -> gk3ch n.+1 A B
| gk3chIR n A B s t : s ⊃ t \in B -> gk3ch n (s :: A) (t :: B) ->
    gk3ch n.+1 A B
| gk3chAL n A B s t : s ∧ t \in A -> gk3ch n [:: s, t & A] B ->
    gk3ch n.+1 A B
| gk3chAR n A B s t : s ∧ t \in B -> gk3ch n A (s :: B) ->
    gk3ch n A (t :: B) -> gk3ch n.+1 A B
| gk3chOL n A B s t : s ∨ t \in A -> gk3ch n (s :: A) B ->
    gk3ch n (t :: A) B -> gk3ch n.+1 A B
| gk3chOR n A B s t : s ∨ t \in B -> gk3ch n A [:: s, t & B] ->
    gk3ch n.+1 A B
| gk3chKI n A B s : K s \in B -> gk3ch n (remNotK A) [:: s] ->
    gk3ch n.+1 A B
| gk3chS n A B : gk3ch n A B -> gk3ch n.+1 A B.

(* Increasing the bound preserves derivability. *)
Lemma gk3h_hmon n m A B : n <= m -> gk3ch n A B -> gk3ch m A B.
Proof.
move=> /subnK <- H; elim: (m - n) => // k IH.
by rewrite addSn; apply: gk3chS.
Qed.

(* A sequent is derivable if and only if it has a derivation of bounded
   height. *)
Lemma gk3_height A B : gk3c A B <-> exists n, gk3ch n A B.
Proof.
split=> [|[n]]; last first.
  elim=> {n A B} [A B k Ha Hb|A B Hb|n A B s t Hi _ IH1 _ IH2|
    n A B s t Hi _ IH|n A B s t Ha _ IH|n A B s t Ha _ IH1 _ IH2|
    n A B s t Ho _ IH1 _ IH2|n A B s t Ho _ IH|n A B s Hk _ IH|n A B _ IH].
  - exact: gk3cC Ha Hb.
  - exact: gk3cF.
  - exact: gk3cIL Hi IH1 IH2.
  - exact: gk3cIR Hi IH.
  - exact: gk3cAL Ha IH.
  - exact: gk3cAR Ha IH1 IH2.
  - exact: gk3cOL Ho IH1 IH2.
  - exact: gk3cOR Ho IH.
  - exact: gk3cKI Hk IH.
  - exact: IH.
have inc n1 n2 A1 B1 A2 B2 : gk3ch n1 A1 B1 -> gk3ch n2 A2 B2 ->
    gk3ch (maxn n1 n2) A1 B1 /\ gk3ch (maxn n1 n2) A2 B2.
  by move=> H1 H2; split; [apply: gk3h_hmon (leq_maxl _ _) H1|
                           apply: gk3h_hmon (leq_maxr _ _) H2].
elim=> {A B} [A B k Ha Hb|A B Hb|A B s t Hi _ [n1 IH1] _ [n2 IH2]|
  A B s t Hi _ [n IH]|A B s t Ha _ [n IH]|A B s t Ha _ [n1 IH1] _ [n2 IH2]|
  A B s t Ho _ [n1 IH1] _ [n2 IH2]|A B s t Ho _ [n IH]|A B s Hk _ [n IH]].
- by exists 0; apply: gk3chC Ha Hb.
- by exists 0; apply: gk3chF.
- by have [H1 H2] := inc _ _ _ _ _ _ IH1 IH2; exists (maxn n1 n2).+1;
    apply: gk3chIL Hi H1 H2.
- by exists n.+1; apply: gk3chIR Hi IH.
- by exists n.+1; apply: gk3chAL Ha IH.
- by have [H1 H2] := inc _ _ _ _ _ _ IH1 IH2; exists (maxn n1 n2).+1;
    apply: gk3chAR Ha H1 H2.
- by have [H1 H2] := inc _ _ _ _ _ _ IH1 IH2; exists (maxn n1 n2).+1;
    apply: gk3chOL Ho H1 H2.
- by exists n.+1; apply: gk3chOR Ho IH.
by exists n.+1; apply: gk3chKI Hk IH.
Qed.

(* Weakening on both sides preserves the height. *)
Lemma gk3chW n A B :
  gk3ch n A B -> forall A' B', {subset A <= A'} -> {subset B <= B'} ->
  gk3ch n A' B'.
Proof.
elim=> {n A B} [A B k Ha Hb|A B Hb|n A B s t Hi _ IH1 _ IH2|
  n A B s t Hi _ IH|n A B s t Ha _ IH|n A B s t Ha _ IH1 _ IH2|
  n A B s t Ho _ IH1 _ IH2|n A B s t Ho _ IH|n A B s Hk _ IH|n A B _ IH]
  A' B' AA BB.
- exact: gk3chC (AA _ Ha) (BB _ Hb).
- exact/gk3chF/AA.
- exact: gk3chIL (AA _ Hi) (IH1 _ _ AA (sub_cons2 BB))
    (IH2 _ _ (sub_cons2 AA) BB).
- exact: gk3chIR (BB _ Hi) (IH _ _ (sub_cons2 AA) (sub_cons2 BB)).
- exact: gk3chAL (AA _ Ha) (IH _ _ (sub_cons2 (sub_cons2 AA)) BB).
- exact: gk3chAR (BB _ Ha) (IH1 _ _ AA (sub_cons2 BB))
    (IH2 _ _ AA (sub_cons2 BB)).
- exact: gk3chOL (AA _ Ho) (IH1 _ _ (sub_cons2 AA) BB)
    (IH2 _ _ (sub_cons2 AA) BB).
- exact: gk3chOR (BB _ Ho) (IH _ _ AA (sub_cons2 (sub_cons2 BB))).
- exact: gk3chKI (BB _ Hk) (IH _ _ (remNotK_subset AA) (fun _ => id)).
exact/gk3chS/IH.
Qed.

(* Weakening on both sides. *)
Lemma gk3cW A B :
  gk3c A B -> forall A' B', {subset A <= A'} -> {subset B <= B'} ->
  gk3c A' B'.
Proof.
move=> /gk3_height[n H] A' B' AA BB; apply/gk3_height.
by exists n; apply: gk3chW H _ _ AA BB.
Qed.

(* Sequents sharing a formula are derivable. *)
Lemma gk3cA A B s : s \in A -> s \in B -> gk3c A B.
Proof.
elim: s A B => [a IH|a IHa b IHb|a IHa b IHb|a IHa b IHb||k] A B sA sB.
- apply: (gk3cKI sB); apply: IH; last exact: mem_head.
  by rewrite remNotK_in_iff.
- apply: (gk3cIR sB); apply: (gk3cIL (s := a) (t := b)).
  + by rewrite inE sA orbT.
  + by apply: IHa; rewrite !inE eqxx ?orbT.
  + by apply: IHb; rewrite !inE eqxx ?orbT.
- apply: (gk3cAL sA); apply: (gk3cAR sB).
  + by apply: IHa; rewrite !inE eqxx ?orbT.
  + by apply: IHb; rewrite !inE eqxx ?orbT.
- apply: (gk3cOR sB); apply: (gk3cOL sA).
  + by apply: IHa; rewrite !inE eqxx ?orbT.
  + by apply: IHb; rewrite !inE eqxx ?orbT.
- exact: gk3cF.
exact: gk3cC sA sB.
Qed.

(* Sequents with the same sets of formulas are equivalent. *)
Lemma gk3cPerm A B A' B' : gk3c A B -> perm_eq A A' -> perm_eq B B' ->
  gk3c A' B'.
Proof.
move=> H /perm_mem EA /perm_mem EB.
by apply: (gk3cW H) => v; rewrite ?EA ?EB.
Qed.

(* Weakening on the left. *)
Lemma gk3_monol A B : gk3c A B -> forall A', {subset A <= A'} -> gk3c A' B.
Proof. by move=> H A' AA; apply: gk3cW H _ _ AA _. Qed.

(* Weakening on the right. *)
Lemma gk3_monor A B : gk3c A B -> forall B', {subset B <= B'} -> gk3c A B'.
Proof. by move=> H B' BB; apply: gk3cW H _ _ _ BB. Qed.

(* A formula is propositional and composite. *)
Definition compound c := if c is (_ ⊃ _ | _ ∧ _ | _ ∨ _) then true else false.

(* Height-preserving removal of a compound left formula [c] from a
   sequent whose sides contain [LA] and [LB], when the left rule of [c]
   is admissible for such sequents. *)
Lemma gk3ch_invL c (LA LB : seq form) n A' B A :
  compound c ->
  (forall s t m (A B : seq form), c = s ⊃ t ->
     {subset LA <= A} -> {subset LB <= B} ->
     gk3ch m A (s :: B) -> gk3ch m (t :: A) B -> gk3ch m.+1 A B) ->
  (forall s t m (A B : seq form), c = s ∧ t ->
     {subset LA <= A} -> {subset LB <= B} ->
     gk3ch m [:: s, t & A] B -> gk3ch m.+1 A B) ->
  (forall s t m (A B : seq form), c = s ∨ t ->
     {subset LA <= A} -> {subset LB <= B} ->
     gk3ch m (s :: A) B -> gk3ch m (t :: A) B -> gk3ch m.+1 A B) ->
  gk3ch n A' B -> {subset A' <= c :: A} -> {subset LA <= A} ->
  {subset LB <= B} -> gk3ch n A B.
Proof.
move=> hc pImp pAnd pOr H; elim: H A => {n A' B} [A' B k Ha Hb|A' B Hb|
  n A' B s t Hi _ IH1 _ IH2|n A' B s t Hi _ IH|n A' B s t Ha _ IH|
  n A' B s t Ha _ IH1 _ IH2|n A' B s t Ho _ IH1 _ IH2|n A' B s t Ho _ IH|
  n A' B s Hk Hp _|n A' B _ IH] A AA LAA LBB.
- by apply: gk3chC Hb; case/predU1P: (AA _ Ha) => // E; rewrite -E in hc.
- by apply: gk3chF; case/predU1P: (AA _ Hb) => // E; rewrite -E in hc.
- have H1 : gk3ch n A (s :: B).
    by apply: IH1 AA LAA _ => v /LBB; apply: sub_cons.
  have H2 : gk3ch n (t :: A) B.
    by apply: IH2 (sub_cut AA) _ LBB => v /LAA; apply: sub_cons.
  case/predU1P: (AA _ Hi) => [E|Hi']; last exact: gk3chIL Hi' H1 H2.
  exact: pImp (esym E) LAA LBB H1 H2.
- apply: gk3chIR Hi (IH _ (sub_cut AA) _ _).
    by move=> v /LAA; apply: sub_cons.
  by move=> v /LBB; apply: sub_cons.
- have H1 : gk3ch n [:: s, t & A] B.
    by apply: IH (sub_cut (sub_cut AA)) _ LBB => v /LAA /sub_cons /sub_cons.
  case/predU1P: (AA _ Ha) => [E|Ha']; last exact: gk3chAL Ha' H1.
  exact: pAnd (esym E) LAA LBB H1.
- by apply: gk3chAR Ha (IH1 _ AA LAA _) (IH2 _ AA LAA _) => v /LBB;
    apply: sub_cons.
- have H1 : gk3ch n (s :: A) B.
    by apply: IH1 (sub_cut AA) _ LBB => v /LAA; apply: sub_cons.
  have H2 : gk3ch n (t :: A) B.
    by apply: IH2 (sub_cut AA) _ LBB => v /LAA; apply: sub_cons.
  case/predU1P: (AA _ Ho) => [E|Ho']; last exact: gk3chOL Ho' H1 H2.
  exact: pOr (esym E) LAA LBB H1 H2.
- apply: gk3chOR Ho (IH _ AA LAA _) => v /LBB.
  by move=> /sub_cons /sub_cons.
- apply: gk3chKI Hk (gk3chW Hp _ (fun _ => id)) => v.
  rewrite !remNotK_in_iff => /AA; rewrite inE => /predU1P[E|//].
  by rewrite -E in hc.
exact/gk3chS/IH.
Qed.

(* Height-preserving removal of a compound right formula [c] from a
   sequent whose sides contain [LA] and [LB], when the right rule of [c]
   is admissible for such sequents. *)
Lemma gk3ch_invR c (LA LB : seq form) n A B' B :
  compound c ->
  (forall s t m (A B : seq form), c = s ⊃ t ->
     {subset LA <= A} -> {subset LB <= B} ->
     gk3ch m (s :: A) (t :: B) -> gk3ch m.+1 A B) ->
  (forall s t m (A B : seq form), c = s ∧ t ->
     {subset LA <= A} -> {subset LB <= B} ->
     gk3ch m A (s :: B) -> gk3ch m A (t :: B) -> gk3ch m.+1 A B) ->
  (forall s t m (A B : seq form), c = s ∨ t ->
     {subset LA <= A} -> {subset LB <= B} ->
     gk3ch m A [:: s, t & B] -> gk3ch m.+1 A B) ->
  gk3ch n A B' -> {subset B' <= c :: B} -> {subset LA <= A} ->
  {subset LB <= B} -> gk3ch n A B.
Proof.
move=> hc pImp pAnd pOr H; elim: H B => {n A B'} [A B' k Ha Hb|A B' Hb|
  n A B' s t Hi _ IH1 _ IH2|n A B' s t Hi _ IH|n A B' s t Ha _ IH|
  n A B' s t Ha _ IH1 _ IH2|n A B' s t Ho _ IH1 _ IH2|n A B' s t Ho _ IH|
  n A B' s Hk Hp _|n A B' _ IH] B BB LAA LBB.
- by apply: gk3chC Ha _; case/predU1P: (BB _ Hb) => // E; rewrite -E in hc.
- exact: gk3chF.
- apply: gk3chIL Hi (IH1 _ (sub_cut BB) LAA _) (IH2 _ BB _ LBB).
    by move=> v /LBB; apply: sub_cons.
  by move=> v /LAA; apply: sub_cons.
- have H1 : gk3ch n (s :: A) (t :: B).
    apply: IH (sub_cut BB) _ _ => v; first by move=> /LAA; apply: sub_cons.
    by move=> /LBB; apply: sub_cons.
  case/predU1P: (BB _ Hi) => [E|Hi']; last exact: gk3chIR Hi' H1.
  exact: pImp (esym E) LAA LBB H1.
- apply: gk3chAL Ha (IH _ BB _ LBB) => v /LAA.
  by move=> /sub_cons /sub_cons.
- have H1 : gk3ch n A (s :: B).
    by apply: IH1 (sub_cut BB) LAA _ => v /LBB; apply: sub_cons.
  have H2 : gk3ch n A (t :: B).
    by apply: IH2 (sub_cut BB) LAA _ => v /LBB; apply: sub_cons.
  case/predU1P: (BB _ Ha) => [E|Ha']; last exact: gk3chAR Ha' H1 H2.
  exact: pAnd (esym E) LAA LBB H1 H2.
- by apply: gk3chOL Ho (IH1 _ BB _ LBB) (IH2 _ BB _ LBB) => v /LAA;
    apply: sub_cons.
- have H1 : gk3ch n A [:: s, t & B].
    by apply: IH (sub_cut (sub_cut BB)) LAA _ => v /LBB /sub_cons /sub_cons.
  case/predU1P: (BB _ Ho) => [E|Ho']; last exact: gk3chOR Ho' H1.
  exact: pOr (esym E) LAA LBB H1.
- by apply: gk3chKI Hp; case/predU1P: (BB _ Hk) => // E; rewrite -E in hc.
exact/gk3chS/IH.
Qed.

(* Height-preserving inversion of the left implication rule, left
   premise. *)
Lemma inversionIL h s t A B : s \in B -> gk3ch h (s ⊃ t :: A) B -> gk3ch h A B.
Proof.
move=> sB H; apply: (gk3ch_invL (c := s ⊃ t) (LA := [::]) (LB := [:: s])) H
  (fun _ => id) _ _ => //.
- move=> _ _ m A' B' [<- _] _ LB H _; apply/gk3chS/(gk3chW H (fun _ => id)).
  by move=> v; rewrite inE => /predU1P[->|//]; apply/LB/mem_head.
by move=> v; rewrite inE => /eqP->.
Qed.

(* Height-preserving inversion of the left implication rule, right
   premise. *)
Lemma inversionIL2 h s t A B : t \in A -> gk3ch h (s ⊃ t :: A) B ->
  gk3ch h A B.
Proof.
move=> tA H; apply: (gk3ch_invL (c := s ⊃ t) (LA := [:: t]) (LB := [::])) H
  (fun _ => id) _ _ => //.
- move=> _ _ m A' B' [_ <-] LA _ _ H; apply/gk3chS/(gk3chW H _ (fun _ => id)).
  by move=> v; rewrite inE => /predU1P[->|//]; apply/LA/mem_head.
by move=> v; rewrite inE => /eqP->.
Qed.

(* Height-preserving inversion of the left conjunction rule. *)
Lemma inversionAL h s t A B : s \in A -> t \in A ->
  gk3ch h (s ∧ t :: A) B -> gk3ch h A B.
Proof.
move=> sA tA H.
apply: (gk3ch_invL (c := s ∧ t) (LA := [:: s; t]) (LB := [::])) H
  (fun _ => id) _ _ => //.
- move=> _ _ m A' B' [<- <-] LA _ H; apply/gk3chS/(gk3chW H _ (fun _ => id)).
  by move=> v; rewrite !inE => /or3P[/eqP->|/eqP->|//]; apply: LA;
    rewrite !inE eqxx ?orbT.
by move=> v; rewrite !inE => /orP[] /eqP->.
Qed.

(* Height-preserving inversion of the right disjunction rule. *)
Lemma inversionOR h s t A B : s \in B -> t \in B ->
  gk3ch h A (s ∨ t :: B) -> gk3ch h A B.
Proof.
move=> sB tB H.
apply: (gk3ch_invR (c := s ∨ t) (LA := [::]) (LB := [:: s; t])) H
  (fun _ => id) _ _ => //.
- move=> _ _ m A' B' [<- <-] _ LB H; apply/gk3chS/(gk3chW H (fun _ => id)).
  by move=> v; rewrite !inE => /or3P[/eqP->|/eqP->|//]; apply: LB;
    rewrite !inE eqxx ?orbT.
by move=> v; rewrite !inE => /orP[] /eqP->.
Qed.

(* Height-preserving inversion of the left disjunction rule, left
   premise. *)
Lemma inversionOL1 h s t A B : s \in A -> gk3ch h (s ∨ t :: A) B ->
  gk3ch h A B.
Proof.
move=> sA H; apply: (gk3ch_invL (c := s ∨ t) (LA := [:: s]) (LB := [::])) H
  (fun _ => id) _ _ => //.
- move=> _ _ m A' B' [<- _] LA _ H _; apply/gk3chS/(gk3chW H _ (fun _ => id)).
  by move=> v; rewrite inE => /predU1P[->|//]; apply/LA/mem_head.
by move=> v; rewrite inE => /eqP->.
Qed.

(* Height-preserving inversion of the left disjunction rule, right
   premise. *)
Lemma inversionOL2 h s t A B : t \in A -> gk3ch h (s ∨ t :: A) B ->
  gk3ch h A B.
Proof.
move=> tA H; apply: (gk3ch_invL (c := s ∨ t) (LA := [:: t]) (LB := [::])) H
  (fun _ => id) _ _ => //.
- move=> _ _ m A' B' [_ <-] LA _ _ H; apply/gk3chS/(gk3chW H _ (fun _ => id)).
  by move=> v; rewrite inE => /predU1P[->|//]; apply/LA/mem_head.
by move=> v; rewrite inE => /eqP->.
Qed.

(* Inclusions between explicit extensions of a context. *)
Local Ltac subs := let v := fresh "v" in move=> v; rewrite ?inE;
  repeat (case/orP; first by move/eqP->; rewrite ?eqxx ?orbT);
  first [by move/eqP->; rewrite ?eqxx ?orbT | by move=> ->; rewrite ?orbT].

(* Height-free versions of a height-preserving transformation. *)
Lemma gk3c_hp A B A' B' :
  (forall h, gk3ch h A B -> gk3ch h A' B') -> gk3c A B -> gk3c A' B'.
Proof. by move=> HP /gk3_height[h /HP H]; apply/gk3_height; exists h. Qed.

Definition cut_for s :=
  forall A B, gk3c A (s :: B) -> gk3c (s :: A) B -> gk3c A B.

(* A left formula [K s] can be cut against a derivation of [s] from the
   unboxed context, when [s] can be cut. *)
Lemma cut_K s A2 B : cut_for s -> gk3c A2 B ->
  forall A, {subset A2 <= K s :: A} -> gk3c (remNotK A) [:: s] -> gk3c A B.
Proof.
move=> cs H; elim: H => {A2 B} [A2 B k Ha Hb|A2 B Hb|A2 B u t Hi _ IH1 _ IH2|
  A2 B u t Hi _ IH|A2 B u t Ha _ IH|A2 B u t Ha _ IH1 _ IH2|
  A2 B u t Ho _ IH1 _ IH2|A2 B u t Ho _ IH|A2 B u Hk Hp _] A AA R.
- by apply: gk3cC Hb; case/predU1P: (AA _ Ha).
- by apply: gk3cF; case/predU1P: (AA _ Hb).
- have Hi' : u ⊃ t \in A by case/predU1P: (AA _ Hi).
  apply: gk3cIL Hi' (IH1 _ AA R) (IH2 _ (sub_cut AA) _).
  by apply: (gk3_monol R); apply/remNotK_subset/sub_cons.
- apply: gk3cIR Hi (IH _ (sub_cut AA) _).
  by apply: (gk3_monol R); apply/remNotK_subset/sub_cons.
- have Ha' : u ∧ t \in A by case/predU1P: (AA _ Ha).
  apply: gk3cAL Ha' (IH _ (sub_cut (sub_cut AA)) _).
  by apply: (gk3_monol R); apply/remNotK_subset => v /sub_cons /sub_cons.
- exact: gk3cAR Ha (IH1 _ AA R) (IH2 _ AA R).
- have Ho' : u ∨ t \in A by case/predU1P: (AA _ Ho).
  apply: gk3cOL Ho' (IH1 _ (sub_cut AA) _) (IH2 _ (sub_cut AA) _);
    by apply: (gk3_monol R); apply/remNotK_subset/sub_cons.
- exact: gk3cOR Ho (IH _ AA R).
apply: gk3cKI Hk (cs _ _ (gk3_monor R _) (gk3_monol Hp _)); first by subs.
move=> v; rewrite !remNotK_in_iff => /AA; rewrite !inE remNotK_in_iff.
by case/predU1P=> [[->]|->]; rewrite ?eqxx ?orbT.
Qed.

(* Cut on a formula whose immediate subformulas can be cut. *)
Lemma cut_step s : (forall u, u \in subf s -> cut_for u) -> cut_for s.
Proof.
move=> IHs A B1 H; move Es: (s :: B1) => B in H.
suff : forall B', {subset B <= s :: B'} -> gk3c (s :: A) B' -> gk3c A B'.
  by apply; rewrite -Es.
elim: H {B1 Es} => {A B} [A B k Ha Hb|A B Hb|A B u t Hi _ IH1 _ IH2|
  A B u t Hi _ IH|A B u t Ha _ IH|A B u t Ha _ IH1 _ IH2|
  A B u t Ho _ IH1 _ IH2|A B u t Ho _ IH|A B u Hk Hp _] B' BB H2.
- case/predU1P: (BB _ Hb) => [Es|Hb']; last exact: gk3cC Ha Hb'.
  by apply: (gk3_monol H2); rewrite -Es => v /predU1P[->|].
- exact: gk3cF.
- by apply: gk3cIL Hi (IH1 _ (sub_cut BB) (gk3_monor H2 _))
    (IH2 _ BB (gk3_monol H2 _)); subs.
- have H : gk3c (u :: A) (t :: B').
    by apply: IH (sub_cut BB) (gk3cW H2 _ _); subs.
  case/predU1P: (BB _ Hi) => [Es|Hi']; last exact: gk3cIR Hi' H.
  have cu : cut_for u by apply: IHs; rewrite -Es mem_head.
  have ct : cut_for t by apply: IHs; rewrite -Es !inE eqxx orbT.
  have Y : gk3c A (u :: B').
    have W : gk3c (s :: A) (u :: B') by apply: (gk3_monor H2); subs.
    by apply: gk3c_hp W; rewrite -Es => h; apply: inversionIL (mem_head _ _).
  have Z : gk3c (t :: A) B'.
    have W : gk3c [:: s, t & A] B' by apply: (gk3_monol H2); subs.
    by apply: gk3c_hp W; rewrite -Es => h; apply: inversionIL2 (mem_head _ _).
  by apply: ct _ Z; apply: cu _ H; apply: (gk3_monor Y); subs.
- by apply: gk3cAL Ha (IH _ BB _); apply: (gk3_monol H2); subs.
- have H1 : gk3c A (u :: B').
    by apply: IH1 (sub_cut BB) _; apply: (gk3_monor H2); subs.
  have H3 : gk3c A (t :: B').
    by apply: IH2 (sub_cut BB) _; apply: (gk3_monor H2); subs.
  case/predU1P: (BB _ Ha) => [Es|Ha']; last exact: gk3cAR Ha' H1 H3.
  have cu : cut_for u by apply: IHs; rewrite -Es mem_head.
  have ct : cut_for t by apply: IHs; rewrite -Es !inE eqxx orbT.
  have Z : gk3c [:: u, t & A] B'.
    have W : gk3c [:: s, u, t & A] B' by apply: (gk3_monol H2); subs.
    by apply: gk3c_hp W; rewrite -Es => h; apply: inversionAL;
      rewrite !inE eqxx ?orbT.
  have Zu : gk3c (u :: A) B'.
    apply: ct; first by apply: (gk3_monol H3); subs.
    by apply: (gk3_monol Z); subs.
  exact: cu H1 Zu.
- by apply: gk3cOL Ho (IH1 _ BB _) (IH2 _ BB _); apply: (gk3_monol H2); subs.
- have H : gk3c A [:: u, t & B'].
    by apply: IH (sub_cut (sub_cut BB)) _; apply: (gk3_monor H2); subs.
  case/predU1P: (BB _ Ho) => [Es|Ho']; last exact: gk3cOR Ho' H.
  have cu : cut_for u by apply: IHs; rewrite -Es mem_head.
  have ct : cut_for t by apply: IHs; rewrite -Es !inE eqxx orbT.
  have X1 : gk3c (u :: A) B'.
    have W : gk3c [:: s, u & A] B' by apply: (gk3_monol H2); subs.
    by apply: gk3c_hp W; rewrite -Es => h; apply: inversionOL1 (mem_head _ _).
  have X2 : gk3c (t :: A) B'.
    have W : gk3c [:: s, t & A] B' by apply: (gk3_monol H2); subs.
    by apply: gk3c_hp W; rewrite -Es => h; apply: inversionOL2 (mem_head _ _).
  apply: cu _ X1; apply: ct; first by apply: (gk3_monor H); subs.
  by apply: (gk3_monor X2); subs.
case/predU1P: (BB _ Hk) => [Es|Hk']; last exact: gk3cKI Hk' Hp.
have cu : cut_for u by apply: IHs; rewrite -Es mem_head.
by apply: cut_K cu H2 _ _ Hp; rewrite Es.
Qed.

(* Cut elimination for K. *)
Lemma cutElimination A B s : gk3c A (s :: B) -> gk3c (s :: A) B -> gk3c A B.
Proof.
elim: s A B => [a IH|a IHa b IHb|a IHa b IHb|a IHa b IHb||k];
  apply: cut_step => u //=; rewrite !inE; first by move=> /eqP->.
all: by case/orP=> /eqP->.
Qed.

Section DecidabilityK.

Variables (A0 B0 : seq form).

Definition Uc := scl (A0 ++ B0).

Local Notation T := (seq_sub Uc).
Local Notation rep := (rep Uc).
Local Notation ctx := (ctx (U := Uc)).

Definition goalc := ({set T} * {set T})%type.

Implicit Types (X : {set goalc}).

Definition stepc X (g : goalc) :=
  let: (A, B) := g in
  [exists u in A, (u \in B) ||
      match val u with
      | Bot => true
      | Imp s t => ((A, rep (s :: ctx B)) \in X) &&
                   ((rep (t :: ctx A), B) \in X)
      | And s t => (rep [:: s, t & ctx A], B) \in X
      | Or s t => ((rep (s :: ctx A), B) \in X) &&
                  ((rep (t :: ctx A), B) \in X)
      | _ => false
      end] ||
  [exists u in B,
      match val u with
      | Imp s t => (rep (s :: ctx A), rep (t :: ctx B)) \in X
      | And s t => ((A, rep (s :: ctx B)) \in X) &&
                   ((A, rep (t :: ctx B)) \in X)
      | Or s t => (A, rep [:: s, t & ctx B]) \in X
      | K s => (rep (remNotK (ctx A)), rep [:: s]) \in X
      | _ => false
      end].

Definition Lambdac := fixset (fun X => [set g | stepc X g]).

(* The step function is monotone. *)
Lemma stepc_mono :
  {homo (fun X => [set g | stepc X g]) : X Y / X \subset Y}.
Proof.
move=> X Y /subsetP XY; apply/subsetP => -[A B]; rewrite !inE /=.
case/orP=> /existsP[u /andP[uA H]]; apply/orP; [left|right];
  apply/existsP; exists u; rewrite uA /=.
  case/orP: H => [->//|]; case: (val u) => //= [a b /andP[/XY-> /XY->]|
    a b /XY->|a b /andP[/XY-> /XY->]|]; by rewrite orbT.
by case: (val u) H => //= [a /XY|a b /XY|a b /andP[/XY-> /XY->]|a b /XY].
Qed.

(* Goals of the fixed point are derivable sequents. *)
Lemma lambdac_gk3c (A B : {set T}) : (A, B) \in Lambdac -> gk3c (ctx A) (ctx B).
Proof.
case/fix_order_proof=> n; elim: n A B => [|n IH] A B; first by rewrite inE.
rewrite /= inE; set X := iter n _ _.
have IHr L1 L2 : (rep L1, rep L2) \in X -> gk3c L1 L2.
  by move=> /IH /gk3cW; apply; apply: ctx_rep.
have IHl L1 : (rep L1, B) \in X -> gk3c L1 (ctx B).
  by move=> /IH /gk3cW; apply=> //; apply: ctx_rep.
have IHg L2 : (A, rep L2) \in X -> gk3c (ctx A) L2.
  by move=> /IH /gk3cW; apply=> //; apply: ctx_rep.
case/orP=> /existsP[u /andP[uA H]]; rewrite -mem_ctx in uA.
  case/orP: H => [uB|]; first by apply: gk3cA uA _; rewrite mem_ctx.
  case E: (val u) uA => [a|a b|a b|a b||k] uA //.
  - by case/andP=> /IHg Ha /IHl Hb; apply: gk3cIL uA Ha Hb.
  - by move=> /IHl; apply: gk3cAL uA.
  - by case/andP=> /IHl Ha /IHl Hb; apply: gk3cOL uA Ha Hb.
  by move=> _; apply: gk3cF.
move: H; case E: (val u) uA => [a|a b|a b|a b||k] uA //.
- by move=> /IHr; apply: gk3cKI uA.
- by move=> /IHr; apply: gk3cIR uA.
- by case/andP=> /IHg Ha /IHg Hb; apply: gk3cAR uA Ha Hb.
by move=> /IHg; apply: gk3cOR uA.
Qed.

(* The immediate subformulas of an element of [Uc] are in [Uc]. *)
Lemma subfUc s : s \in Uc -> {subset subf s <= Uc}.
Proof. exact: scl_closed. Qed.

(* Unboxing the context of the representation of a context of [Uc]. *)
Lemma rep_remNotK_ctx G : {subset G <= Uc} ->
  rep (remNotK (ctx (rep G))) = rep (remNotK G).
Proof. by move=> GU; apply: rep_eq => v; rewrite !remNotK_in_iff ctx_repE. Qed.

(* Derivable sequents over [Uc] are goals of the fixed point. *)
Lemma gk3c_lambdac A B : {subset A <= Uc} -> {subset B <= Uc} -> gk3c A B ->
  (rep A, rep B) \in Lambdac.
Proof.
move=> + + H; elim: H => {A B} [A B k Ha Hb|A B Hb|A B s t Hi _ IH1 _ IH2|
  A B s t Hi _ IH|A B s t Ha _ IH|A B s t Ha _ IH1 _ IH2|
  A B s t Ho _ IH1 _ IH2|A B s t Ho _ IH|A B s Hk _ IH] AU BU;
  rewrite /Lambdac -(fixsetK stepc_mono) inE /= -/Lambdac.
- apply/orP; left; apply/existsP; exists (SeqSub (AU _ Ha)).
  by rewrite !inE Ha Hb.
- apply/orP; left; apply/existsP; exists (SeqSub (AU _ Hb)).
  by rewrite !inE Hb /= orbT.
- have /subfUc sub := AU _ Hi.
  have sU : s \in Uc by apply/sub/mem_head.
  have tU : t \in Uc by apply: sub; rewrite !inE eqxx orbT.
  apply/orP; left; apply/existsP; exists (SeqSub (AU _ Hi)).
  rewrite inE Hi /= (rep_cat_ctx [:: s] BU) (rep_cat_ctx [:: t] AU).
  apply/orP; right; apply/andP; split.
    by apply: IH1 => // v; rewrite inE => /predU1P[->|/BU].
  by apply: IH2 => // v; rewrite inE => /predU1P[->|/AU].
- have /subfUc sub := BU _ Hi.
  have sU : s \in Uc by apply/sub/mem_head.
  have tU : t \in Uc by apply: sub; rewrite !inE eqxx orbT.
  apply/orP; right; apply/existsP; exists (SeqSub (BU _ Hi)).
  rewrite inE Hi /= (rep_cat_ctx [:: s] AU) (rep_cat_ctx [:: t] BU).
  by apply: IH => v; rewrite inE => /predU1P[->//|]; [apply: AU|apply: BU].
- have /subfUc sub := AU _ Ha.
  apply/orP; left; apply/existsP; exists (SeqSub (AU _ Ha)).
  rewrite inE Ha /= (rep_cat_ctx [:: s; t] AU); apply/orP; right.
  by apply: IH => // v; rewrite !inE => /or3P[/eqP->|/eqP->|/AU//];
    apply: sub; rewrite !inE eqxx ?orbT.
- have /subfUc sub := BU _ Ha.
  apply/orP; right; apply/existsP; exists (SeqSub (BU _ Ha)).
  rewrite inE Ha /= (rep_cat_ctx [:: s] BU) (rep_cat_ctx [:: t] BU).
  apply/andP; split; [apply: IH1|apply: IH2] => // v;
    rewrite inE => /predU1P[->|/BU//]; apply: sub;
    by rewrite !inE eqxx ?orbT.
- have /subfUc sub := AU _ Ho.
  apply/orP; left; apply/existsP; exists (SeqSub (AU _ Ho)).
  rewrite inE Ho /= (rep_cat_ctx [:: s] AU) (rep_cat_ctx [:: t] AU).
  apply/orP; right; apply/andP; split; [apply: IH1|apply: IH2] => // v;
    rewrite inE => /predU1P[->|/AU//]; apply: sub;
    by rewrite !inE eqxx ?orbT.
- have /subfUc sub := BU _ Ho.
  apply/orP; right; apply/existsP; exists (SeqSub (BU _ Ho)).
  rewrite inE Ho /= (rep_cat_ctx [:: s; t] BU).
  by apply: IH => // v; rewrite !inE => /or3P[/eqP->|/eqP->|/BU//];
    apply: sub; rewrite !inE eqxx ?orbT.
have /subfUc sub := BU _ Hk.
apply/orP; right; apply/existsP; exists (SeqSub (BU _ Hk)).
rewrite inE Hk /= (rep_remNotK_ctx AU).
apply: IH => v; last by rewrite inE => /eqP->; apply/sub/mem_head.
rewrite remNotK_in_iff => /AU /subfUc; apply; exact: mem_head.
Qed.

End DecidabilityK.

Definition gk3cb A B := (rep (Uc A B) A, rep (Uc A B) B) \in Lambdac A B.

(* The sequent calculus for K is decidable. *)
Lemma gk3cP A B : reflect (gk3c A B) (gk3cb A B).
Proof.
have AU : {subset A <= Uc A B} by apply: scl_incl => v vA; rewrite mem_cat vA.
have BU : {subset B <= Uc A B}.
  by apply: scl_incl => v vB; rewrite mem_cat vB orbT.
apply: (iffP idP) => [/lambdac_gk3c /gk3cW|/gk3c_lambdac]; last exact.
by apply; apply: ctx_rep.
Qed.

(* Derivability in the sequent calculus for K is decidable. *)
Lemma gk3c_dec A B : decidable (gk3c A B).
Proof. exact: decP (gk3cP A B). Qed.

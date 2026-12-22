(* The classical modal logic K: the multiset calculus G3K of Negri and von
   Plato, its structural properties, inversion and cut elimination, and
   its agreement with the set calculus [gk3c]; generic structural
   properties of multi-succedent calculi.

   Transcription in mathcomp style of the files permutationSCforK.v and
   structuralProperties.v (second half) of C. Hagemeier and D. Kirst,
   "Constructive and Mechanised Meta-Theory of IEL and Similar Modal
   Logics" (Coq development, github uds-psl/intuitionistic-epistemic-logic,
   branch extension).  Private comparison copy, not to be published.

   The multiset calculus is a rule table on iel_rules.v: it uses the
   rules of [gk3c] (iel_gk3c.v, a genuine dependency: the two calculi are
   compared), each applied to a focused principal formula that is removed
   from its side in the premises.  It is shown to be [gk3ch] at the same
   height; its structural properties, inversion lemmas and cut
   elimination then come from there.

   Definitions:
           focus g == the formulas of the sequent g, tagged by their side
      fshapes g f == the rules of the focused formula f
      unfocus f g == g without the focused formula f
         lkh n A B == the multiset calculus with heights at most n
            lk A B == the multiset calculus *)

From mathcomp Require Import all_boot.
From Meson Require Import iel_forms iel_rules iel_gk3c.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Implicit Types (A B C D L : seq form) (a b c : form).

Section ClassicalProperties.

Variable ent : nat -> seq form -> seq form -> Prop.

Definition structLeftWeakening :=
  forall h A B a, ent h A B -> ent h (a :: A) B.
Definition structRightWeakening :=
  forall h A B a, ent h A B -> ent h A (a :: B).
Definition structLeftContraction :=
  forall h A B a, ent h [:: a, a & A] B -> ent h (a :: A) B.
Definition structRightContraction :=
  forall h A B a, ent h A [:: a, a & B] -> ent h A (a :: B).
Definition PermutationExchange := forall h A A' B B',
  ent h A B -> perm_eq A A' -> perm_eq B B' -> ent h A' B'.
Definition Weak := forall h A B A' B',
  {subset A <= A'} -> {subset B <= B'} -> ent h A B -> ent h A' B'.
Definition Contraction := forall A A' B B' h,
  ent h A B -> A =i A' -> B =i B' -> ent h A' B'.

End ClassicalProperties.

(* Moving an element of a context to the front. *)
Lemma perm_front (C A : seq form) a : a \in A ->
  perm_eq (C ++ A) (a :: C ++ rem a A).
Proof.
move=> aA; apply: perm_trans (_ : perm_eq _ (C ++ a :: rem a A)) _.
  by rewrite perm_cat2l perm_to_rem.
by rewrite -cat1s perm_catCA.
Qed.

Section LeftProperties.

Variable ent : nat -> seq form -> seq form -> Prop.
Hypotheses (slW : structLeftWeakening ent) (slC : structLeftContraction ent)
  (pe : PermutationExchange ent).

(* Duplicates on the left can be removed and added. *)
Lemma undupL h C A B : ent h (C ++ A) B <-> ent h (C ++ undup A) B.
Proof.
elim: A C => [//|a A IH] C /=; case: ifP => aA; last first.
  by rewrite -!cat_rcons; apply: IH.
have p1 : perm_eq (C ++ a :: A) [:: a, a & C ++ rem a A].
  by rewrite -cat1s perm_catCA /= perm_cons perm_front.
have p2 : perm_eq (a :: C ++ rem a A) (C ++ A) by rewrite perm_sym perm_front.
have p3 : perm_eq (a :: C ++ A) (C ++ a :: A) by rewrite -cat1s perm_catCA.
split=> [H|/IH H].
  by apply/IH; apply: pe (slC (pe H p1 (perm_refl _))) p2 (perm_refl _).
exact: pe (slW a H) p3 (perm_refl _).
Qed.

(* Weakening by a list on the left. *)
Lemma appendWeakeningLeft n A1 A2 B : ent n A1 B -> ent n (A1 ++ A2) B.
Proof.
elim: A2 => [|a A2 IH H]; first by rewrite cats0.
apply: pe (slW a (IH H)) _ (perm_refl _).
by rewrite -cat1s perm_catCA.
Qed.

End LeftProperties.

Section UsableContraction.

Variable ent : nat -> seq form -> seq form -> Prop.
Hypotheses (srW : structRightWeakening ent) (slW : structLeftWeakening ent)
  (slC : structLeftContraction ent) (srC : structRightContraction ent)
  (pe : PermutationExchange ent).

(* The calculus with the two sides exchanged. *)
Let ent' h A B := ent h B A.

Let slW' : structLeftWeakening ent'. Proof. by move=> h A B a; apply: srW. Qed.
Let slC' : structLeftContraction ent'. Proof. by move=> h A B a; apply: srC. Qed.
Let pe' : PermutationExchange ent'.
Proof. by move=> h A A' B B' H pA pB; apply: pe H pB pA. Qed.

(* Duplicates on the right can be removed and added. *)
Lemma undupR h A C B : ent h A (C ++ B) <-> ent h A (C ++ undup B).
Proof. exact: (undupL slW' slC' pe' h C B A). Qed.

(* Removing duplicates on the right. *)
Lemma provToUndupRight h A B : ent h A B -> ent h A (undup B).
Proof. exact: (undupR h A [::] B).1. Qed.

(* Removing duplicates on the left. *)
Lemma ProvToUndupL h A B : ent h A B -> ent h (undup A) B.
Proof. exact: (undupL slW slC pe h [::] A B).1. Qed.

(* Adding duplicates on the left. *)
Lemma UndupToProvL h A B : ent h (undup A) B -> ent h A B.
Proof. exact: (undupL slW slC pe h [::] A B).2. Qed.

(* Adding duplicates on the right. *)
Lemma UndupToProvR h A B : ent h A (undup B) -> ent h A B.
Proof. exact: (undupR h A [::] B).2. Qed.

(* Derivability only depends on the duplicate-free sides. *)
Lemma undup_prove A B h : ent h A B <-> ent h (undup A) (undup B).
Proof.
split=> [/ProvToUndupL/provToUndupRight|/UndupToProvL/UndupToProvR] //.
Qed.

(* Weakening by a list on the right. *)
Lemma appendWeakeningRight n A B1 B2 : ent n A B1 -> ent n A (B1 ++ B2).
Proof. exact: (@appendWeakeningLeft ent' slW' pe' n B1 B2 A). Qed.

(* A duplicate-free part of a duplicate-free list is a prefix up to
   permutation. *)
Lemma undupIncl A A' : {subset A <= A'} -> uniq A -> uniq A' ->
  perm_eq A' (A ++ [seq x <- A' | x \notin A]).
Proof.
move=> AA uA uA'; rewrite perm_sym.
have /permEl := perm_filterC (mem A) A'; apply: perm_trans.
apply: perm_cat => //; apply: uniq_perm => //; first exact: filter_uniq.
by move=> v; rewrite mem_filter /=; case vA: (v \in A) => //=; rewrite AA.
Qed.

(* Weakening. *)
Lemma Weakening : Weak ent.
Proof.
move=> h A B A' B' AA BB /undup_prove H; apply/undup_prove.
have pA := undupIncl (A := undup A) (A' := undup A') _ (undup_uniq _)
  (undup_uniq _).
have pB := undupIncl (A := undup B) (A' := undup B') _ (undup_uniq _)
  (undup_uniq _).
apply: pe (appendWeakeningRight _ (appendWeakeningLeft slW pe _ H)) _ _.
- by rewrite perm_sym; apply: pA => v; rewrite !mem_undup => /AA.
by rewrite perm_sym; apply: pB => v; rewrite !mem_undup => /BB.
Qed.

(* Contraction: derivability only depends on the sets of formulas. *)
Lemma contraction : Contraction ent.
Proof.
move=> A A' B B' h H EA EB.
by apply: Weakening H => v; rewrite ?EA ?EB.
Qed.

End UsableContraction.

(* The multiset calculus as a rule table: the rules are those of
   [gk3c], each applied to a focused principal formula, which is removed
   from its side in the premises. *)
Definition focus (g : seq form * seq form) : seq (form * bool) :=
  [seq (a, true) | a <- g.1] ++ [seq (b, false) | b <- g.2].

Definition fshapes (g : seq form * seq form) (f : form * bool) :=
  if f.2 then kleft g.2 f.1 else kright f.1.

Definition unfocus (f : form * bool) (g : seq form * seq form) :=
  if f.2 then (rem f.1 g.1, g.2) else (g.1, rem f.1 g.2).

Definition lprem := ((form * bool) * kprem)%type.

Definition lshapes g : seq (seq lprem) :=
  flatten [seq map (map (pair f)) (fshapes g f) | f <- focus g].

Definition linst g (p : lprem) := kinst (unfocus p.1 g) p.2.

Local Notation lprems := (rprems lshapes linst).

Definition lkh n A B := derivh lprems n (A, B).
Definition lk A B := exists d, lkh d A B.

Local Notation kprems := (rprems kshapes kinst).

(* The rules of a focused formula are rules of [gk3c]. *)
Lemma focus_kshapes g f sh : f \in focus g -> sh \in fshapes g f ->
  sh \in kshapes g.
Proof.
case: g => A B; rewrite mem_cat.
by case/orP=> /mapP[a aA ->]; [apply: kL|apply: kR].
Qed.

(* Each rule of [gk3c] has a principal formula. *)
Lemma kshapes_focus g sh : sh \in kshapes g ->
  exists2 f, f \in focus g & sh \in fshapes g f.
Proof.
rewrite mem_cat; case/orP=> /flatten_mapP[a aA Ha].
  by exists (a, true); rewrite // mem_cat map_f.
by exists (a, false); rewrite // mem_cat map_f ?orbT.
Qed.

(* A premise keeps the context, and then its principal formula is
   compound, or it is the premise of the K rule. *)
Lemma fshapes_prem g f sh p : sh \in fshapes g f -> p \in sh ->
  if p.2 then compound f.1 else ~~ f.2 && ~~ compound f.1.
Proof.
case: f => -[s|s t|s t|s t||k] [] /=; rewrite ?inE //.
all: case: p => [[L1 L2] []] //=; rewrite /fshapes /=.
all: try case: ifP => _; rewrite ?inE //.
all: by move=> /eqP->; rewrite ?inE ?xpair_eqE ?andbF ?orbF.
Qed.

(* A compound focused formula has one rule. *)
Lemma fshapes_one g f sh sh' : compound f.1 -> sh \in fshapes g f ->
  sh' \in kshapes (if f.2 then [:: f.1] else [::],
                   if f.2 then [::] else [:: f.1]) ->
  sh' = sh.
Proof.
case: f => -[s|s t|s t|s t||k] [] //=; rewrite /kshapes /fshapes /= ?cats0.
all: by rewrite !inE => _ /eqP-> /eqP->.
Qed.

(* Removing the principal formula of a rule from a premise preserves
   the height. *)
Lemma unfocus_inv n g f sh p : f \in focus g -> sh \in fshapes g f ->
  p \in sh -> derivh kprems n (kinst g p) ->
  derivh kprems n (kinst (unfocus f g) p).
Proof.
case: g f p => A B [c l] [[L1 L2] b] fg shf ps H.
have := fshapes_prem shf ps; case: b ps H => /= ps H; last first.
  by case: l {fg shf} => // _; rewrite /unfocus /=.
move=> cc; have one := @fshapes_one _ (c, l) _ _ cc shf.
have cAB : c \in if l then A else B.
  by move: fg; rewrite mem_cat; case/orP=> /mapP[x xA [-> ->]].
apply: (gk3ch_inv (CA := if l then [:: c] else [::])
  (CB := if l then [::] else [:: c]) (LA := L1) (LB := L2)) H _ _ _ _.
- by case: l {one cAB fg shf}; rewrite /= cc.
- by move=> sh' /one ->; exists (L1, L2, true) => //; split.
all: rewrite /unfocus /=; try by move=> v vL; rewrite mem_cat vL.
all: case: l {one fg shf} cAB => /= cAB v; rewrite !mem_cat ?inE //.
all: rewrite mem_cat (perm_mem (perm_to_rem cAB)) inE.
all: by case/or3P=> ->; rewrite ?orbT.
Qed.

(* Derivations of the multiset calculus are derivations of the set
   calculus of the same height. *)
Lemma lkh_gk3ch n g : derivh lprems n g -> derivh kprems n g.
Proof.
elim: n g => [|n IH] g /ruleE[_ /flatten_mapP[f fg /mapP[sh shf ->]]].
  by case: sh shf => // shf _; apply/ruleh0/(focus_kshapes fg shf).
move=> /allpP H; apply: (ruleh (focus_kshapes fg shf)); apply/allpP => p ps.
apply: derivh_lift liftable_sub2 _ (IH _ (H _ (map_f _ ps))).
apply: kinst_sub; case: f {fg shf H} => c [];
  by split=> v //=; apply: mem_rem.
Qed.

(* Derivations of the set calculus are derivations of the multiset
   calculus of the same height. *)
Lemma gk3ch_lkh n g : derivh kprems n g -> derivh lprems n g.
Proof.
elim: n g => [|n IH] g /ruleE[sh /kshapes_focus[f fg shf]].
  move=> sh0; apply: ruleh0; apply/flatten_mapP; exists f => //.
  by rewrite -[[::]]/(map (pair f) [::]) -sh0 map_f.
move=> /allpP H; apply: (ruleh (sh := map (pair f) sh)).
  by apply/flatten_mapP; exists f => //; apply: map_f.
apply/allpP => _ /mapP[p ps ->]; apply/IH.
exact: unfocus_inv fg shf ps (H _ ps).
Qed.

(* The multiset calculus with heights is the set calculus with heights. *)
Lemma lkh_iff n A B : lkh n A B <-> gk3ch n A B.
Proof. by split=> [/lkh_gk3ch|/gk3ch_lkh]. Qed.

(* The multiset calculus is the set calculus. *)
Lemma gk3c_equi_lk A B : lk A B <-> gk3c A B.
Proof.
split=> [[n /lkh_iff H]|/gk3_height[n /lkh_iff H]]; last by exists n.
by apply/gk3_height; exists n.
Qed.

(* Heights can be raised. *)
Lemma multiStep n m A B : lkh n A B -> n <= m -> lkh m A B.
Proof. by move=> H nm; apply: derivh_leq nm H. Qed.

(* Derivability with heights only depends on the sets of formulas. *)
Lemma lkh_sub n A B A' B' : lkh n A B -> {subset A <= A'} ->
  {subset B <= B'} -> lkh n A' B'.
Proof. by move=> /lkh_iff H AA BB; apply/lkh_iff/(gk3chW H). Qed.

(* Permutation of both sides preserves derivations and heights. *)
Lemma lkPerm n B A : lkh n A B -> forall B' A', perm_eq A A' ->
  perm_eq B B' -> lkh n A' B'.
Proof.
by move=> H B' A' /perm_mem EA /perm_mem EB; apply: (lkh_sub H) => v;
  rewrite ?EA ?EB.
Qed.

(* Weakening on the left preserves heights. *)
Lemma leftWeakening A B w n : lkh n A B -> lkh n (w :: A) B.
Proof. by move=> H; apply: (lkh_sub H) => // v vA; rewrite inE vA orbT. Qed.

(* Weakening on the right preserves heights. *)
Lemma rightWeakening A B w n : lkh n A B -> lkh n A (w :: B).
Proof. by move=> H; apply: (lkh_sub H) => // v vB; rewrite inE vB orbT. Qed.

(* The rules, with the principal formula in front. *)
Lemma lkhA n k A B : Var k \in A -> Var k \in B -> lkh n A B.
Proof.
move=> Ha Hb; apply: (derivh_leq (leq0n n)); apply: ruleh0.
apply/flatten_mapP; exists (Var k, true); first by rewrite mem_cat map_f.
by rewrite /fshapes /= Hb.
Qed.

Lemma lkhB n A B : ⊥ \in A -> lkh n A B.
Proof.
move=> Hb; apply: (derivh_leq (leq0n n)); apply: ruleh0.
by apply/flatten_mapP; exists (⊥, true); rewrite ?mem_cat ?map_f.
Qed.

(* A rule applied to a focused formula. *)
Lemma lkh_rule n g f sh : f \in focus g -> sh \in fshapes g f ->
  allp (fun p => derivh lprems n (kinst (unfocus f g) p)) sh ->
  derivh lprems n.+1 g.
Proof.
move=> fg shf /allpP H; apply: (ruleh (sh := map (pair f) sh)).
  by apply/flatten_mapP; exists f => //; apply: map_f.
by apply/allpP => _ /mapP[p /H Hp ->].
Qed.

Local Ltac lrule f := intros; apply: (@lkh_rule _ _ f);
  [by rewrite mem_cat; apply/orP;
      first [left; exact/map_f/mem_head|right; exact/map_f/mem_head]
  |exact: mem_head|rewrite /unfocus /= ?eqxx].

Lemma lkOIL n A B a b :
  lkh n A (a :: B) -> lkh n (b :: A) B -> lkh n.+1 (a ⊃ b :: A) B.
Proof. by lrule (a ⊃ b, true). Qed.

Lemma lkOIR n A B a b : lkh n (a :: A) (b :: B) -> lkh n.+1 A (a ⊃ b :: B).
Proof. by lrule (a ⊃ b, false). Qed.

Lemma lkOAL n A B a b : lkh n [:: a, b & A] B -> lkh n.+1 (a ∧ b :: A) B.
Proof. by lrule (a ∧ b, true). Qed.

Lemma lkOAR n A B a b :
  lkh n A (a :: B) -> lkh n A (b :: B) -> lkh n.+1 A (a ∧ b :: B).
Proof. by lrule (a ∧ b, false). Qed.

Lemma lkOOR n A B a b : lkh n A [:: a, b & B] -> lkh n.+1 A (a ∨ b :: B).
Proof. by lrule (a ∨ b, false). Qed.

Lemma lkOOL n A B a b :
  lkh n (a :: A) B -> lkh n (b :: A) B -> lkh n.+1 (a ∨ b :: A) B.
Proof. by lrule (a ∨ b, true). Qed.

Lemma lkOKI n A A'' B a :
  lkh n A [:: a] -> lkh n.+1 (map K A ++ A'') (K a :: B).
Proof.
move=> H; lrule (K a, false); split=> //; apply: (lkh_sub H) => // v vA.
by rewrite remNotK_in_iff mem_cat map_f.
Qed.

(* The two first formulas of a side can be swapped. *)
Lemma swapLeft n A B a b : lkh n [:: a, b & A] B -> lkh n [:: b, a & A] B.
Proof. by move=> H; apply: (lkh_sub H) => // v; rewrite !inE orbCA. Qed.

Lemma swapRight n A B a b : lkh n A [:: a, b & B] -> lkh n A [:: b, a & B].
Proof. by move=> H; apply: (lkh_sub H) => // v; rewrite !inE orbCA. Qed.

(* Height-preserving inversion: a premise of the rule of a compound
   formula in front follows from the conclusion. *)
Lemma lkh_inv n f A B sh p : compound f.1 ->
  sh \in fshapes (A, B) f -> p \in sh ->
  lkh n (if f.2 then f.1 :: A else A) (if f.2 then B else f.1 :: B) ->
  lkh n (kinst (A, B) p).1 (kinst (A, B) p).2.
Proof.
case: f => c l /= cc shf ps /lkh_iff H; apply/lkh_iff.
have := fshapes_prem shf ps; rewrite /= cc andbF.
case: p ps => [[L1 L2] []] //= ps _.
have fg : (c, l) \in focus (if l then (c :: A, B) else (A, c :: B)).
  by case: l {H shf}; rewrite mem_cat map_f ?mem_head ?orbT.
have shf' : sh \in fshapes (if l then (c :: A, B) else (A, c :: B)) (c, l).
  by case: l shf {H fg}.
have := unfocus_inv fg shf' ps.
case: l {fg shf shf'} H => H /(_ n); rewrite /unfocus /= eqxx; apply;
  by apply: (gk3chW H) => v; rewrite mem_cat => ->; rewrite orbT.
Qed.

Local Tactic Notation "linv" uconstr(f) uconstr(p) :=
  let H := fresh in intro H;
  refine (lkh_inv (f := f) (p := p) _ (mem_head _ _) _ H) => //;
  by rewrite !inE eqxx ?orbT.

(* Height-preserving inversion of the left implication rule, left
   premise. *)
Lemma inversionIL' h a b A B : lkh h (a ⊃ b :: A) B -> lkh h A (a :: B).
Proof. by linv (a ⊃ b, true) ([::], [:: a], true). Qed.

(* Height-preserving inversion of the left implication rule, right
   premise. *)
Lemma inversionIL2' h a b A B : lkh h (a ⊃ b :: A) B -> lkh h (b :: A) B.
Proof. by linv (a ⊃ b, true) ([:: b], [::], true). Qed.

(* Height-preserving inversion of the right implication rule. *)
Lemma inversionIR h a b A B : lkh h A (a ⊃ b :: B) -> lkh h (a :: A) (b :: B).
Proof. by linv (a ⊃ b, false) ([:: a], [:: b], true). Qed.

(* Height-preserving inversion of the right disjunction rule. *)
Lemma inversionOR' h a b A B : lkh h A (a ∨ b :: B) -> lkh h A [:: a, b & B].
Proof. by linv (a ∨ b, false) ([::], [:: a; b], true). Qed.

(* Height-preserving inversion of the left disjunction rule, left
   premise. *)
Lemma inversionOL1' h a b A B : lkh h (a ∨ b :: A) B -> lkh h (a :: A) B.
Proof. by linv (a ∨ b, true) ([:: a], [::], true). Qed.

(* Height-preserving inversion of the left disjunction rule, right
   premise. *)
Lemma inversionOL2' h a b A B : lkh h (a ∨ b :: A) B -> lkh h (b :: A) B.
Proof. by linv (a ∨ b, true) ([:: b], [::], true). Qed.

(* Height-preserving inversion of the left conjunction rule. *)
Lemma inversionAL' h a b A B : lkh h (a ∧ b :: A) B -> lkh h [:: a, b & A] B.
Proof. by linv (a ∧ b, true) ([:: a; b], [::], true). Qed.

(* Height-preserving inversion of the right conjunction rule, left
   premise. *)
Lemma inversionAR1 h a b A B : lkh h A (a ∧ b :: B) -> lkh h A (a :: B).
Proof. by linv (a ∧ b, false) ([::], [:: a], true). Qed.

(* Height-preserving inversion of the right conjunction rule, right
   premise. *)
Lemma inversionAR2 h a b A B : lkh h A (a ∧ b :: B) -> lkh h A (b :: B).
Proof. by linv (a ∧ b, false) ([::], [:: b], true). Qed.

(* Height-preserving contraction on both sides. *)
Lemma lk_contraction h A B c :
  (lkh h [:: c, c & A] B -> lkh h (c :: A) B) /\
  (lkh h A [:: c, c & B] -> lkh h A (c :: B)).
Proof.
split=> H; apply: (lkh_sub H) => // v; rewrite !inE;
  by case/orP=> [->|] //; rewrite orbC.
Qed.

(* The multiset calculus has the structural properties. *)
Lemma structuralProperties :
  [/\ structRightWeakening lkh, structLeftContraction lkh,
      structRightContraction lkh, structLeftWeakening lkh &
      PermutationExchange lkh].
Proof.
split=> [h A B a|h A B a|h A B a|h A B a|h A A' B B' H pA pB].
- exact: rightWeakening.
- exact: (lk_contraction _ _ _ _).1.
- exact: (lk_contraction _ _ _ _).2.
- exact: leftWeakening.
exact: lkPerm H _ _ pA pB.
Qed.

(* Weakening on the left. *)
Lemma weakLeft n A A' B : lkh n A B -> {subset A <= A'} -> lkh n A' B.
Proof. by move=> H AA; apply: lkh_sub H AA _. Qed.

(* Weakening on the right. *)
Lemma weakRight n A B B' : lkh n A B -> {subset B <= B'} -> lkh n A B'.
Proof. by move=> H BB; apply: lkh_sub H _ BB. Qed.

(* Contexts with the same elements on the left. *)
Lemma contractionLeft n A A' B : {subset A <= A'} -> {subset A' <= A} ->
  lkh n A B <-> lkh n A' B.
Proof.
by move=> AA AA'; split=> H; [apply: weakLeft AA|apply: weakLeft AA'].
Qed.

(* Contexts with the same elements on the right. *)
Lemma contractionRight n A B B' : {subset B <= B'} -> {subset B' <= B} ->
  lkh n A B <-> lkh n A B'.
Proof.
by move=> BB BB'; split=> H; [apply: weakRight BB|apply: weakRight BB'].
Qed.

(* Cut elimination for the multiset calculus. *)
Lemma cutElimination' A c B : lk A (c :: B) -> lk (c :: A) B -> lk A B.
Proof.
move=> /gk3c_equi_lk H1 /gk3c_equi_lk H2; apply/gk3c_equi_lk.
exact: cutElimination H1 H2.
Qed.

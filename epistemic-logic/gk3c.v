(* The classical modal logic K: a multi-succedent sequent calculus with
   weakening, height-preserving inversion, cut elimination and
   decidability.

   Main results: [gk3cW] (weakening), [gk3ch_inv] (one height-preserving
   inversion for all the rules, with instances [inversionIL] ..
   [inversionOL2]), [cutElimination] and [gk3cP] (decision procedure).
   The calculus is a rule table on rules.v: a premise adds formulas to
   both sides of the conclusion, or, for the right rule of [K], keeps the
   unboxed antecedent and a single succedent.  Cut elimination is an
   induction on the cut formula, then on the derivations; decidability is
   the least fixed point of rules.v on pairs of sets of subformulas.
   Relies on forms.v and rules.v only.

   Follows decidabilityK.v of Hagemeier and Kirst, see README.md (private
   comparison copy, not to be published).

   Definitions:
          kleft B a == the left rules of a (and the axioms)
           kright b == the right rules of b
          gk3c A B == the cut-free sequent calculus for K
      gk3ch n A B == the same, with derivations of height at most n
        gk3cb A B == the decision procedure *)

From mathcomp Require Import all_boot.
From EpistemicLogic Require Import forms rules.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Implicit Types (A B L CA CB LA LB : seq form) (s t u : form).

(* A premise: formulas added on the left and on the right, and whether
   the conclusion is kept ([true]) or replaced by its unboxed antecedent
   and an empty succedent ([false]). *)
Definition kprem := (seq form * seq form * bool)%type.

Definition kinst (g : seq form * seq form) (p : kprem) :=
  (p.1.1 ++ (if p.2 then g.1 else remNotK g.1),
   p.1.2 ++ (if p.2 then g.2 else [::])).

Definition kleft B a : seq (seq kprem) :=
  match a with
  | Var _ => if a \in B then [:: [::]] else [::]
  | ⊥ => [:: [::]]
  | s ⊃ t => [:: [:: ([::], [:: s], true); ([:: t], [::], true)]]
  | s ∧ t => [:: [:: ([:: s; t], [::], true)]]
  | s ∨ t => [:: [:: ([:: s], [::], true); ([:: t], [::], true)]]
  | K _ => [::]
  end.

Definition kright b : seq (seq kprem) :=
  match b with
  | s ⊃ t => [:: [:: ([:: s], [:: t], true)]]
  | s ∧ t => [:: [:: ([::], [:: s], true); ([::], [:: t], true)]]
  | s ∨ t => [:: [:: ([::], [:: s; t], true)]]
  | K s => [:: [:: ([::], [:: s], false)]]
  | _ => [::]
  end.

(* The rules concluding a sequent. *)
Definition kshapes (g : seq form * seq form) :=
  flatten [seq kleft g.2 a | a <- g.1] ++ flatten [seq kright b | b <- g.2].

Local Notation kprems := (rprems kshapes kinst).

Definition gk3c A B := derivable kprems (A, B).
Definition gk3ch n A B := derivh kprems n (A, B).

Definition gk3cs A B (sh : seq kprem) :=
  allp (fun p => gk3c (kinst (A, B) p).1 (kinst (A, B) p).2) sh.

(* A rule whose premises are derivable. *)
Lemma gk3c_rule A B sh : sh \in kshapes (A, B) -> gk3cs A B sh -> gk3c A B.
Proof. exact: (rule (s := (A, B))). Qed.

(* Induction on derivations of K. *)
Lemma gk3c_ind (P : seq form -> seq form -> Prop) :
  (forall A B sh, sh \in kshapes (A, B) -> gk3cs A B sh ->
     allp (fun p => P (kinst (A, B) p).1 (kinst (A, B) p).2) sh -> P A B) ->
  forall A B, gk3c A B -> P A B.
Proof.
move=> HP A B; apply: (rule_ind (Q := fun g => P g.1 g.2)) => -[A' B'].
exact: HP.
Qed.

(* The left rules of the antecedent and the right rules of the
   succedent are rules. *)
Lemma kL A B a sh : a \in A -> sh \in kleft B a -> sh \in kshapes (A, B).
Proof.
by move=> aA H; rewrite mem_cat; apply/orP; left; apply/flatten_mapP; exists a.
Qed.

Lemma kR A B b sh : b \in B -> sh \in kright b -> sh \in kshapes (A, B).
Proof.
by move=> bB H; rewrite mem_cat; apply/orP; right; apply/flatten_mapP; exists b.
Qed.

(* The rules of the calculus: [gk3cC] .. [gk3cKI]. *)
Lemma gk3cC A B k : Var k \in A -> Var k \in B -> gk3c A B.
Proof.
move=> Ha Hb; apply: (gk3c_rule (sh := [::])) => //.
by apply: (kL Ha); rewrite /= Hb.
Qed.

Lemma gk3cF A B : ⊥ \in A -> gk3c A B.
Proof. by move=> Hb; apply: (gk3c_rule (kL Hb (mem_head _ _))). Qed.

Lemma gk3cIL A B s t : s ⊃ t \in A -> gk3c A (s :: B) -> gk3c (t :: A) B ->
  gk3c A B.
Proof. by move=> Hi H1 H2; apply: (gk3c_rule (kL Hi (mem_head _ _))). Qed.

Lemma gk3cIR A B s t : s ⊃ t \in B -> gk3c (s :: A) (t :: B) -> gk3c A B.
Proof. by move=> Hi H; apply: (gk3c_rule (@kR A B _ _ Hi (mem_head _ _))). Qed.

Lemma gk3cAL A B s t : s ∧ t \in A -> gk3c [:: s, t & A] B -> gk3c A B.
Proof. by move=> Ha H; apply: (gk3c_rule (kL Ha (mem_head _ _))). Qed.

Lemma gk3cAR A B s t : s ∧ t \in B -> gk3c A (s :: B) -> gk3c A (t :: B) ->
  gk3c A B.
Proof.
by move=> Ha H1 H2; apply: (gk3c_rule (@kR A B _ _ Ha (mem_head _ _))).
Qed.

Lemma gk3cOL A B s t : s ∨ t \in A -> gk3c (s :: A) B -> gk3c (t :: A) B ->
  gk3c A B.
Proof. by move=> Ho H1 H2; apply: (gk3c_rule (kL Ho (mem_head _ _))). Qed.

Lemma gk3cOR A B s t : s ∨ t \in B -> gk3c A [:: s, t & B] -> gk3c A B.
Proof. by move=> Ho H; apply: (gk3c_rule (@kR A B _ _ Ho (mem_head _ _))). Qed.

Lemma gk3cKI A B s : K s \in B -> gk3c (remNotK A) [:: s] -> gk3c A B.
Proof. by move=> Hk H; apply: (gk3c_rule (@kR A B _ _ Hk (mem_head _ _))). Qed.

(* A sequent is derivable if and only if it has a derivation of bounded
   height. *)
Lemma gk3_height A B : gk3c A B <-> exists n, gk3ch n A B.
Proof. exact: derivableP. Qed.

(* Both sides grow. *)
Definition Rsub2 (g g' : seq form * seq form) :=
  {subset g.1 <= g'.1} /\ {subset g.2 <= g'.2}.

(* The rules of a sequent are rules of a larger sequent. *)
Lemma kshapes_sub g g' sh : Rsub2 g g' -> sh \in kshapes g ->
  sh \in kshapes g'.
Proof.
case: g g' => A B [A' B'] [/= AA BB].
rewrite !mem_cat => /orP[/flatten_mapP[a aA Ha]|/flatten_mapP[b /BB bB Hb]].
  apply/orP; left; apply/flatten_mapP; exists a; first exact: AA.
  by case: a {aA} Ha => //= k; case: ifP => // /BB ->.
by apply/orP; right; apply/flatten_mapP; exists b.
Qed.

(* The premises of a rule grow with its conclusion. *)
Lemma kinst_sub g g' p : Rsub2 g g' -> Rsub2 (kinst g p) (kinst g' p).
Proof.
case: g g' => A B [A' B'] [/= AA BB]; case: p => [[L1 L2] []].
all: split=> v; rewrite /= !mem_cat => /orP[->//|]; rewrite ?orbT //.
- by move/AA ->; rewrite orbT.
- by move/BB ->; rewrite orbT.
by move/(remNotK_subset AA) ->; rewrite orbT.
Qed.

(* Derivations are transported to larger sequents. *)
Lemma liftable_sub2 : liftable kprems Rsub2.
Proof.
apply: rule_lift => g g' sh Rg Hsh; right; exists sh.
  exact: kshapes_sub Rg Hsh.
by move=> p Hp; exists p => //; apply: kinst_sub.
Qed.

(* Weakening on both sides preserves the height. *)
Lemma gk3chW n A B :
  gk3ch n A B -> forall A' B', {subset A <= A'} -> {subset B <= B'} ->
  gk3ch n A' B'.
Proof. by move=> H A' B' AA BB; apply: derivh_lift liftable_sub2 _ H. Qed.

(* Weakening on both sides. *)
Lemma gk3cW A B :
  gk3c A B -> forall A' B', {subset A <= A'} -> {subset B <= B'} ->
  gk3c A' B'.
Proof. by move=> H A' B' AA BB; apply: derivable_lift liftable_sub2 _ H. Qed.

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

(* Permuting both sides preserves derivability. *)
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

(* A formula whose main connective is an implication, a conjunction or a
   disjunction. *)
Definition compound c := if c is (_ ⊃ _ | _ ∧ _ | _ ∨ _) then true else false.

(* The rules of a sequent included in [(CA ++ A', CB ++ B')], with no
   atom in [CA]: rules of [(A', B')], rules of the formulas of [CA] and
   [CB], or an axiom on an atom of [CB] in [A']. *)
Lemma kshapes_split CA CB A B A' B' sh : (forall k, Var k \notin CA) ->
  {subset A <= CA ++ A'} -> {subset B <= CB ++ B'} ->
  sh \in kshapes (A, B) ->
  [\/ sh \in kshapes (A', B'), sh \in kshapes (CA, CB) |
      exists2 k, Var k \in A' & Var k \in CB].
Proof.
move=> nV AA BB; rewrite mem_cat.
case/orP=> [/flatten_mapP[a /AA]|/flatten_mapP[b /BB]]; rewrite mem_cat.
  case/orP=> [aC|aA'] Ha.
    apply: Or32; apply: (kL aC).
    by case: a aC Ha => // k; rewrite (negbTE (nV k)).
  case: a aA' Ha => [c|c d|c d|c d||k] aA' Ha;
    try by apply: Or31; apply: (kL aA').
  move: Ha => /=; case: ifP => // /BB; rewrite mem_cat => /orP[kC|kB'] Ha.
    by apply: Or33; exists k.
  by apply: Or31; apply: (kL aA'); rewrite /= kB'.
case/orP=> [bC|bB'] Hb; first by apply: Or32; apply: (@kR CA CB _ _ bC).
by apply: Or31; apply: (@kR A' B' _ _ bB').
Qed.

(* Both sides lose the formulas [CA], [CB] and contain [LA], [LB]. *)
Definition Rinv CA CB LA LB (g g' : seq form * seq form) :=
  [/\ {subset g.1 <= CA ++ g'.1}, {subset g.2 <= CB ++ g'.2},
      {subset LA <= g'.1} & {subset LB <= g'.2}].

(* Removal of compound formulas [CA] and [CB] from a sequent that
   contains [LA] and [LB], when each rule of these formulas has a premise
   that only adds formulas of [LA] and [LB]. *)
Lemma liftable_inv CA CB LA LB : all compound (CA ++ CB) ->
  (forall sh, sh \in kshapes (CA, CB) -> exists2 p, p \in sh &
     [/\ p.2, {subset p.1.1 <= LA} & {subset p.1.2 <= LB}]) ->
  liftable kprems (fun g g' => Rsub2 g g' \/ Rinv CA CB LA LB g g').
Proof.
move=> cC pC; have cCA a : a \in CA -> compound a.
  by move=> aC; apply: (allP cC); rewrite mem_cat aC.
have cCB a : a \in CB -> compound a.
  by move=> aC; apply: (allP cC); rewrite mem_cat aC orbT.
apply: rule_lift => -[A B] [A' B'] sh [Rg|[/= AA BB LAA LBB]] Hsh.
  right; exists sh; first exact: kshapes_sub Rg Hsh.
  by move=> p Hp; exists p => //; left; apply: kinst_sub.
have nV k : Var k \notin CA by apply/negP => /cCA.
case: (kshapes_split nV AA BB Hsh) => [H|/pC[[[L1 L2] []] Hp [//= _ L1A L2B]]|].
- right; exists sh => // p Hp; exists p => //.
  case: p {Hp} => [[L1 L2] []] /=; [right|left]; split=> v //=;
    rewrite ?mem_cat.
  + by case/orP=> [->|/AA]; rewrite ?orbT // mem_cat => /orP[]->; rewrite ?orbT.
  + by case/orP=> [->|/BB]; rewrite ?orbT // mem_cat => /orP[]->; rewrite ?orbT.
  + by move/LAA ->; rewrite orbT.
  + by move/LBB ->; rewrite orbT.
  case/orP=> [->//|]; rewrite !remNotK_in_iff => /AA; rewrite mem_cat.
  by case/orP=> [/cCA//|->]; rewrite orbT.
- left; exists (L1, L2, true) => //; right.
  split=> [v|v||] /=; rewrite ?mem_cat.
  + by case/orP=> [/L1A/LAA ->|/AA]; rewrite ?orbT // mem_cat.
  + by case/orP=> [/L2B/LBB ->|/BB]; rewrite ?orbT // mem_cat.
  + exact: LAA.
  exact: LBB.
by case=> k _ /cCB.
Qed.

(* Height-preserving removal of compound formulas. *)
Lemma gk3ch_inv CA CB LA LB n A B A' B' : all compound (CA ++ CB) ->
  (forall sh, sh \in kshapes (CA, CB) -> exists2 p, p \in sh &
     [/\ p.2, {subset p.1.1 <= LA} & {subset p.1.2 <= LB}]) ->
  gk3ch n A B -> {subset A <= CA ++ A'} -> {subset B <= CB ++ B'} ->
  {subset LA <= A'} -> {subset LB <= B'} -> gk3ch n A' B'.
Proof.
move=> cC pC H AA BB LAA LBB.
by apply: derivh_lift (liftable_inv cC pC) _ H; right.
Qed.

(* Height-preserving inversion of the left implication rule, left
   premise. *)
Lemma inversionIL h s t A B : s \in B -> gk3ch h (s ⊃ t :: A) B -> gk3ch h A B.
Proof.
move=> sB H; apply: (gk3ch_inv (CA := [:: s ⊃ t]) (CB := [::]) (LA := [::])
  (LB := [:: s])) H _ _ _ _ => //; last by move=> v /[!inE] /eqP->.
move=> sh /[!inE] /eqP->.
by exists ([::], [:: s], true); [apply: mem_head|split].
Qed.

(* Height-preserving inversion of the left implication rule, right
   premise. *)
Lemma inversionIL2 h s t A B : t \in A -> gk3ch h (s ⊃ t :: A) B ->
  gk3ch h A B.
Proof.
move=> tA H; apply: (gk3ch_inv (CA := [:: s ⊃ t]) (CB := [::])
  (LA := [:: t]) (LB := [::])) H _ _ _ _ => //; last by move=> v /[!inE] /eqP->.
move=> sh /[!inE] /eqP->; exists ([:: t], [::], true); last by split.
by rewrite !inE eqxx orbT.
Qed.

(* Height-preserving inversion of the left conjunction rule. *)
Lemma inversionAL h s t A B : s \in A -> t \in A ->
  gk3ch h (s ∧ t :: A) B -> gk3ch h A B.
Proof.
move=> sA tA H; apply: (gk3ch_inv (CA := [:: s ∧ t]) (CB := [::])
  (LA := [:: s; t]) (LB := [::])) H _ _ _ _ => //.
  move=> sh /[!inE] /eqP->.
  by exists ([:: s; t], [::], true); [apply: mem_head|split].
by move=> v /[!inE] /orP[]/eqP->.
Qed.

(* Height-preserving inversion of the right disjunction rule. *)
Lemma inversionOR h s t A B : s \in B -> t \in B ->
  gk3ch h A (s ∨ t :: B) -> gk3ch h A B.
Proof.
move=> sB tB H; apply: (gk3ch_inv (CA := [::]) (CB := [:: s ∨ t])
  (LA := [::]) (LB := [:: s; t])) H _ _ _ _ => //.
  move=> sh /[!inE] /eqP->.
  by exists ([::], [:: s; t], true); [apply: mem_head|split].
by move=> v /[!inE] /orP[]/eqP->.
Qed.

(* Height-preserving inversion of the left disjunction rule, left
   premise. *)
Lemma inversionOL1 h s t A B : s \in A -> gk3ch h (s ∨ t :: A) B ->
  gk3ch h A B.
Proof.
move=> sA H; apply: (gk3ch_inv (CA := [:: s ∨ t]) (CB := [::])
  (LA := [:: s]) (LB := [::])) H _ _ _ _ => //; last by move=> v /[!inE] /eqP->.
move=> sh /[!inE] /eqP->.
by exists ([:: s], [::], true); [apply: mem_head|split].
Qed.

(* Height-preserving inversion of the left disjunction rule, right
   premise. *)
Lemma inversionOL2 h s t A B : t \in A -> gk3ch h (s ∨ t :: A) B ->
  gk3ch h A B.
Proof.
move=> tA H; apply: (gk3ch_inv (CA := [:: s ∨ t]) (CB := [::])
  (LA := [:: t]) (LB := [::])) H _ _ _ _ => //; last by move=> v /[!inE] /eqP->.
move=> sh /[!inE] /eqP->; exists ([:: t], [::], true); last by split.
by rewrite !inE eqxx orbT.
Qed.

(* Inclusions between explicit extensions of a context. *)
Local Ltac subs := let v := fresh "v" in move=> v; rewrite ?inE ?mem_cat;
  repeat (case/orP; first by move/eqP->; rewrite ?eqxx ?orbT);
  first [by move/eqP->; rewrite ?eqxx ?orbT | by move=> ->; rewrite ?orbT].

(* Height-free versions of a height-preserving transformation. *)
Lemma gk3c_hp A B A' B' :
  (forall h, gk3ch h A B -> gk3ch h A' B') -> gk3c A B -> gk3c A' B'.
Proof. by move=> HP /gk3_height[h /HP H]; apply/gk3_height; exists h. Qed.

(* [s] can be cut. *)
Definition cut_for s :=
  forall A B, gk3c A (s :: B) -> gk3c (s :: A) B -> gk3c A B.

(* A left formula [K s] can be cut against a derivation of [s] from the
   unboxed context, when [s] can be cut. *)
Lemma cut_K s A2 B : cut_for s -> gk3c A2 B ->
  forall A, {subset A2 <= K s :: A} -> gk3c (remNotK A) [:: s] -> gk3c A B.
Proof.
move=> cs; move: A2 B.
apply: gk3c_ind => A2 B sh Hsh /allpP Hd /allpP IH A AA R.
have [H|H|[]] := @kshapes_split [:: K s] [::] _ _ A B sh (fun k => erefl) AA
  (fun _ x => x) Hsh => //.
apply: (gk3c_rule H); apply/allpP => -[[L1 L2] []] Hp /=.
  apply: IH Hp _ _ _; first exact: sub_cut.
  by apply: (gk3_monol R); apply: remNotK_subset; subs.
apply: cs; first by apply: (gk3cW R); subs.
apply: (gk3_monol (Hd _ Hp)) => v /=; rewrite inE !mem_cat.
case/orP=> [->|]; rewrite ?orbT // !remNotK_in_iff.
by move=> /AA /predU1P[[->]|Kv]; [rewrite eqxx|rewrite [K v \in A]Kv !orbT].
Qed.

(* Cut on a formula whose immediate subformulas can be cut. *)
Lemma cut_step s : (forall u, u \in subf s -> cut_for u) -> cut_for s.
Proof.
move=> IHs A0 B1 H1; suff /(_ A0 (s :: B1) H1 B1 (fun _ x => x)) : forall A B,
  gk3c A B -> forall B', {subset B <= s :: B'} -> gk3c (s :: A) B' -> gk3c A B'.
  by [].
apply: gk3c_ind => {A0 B1 H1} A B sh Hsh /allpP Hd /allpP IH B' BB H2.
have [H|H|[k kA]] := @kshapes_split [::] [:: s] A B A B' sh (fun k => erefl)
  (fun _ x => x) BB Hsh.
- apply: (gk3c_rule H); apply/allpP => -[[L1 L2] []] Hp /=; last exact: Hd _ Hp.
  apply: IH Hp _ _ _; first exact: sub_cut.
  by apply: (gk3cW H2); subs.
2: by rewrite inE => /eqP Es; apply: (gk3_monol H2); rewrite -Es; subs.
move: H; rewrite /kshapes /= cats0.
case: s IHs IH Hd BB H2 => [u|u t|u t|u t||k] IHs IH Hd BB H2 //=;
  rewrite inE => /eqP Esh; subst sh.
  exact: cut_K (IHs u (mem_head _ _)) H2 _ (fun _ x => x) (Hd _ (mem_head _ _)).
all: have [cu ct] := (IHs u (mem_head _ _), IHs t (mem_last u [:: t])).
- have H : gk3c (u :: A) (t :: B').
    apply: IH (mem_head _ _) _ (sub_cut (L := [:: t]) BB) _.
    by apply: (gk3cW H2); subs.
  have Y : gk3c A (u :: B').
    apply: (gk3c_hp (fun h => @inversionIL h u t A _ (mem_head _ _))).
    by apply: (gk3_monor H2); subs.
  have Z : gk3c (t :: A) B'.
    apply: (gk3c_hp (fun h => @inversionIL2 h u t _ B' (mem_head t A))).
    by apply: (gk3_monol H2); subs.
  by apply: ct _ Z; apply: cu _ H; apply: (gk3_monor Y); subs.
- have H1 : gk3c A (u :: B').
    apply: IH (mem_head _ _) _ (sub_cut (L := [:: u]) BB) _.
    by apply: (gk3cW H2); subs.
  have H3 : gk3c A (t :: B').
    apply: IH (mem_last _ _) _ (sub_cut (L := [:: t]) BB) _.
    by apply: (gk3cW H2); subs.
  have Z : gk3c [:: u, t & A] B'.
    have tA : t \in [:: u, t & A] by rewrite !inE eqxx orbT.
    apply: (gk3c_hp (fun h => @inversionAL h u t _ B' (mem_head _ _) tA)).
    by apply: (gk3_monol H2); subs.
  apply: cu H1 _; apply: ct; first by apply: (gk3_monol H3); subs.
  by apply: (gk3_monol Z); subs.
have H : gk3c A [:: u, t & B'].
  apply: IH (mem_head _ _) _ (sub_cut (L := [:: u; t]) BB) _.
  by apply: (gk3cW H2); subs.
have X1 : gk3c (u :: A) B'.
  apply: (gk3c_hp (fun h => @inversionOL1 h u t _ B' (mem_head _ _))).
  by apply: (gk3_monol H2); subs.
have X2 : gk3c (t :: A) B'.
  apply: (gk3c_hp (fun h => @inversionOL2 h u t _ B' (mem_head _ _))).
  by apply: (gk3_monol H2); subs.
apply: cu _ X1; apply: ct; first by apply: (gk3_monor H); subs.
by apply: (gk3_monor X2); subs.
Qed.

(* Cut elimination for K. *)
Lemma cutElimination A B s : gk3c A (s :: B) -> gk3c (s :: A) B -> gk3c A B.
Proof. by elim/subf_ind: s A B => s IH; apply: cut_step. Qed.

(* The formulas added by the premises of a left rule are subformulas. *)
Lemma kleft_subf B a p : p \in flatten (kleft B a) ->
  {subset p.1.1 ++ p.1.2 <= subf a}.
Proof.
case: a => [c|c d|c d|c d||k] /=; rewrite ?inE //; last by case: ifP.
all: by do ?case/orP; move/eqP=> ->; apply/allP; rewrite /= ?inE ?eqxx ?orbT.
Qed.

(* The formulas added by the premises of a right rule are subformulas. *)
Lemma kright_subf b p : p \in flatten (kright b) ->
  {subset p.1.1 ++ p.1.2 <= subf b}.
Proof.
case: b => [c|c d|c d|c d||k] /=; rewrite ?inE //.
all: by do ?case/orP; move/eqP=> ->; apply/allP; rewrite /= ?inE ?eqxx ?orbT.
Qed.

Section DecidabilityK.

Variables (A0 B0 : seq form).

Definition Uc := scl (A0 ++ B0).

Local Notation T := (seq_sub Uc).

Definition kf (g : {set T} * {set T}) := (ctx g.1, ctx g.2).
Definition kcode (g : seq form * seq form) := (rep Uc g.1, rep Uc g.2).
Definition kinU (g : seq form * seq form) :=
  all (mem Uc) g.1 && all (mem Uc) g.2.

(* A sequent of [Uc] has the formulas of its code. *)
Lemma kcodeP g : kinU g -> Rsub2 g (kf (kcode g)) /\ Rsub2 (kf (kcode g)) g.
Proof.
case: g => A B /andP[/allP AU /allP BU]; rewrite /kf /kcode /=.
have [EA EB] := (ctx_repE AU, ctx_repE BU).
by split; split=> v /=; rewrite ?EA ?EB.
Qed.

(* A coded sequent is a sequent of [Uc]. *)
Lemma kinU_f (t : {set T} * {set T}) : kinU (kf t).
Proof. by apply/andP; split; apply/allP => _ /mapP[x _ ->]; apply: valP. Qed.

(* The premises of a rule on a sequent of [Uc] are sequents of [Uc]. *)
Lemma kclosed g ps p : kinU g -> ps \in kprems g -> p \in ps -> kinU p.
Proof.
case: g => A B /andP[/allP AU /allP BU] /mapP[sh Hsh ->].
case/mapP=> [[[L1 L2] b] Hp ->].
have LU : {subset L1 ++ L2 <= Uc}.
  move: Hsh; rewrite mem_cat; case/orP=> /flatten_mapP[a aAB Ha].
    have /kleft_subf sub : (L1, L2, b) \in flatten (kleft B a).
      by apply/flattenP; exists sh.
    by move=> v /sub; exact: (scl_closed (AU _ aAB)).
  have /kright_subf sub : (L1, L2, b) \in flatten (kright a).
    by apply/flattenP; exists sh.
  by move=> v /sub; exact: (scl_closed (BU _ aAB)).
apply/andP; split; apply/allP => v; rewrite /= mem_cat.
  case/orP=> [vL|]; first by apply: LU; rewrite mem_cat vL.
  case: b {Hp} => [/AU //|]; rewrite remNotK_in_iff => /AU /scl_closed.
  by apply; apply: mem_head.
case/orP=> [vL|]; first by apply: LU; rewrite mem_cat vL orbT.
by case: b {Hp} => // /BU.
Qed.

(* The fixed point decides the input sequent. *)
Lemma lfixKP : reflect (gk3c A0 B0) (kcode (A0, B0) \in Lfix kprems kf kcode).
Proof.
have Rsub2_trans g1 g2 g3 : Rsub2 g1 g2 -> Rsub2 g2 g3 -> Rsub2 g1 g3.
  by move=> [H1 H2] [H3 H4]; split=> v; [move/H1/H3|move/H2/H4].
apply: (Lfix_code _ Rsub2_trans liftable_sub2 kcodeP kinU_f kclosed).
  by move=> g; split.
by apply/andP; split; apply/allP => v vA; apply: scl_incl';
  rewrite mem_cat vA ?orbT.
Qed.

End DecidabilityK.

Definition gk3cb A B := kcode A B (A, B) \in Lfix kprems (@kf A B) (kcode A B).

(* The sequent calculus for K is decidable. *)
Lemma gk3cP A B : reflect (gk3c A B) (gk3cb A B).
Proof. exact: lfixKP. Qed.

(* Derivability in the sequent calculus for K is decidable. *)
Lemma gk3c_dec A B : decidable (gk3c A B).
Proof. exact: decP (gk3cP A B). Qed.

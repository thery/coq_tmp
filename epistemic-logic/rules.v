(* Calculi as rule tables, and Lindenbaum extensions: the part of the
   development that does not depend on the logic.

   A calculus is a function [prems] giving, for each sequent, the premise
   lists of the rules that conclude it.  Derivability, heights, induction
   ([rule_ind]), case analysis ([ruleE]), the transport of derivations
   along a relation ([derivh_lift]) and decision by a least fixed point
   ([LfixP], [Lfix_code]) are defined once for all calculi.  The file also
   contains the finite sets of a list ([rep], [ctx]), and two Lindenbaum
   extensions: [CExtend] for classical calculi (structure [lcalc], worlds
   [mcTheory]) and [IExtend] for intuitionistic ones.  Relies on mathcomp
   only; it does not know the formulas of IEL.

   Definitions:
        derivable prems s == s has a derivation with the rules prems
         derivh prems n s == the same, with a derivation of height <= n
         liftable prems R == derivations can be transported along R
       rprems shapes inst == the rules of a table of shapes
        Lfix prems f code == the codes of the derivable sequents, as a
                             least fixed point
                    rep G == the set of the elements of U in G
                    ctx A == the context of a set A
                    lcalc == a classical calculus with negation and falsity
            CExtend.extend == add each formula or its negation
            IExtend.extend == add each formula unless it derives the
                              excluded one
               mcTheory U == maximal consistent sets on U and negations *)

From mathcomp Require Import all_boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* [allp P s]: every element of [s] satisfies [P], as a conjunction. *)
Fixpoint allp (T : Type) (P : T -> Prop) s :=
  if s is x :: s' then P x /\ allp P s' else True.

(* [allp] is membership-wise. *)
Lemma allpP (T : eqType) (P : T -> Prop) s :
  allp P s <-> forall x, x \in s -> P x.
Proof.
elim: s => //= x s IH; split=> [[Px /IH H] y /predU1P[->|/H]//|H].
by split; [apply/H/mem_head|apply/IH => y /predU1r/H].
Qed.

(* A property increasing in [n] that holds for each element of a list
   with some [n] holds for all of them with a common [n]. *)
Lemma bound_seq (T : eqType) (P : nat -> T -> Prop) (s : seq T) :
  (forall n m x, n <= m -> P n x -> P m x) ->
  (forall x, x \in s -> exists n, P n x) ->
  exists n, forall x, x \in s -> P n x.
Proof.
move=> Pmono; elim: s => [|y s IH] H; first by exists 0.
have [n1 H1] := H y (mem_head _ _).
have [n2 H2] : exists n, forall x, x \in s -> P n x.
  by apply: IH => x xs; apply/H/predU1r.
exists (maxn n1 n2) => x /predU1P[->|/H2]; [apply: Pmono H1|apply: Pmono];
  by rewrite ?leq_maxl ?leq_maxr.
Qed.

Section Derivations.

Variables (S : eqType) (prems : S -> seq (seq S)).

Implicit Types (s : S) (ps : seq S) (R : S -> S -> Prop).

(* A sequent is derivable when a rule concludes it from derivable
   premises. *)
Inductive derivable s : Prop :=
  Derivable ps of ps \in prems s & (forall p, p \in ps -> derivable p).

(* The same with a derivation of height at most [n]. *)
Fixpoint derivh n s : Prop :=
  exists2 ps, ps \in prems s &
    forall p, p \in ps -> if n is m.+1 then derivh m p else False.

(* Increasing the height by one preserves derivability. *)
Lemma derivhS n s : derivh n s -> derivh n.+1 s.
Proof.
by elim: n s => [|n IH] s [ps Hps H]; exists ps => // p /H // /IH.
Qed.

(* Increasing the height preserves derivability. *)
Lemma derivh_leq n m s : n <= m -> derivh n s -> derivh m s.
Proof. by move=> /subnK <-; elim: (m - n) => // k IH /IH /derivhS. Qed.

(* A sequent is derivable if and only if it has a derivation of some
   height. *)
Lemma derivableP s : derivable s <-> exists n, derivh n s.
Proof.
split=> [|[n]]; last first.
  by elim: n s => [|n IH] s [ps Hps H]; apply: Derivable Hps _ => p /H // /IH.
elim=> {}s ps Hps _ /(bound_seq (@derivh_leq)) [n Hn].
by exists n.+1, ps.
Qed.

(* [R] is liftable when, for [R s s'] and a rule concluding [s], either a
   premise of the rule is related to [s'], or a rule concluding [s'] has
   each premise related to a premise of the rule of [s]. *)
Definition liftable R := forall s s' ps, R s s' -> ps \in prems s ->
  (exists2 p, p \in ps & R p s') \/
  exists2 ps', ps' \in prems s' &
    forall p', p' \in ps' -> exists2 p, p \in ps & R p p'.

(* Derivations of a given height are transported along a liftable
   relation. *)
Lemma derivh_lift R n s s' : liftable R -> R s s' -> derivh n s -> derivh n s'.
Proof.
move=> HR; elim: n s s' => [|n IH] s s' Rs [ps Hps H];
  case: (HR _ _ _ Rs Hps) => [[p /H Hp Rp]|[ps' Hps' H']] //.
- by exists ps' => // p' /H' [p /H].
- exact/derivhS/(IH _ _ Rp).
by exists ps' => // p' /H' [p /H Hp Rp]; apply: IH Rp Hp.
Qed.

(* Derivations are transported along a liftable relation. *)
Lemma derivable_lift R s s' : liftable R -> R s s' -> derivable s ->
  derivable s'.
Proof.
move=> HR Rs /derivableP[n /(derivh_lift HR Rs) H].
by apply/derivableP; exists n.
Qed.

End Derivations.

Section Rules.

(* A calculus given by a rule table: [shapes s] lists the rules that
   conclude [s], each as a list of premise operations [inst s p]. *)
Variables (S P : eqType) (shapes : S -> seq (seq P)) (inst : S -> P -> S).

Definition rprems s := [seq map (inst s) sh | sh <- shapes s].

Local Notation der := (derivable rprems).
Local Notation derh := (derivh rprems).

(* A rule whose premises are derivable. *)
Lemma rule s sh : sh \in shapes s -> allp (fun p => der (inst s p)) sh ->
  der s.
Proof.
move=> Hsh /allpP H; apply: (Derivable (ps := map (inst s) sh)).
  exact: map_f.
by move=> _ /mapP[p /H Hp ->].
Qed.

(* A rule whose premises are derivable with height [n]. *)
Lemma ruleh n s sh : sh \in shapes s ->
  allp (fun p => derh n (inst s p)) sh -> derh n.+1 s.
Proof.
move=> Hsh /allpP H; exists (map (inst s) sh); first exact: map_f.
by move=> _ /mapP[p /H Hp ->].
Qed.

(* An axiom, a rule without premise, has height 0. *)
Lemma ruleh0 s : [::] \in shapes s -> derh 0 s.
Proof. by move=> H; exists [::] => //; apply: (map_f (map (inst s)) H). Qed.

(* Induction on derivations: a property preserved by every rule holds for
   every derivable sequent. *)
Lemma rule_ind (Q : S -> Prop) :
  (forall s sh, sh \in shapes s -> allp (fun p => der (inst s p)) sh ->
     allp (fun p => Q (inst s p)) sh -> Q s) ->
  forall s, der s -> Q s.
Proof.
move=> HQ s; elim=> {}s _ /mapP[sh Hsh ->] H IH.
by apply: HQ Hsh _ _; apply/allpP => p /(map_f (inst s)); [apply: H|apply: IH].
Qed.

(* Case analysis on a derivation of bounded height: the last rule is an
   axiom at height 0, otherwise its premises have smaller height. *)
Lemma ruleE n s : derh n s -> exists2 sh, sh \in shapes s &
  if n is m.+1 then allp (fun p => derh m (inst s p)) sh else sh = [::].
Proof.
case: n => [|m] [_ /mapP[sh Hsh ->] H]; exists sh => //.
  by case: sh {Hsh} H => // p sh /(_ _ (mem_head _ _)).
by apply/allpP => p /(map_f (inst s)) /H.
Qed.

(* A relation is liftable when each rule either has a premise related to
   the target, or is matched by a rule of the target with related
   premises. *)
Lemma rule_lift (R : S -> S -> Prop) :
  (forall s s' sh, R s s' -> sh \in shapes s ->
    (exists2 p, p \in sh & R (inst s p) s') \/
    exists2 sh', sh' \in shapes s' &
      forall p', p' \in sh' -> exists2 p, p \in sh & R (inst s p) (inst s' p'))
  -> liftable rprems R.
Proof.
move=> H s s' _ Rs /mapP[sh /(H _ _ _ Rs) [[p Hp Rp]|[sh' Hsh' H']] ->].
  by left; exists (inst s p) => //; apply: map_f.
right; exists (map (inst s') sh'); first exact: map_f.
by move=> _ /mapP[p' /H' [p Hp Rp] ->]; exists (inst s p) => //; apply: map_f.
Qed.

End Rules.

Section FixDecide.

(* Decision of a calculus by a least fixed point on a finite type [T] of
   codes for the sequents of a closed universe [inU]. *)
Variables (S : eqType) (prems : S -> seq (seq S)) (le : S -> S -> Prop).
Variables (T : finType) (f : T -> S) (code : S -> T) (inU : pred S).

Hypotheses (le_refl : forall x, le x x)
  (le_trans : forall x y z, le x y -> le y z -> le x z)
  (mono : liftable prems le)
  (codeP : forall x, inU x -> le x (f (code x)) /\ le (f (code x)) x)
  (inU_f : forall y : T, inU (f y))
  (closed : forall x ps p, inU x -> ps \in prems x -> p \in ps -> inU p).

(* One step: the codes of the sequents concluded by a rule whose premises
   have their codes in [X]. *)
Definition fstep (X : {set T}) :=
  [set t : T | has (all (fun p => code p \in X)) (prems (f t))].

Definition Lfix := fixset fstep.

(* The step function is monotone. *)
Lemma fstep_mono : {homo fstep : X Y / X \subset Y}.
Proof.
move=> X Y /subsetP XY; apply/subsetP => t; rewrite !inE.
by apply: sub_has => ps; apply: sub_all => p /XY.
Qed.

(* The fixed point is the set of the codes of derivable sequents. *)
Lemma LfixP (t : T) : reflect (derivable prems (f t)) (t \in Lfix).
Proof.
apply: (iffP idP) => [|H].
  case/fix_order_proof => n; elim: n t => [|n IH] t; first by rewrite inE.
  rewrite /= inE => /hasP[ps Hps /allP H]; apply: (Derivable Hps) => p Hp.
  have [_ le2] := codeP (closed (inU_f t) Hps Hp).
  exact: derivable_lift mono le2 (IH _ (H _ Hp)).
move: H; suff /[apply] /(_ t (le_refl _)) : forall x, derivable prems x ->
  forall t : T, le x (f t) -> t \in Lfix by [].
move=> {t} x; elim=> {}x ps Hps _ IH t le_st.
case: (mono le_st Hps) => [[p Hp lep]|[ps' Hps' H']]; first exact: IH Hp _ lep.
rewrite /Lfix -(fixsetK fstep_mono) inE -/Lfix; apply/hasP; exists ps' => //.
apply/allP => p' Hp'; have [p Hp lepp'] := H' _ Hp'.
exact: IH Hp _ (le_trans lepp' (codeP (closed (inU_f t) Hps' Hp')).1).
Qed.

(* A sequent of the universe is derivable if and only if its code is in
   the fixed point. *)
Lemma Lfix_code x : inU x -> reflect (derivable prems x) (code x \in Lfix).
Proof.
move=> /codeP[le1 le2]; apply: (iffP (LfixP _)).
  exact: derivable_lift mono le2.
exact: derivable_lift mono le1.
Qed.

End FixDecide.

Section Contexts.

Variable X : eqType.
Implicit Types (C L G O : seq X) (x B : X).

(* Inclusion in an extended context. *)
Lemma sub_cons x G : {subset G <= x :: G}.
Proof. by move=> v Hv; rewrite inE Hv orbT. Qed.

(* Extending two contexts by the same element preserves inclusion. *)
Lemma sub_cons2 G O x : {subset G <= O} -> {subset x :: G <= x :: O}.
Proof.
by move=> GO u; rewrite !inE => /predU1P[->|/GO->]; rewrite ?eqxx ?orbT.
Qed.

(* The parts of a concatenation are included in it. *)
Lemma sub_catl G O : {subset G <= G ++ O}.
Proof. by move=> u; rewrite mem_cat => ->. Qed.

Lemma sub_catr G O : {subset O <= G ++ O}.
Proof. by move=> u; rewrite mem_cat orbC => ->. Qed.

(* An extended context is included in the extended context with the cut
   formula. *)
Lemma sub_cut B L G O : {subset G <= B :: O} ->
  {subset L ++ G <= B :: L ++ O}.
Proof.
move=> GO v; rewrite !(inE, mem_cat) => /orP[->|/GO]; rewrite ?orbT //.
by rewrite inE => /orP[->|->]; rewrite ?orbT.
Qed.

(* Moving an element of a context to the front. *)
Lemma perm_front C G x : x \in G -> perm_eq (C ++ G) (x :: C ++ rem x G).
Proof.
move=> xG; apply: perm_trans (_ : perm_eq _ (C ++ x :: rem x G)) _.
  by rewrite perm_cat2l perm_to_rem.
by rewrite -cat1s perm_catCA.
Qed.

(* Moving an element of a context to the front, as an inclusion. *)
Lemma sub_front C G x : x \in G -> {subset C ++ G <= x :: C ++ rem x G}.
Proof. by move=> /(perm_front C) /perm_mem p v; rewrite p. Qed.

End Contexts.

Arguments sub_front [X] C [G x].

Section Rep.

(* Sets of elements of a list, as lists. *)
Variables (X : countType) (U : seq X).

Local Notation T := (seq_sub U).

Implicit Types (A : {set T}) (G O : seq X).

Definition rep G : {set T} := [set x : T | val x \in G].
Definition ctx A : seq X := [seq val x | x in A].

(* Membership in the context of a set. *)
Lemma mem_ctx A x : (val x \in ctx A) = (x \in A).
Proof. by rewrite mem_map ?mem_enum //; apply: val_inj. Qed.

(* The context of the representation of a context is included in it. *)
Lemma ctx_rep G : {subset ctx (rep G) <= G}.
Proof. by move=> v /mapP[x]; rewrite mem_enum inE => + ->. Qed.

(* The context of the representation of a context of [U] is the context. *)
Lemma ctx_repE G : {subset G <= U} -> ctx (rep G) =i G.
Proof.
move=> GU v; apply/idP/idP => [/ctx_rep//|vG].
by rewrite -[v]/(val (SeqSub (GU _ vG))) mem_ctx inE.
Qed.

(* Inclusion of sets is inclusion of contexts. *)
Lemma ctx_sub A (B : {set T}) : A \subset B -> {subset ctx A <= ctx B}.
Proof.
move=> /subsetP AB v /mapP[x xA ->]; rewrite mem_ctx; apply: AB.
by rewrite -mem_enum.
Qed.

(* Inclusion of contexts is inclusion of sets. *)
Lemma sub_ctx A (B : {set T}) : {subset ctx A <= ctx B} -> A \subset B.
Proof. by move=> AB; apply/subsetP => x; rewrite -!mem_ctx => /AB. Qed.

(* Representations of contexts with the same elements are equal. *)
Lemma rep_eq G O : G =i O -> rep G = rep O.
Proof. by move=> GO; apply/setP => y; rewrite !inE GO. Qed.

End Rep.

(* Lindenbaum extension of a context by a list of formulas, for a
   classical calculus given by its derivability [lprf], decided by [lprfb],
   with assumptions, weakening, case analysis on a formula and its
   negation [lneg], falsity [lbot] obtained from a formula and its
   negation, and ex falso. *)
Structure lcalc := LCalc {
  lform : countType;
  lneg : lform -> lform;
  lbot : lform;
  lprf : seq lform -> lform -> Prop;
  lprfb : seq lform -> lform -> bool;
  _ : forall G s, reflect (lprf G s) (lprfb G s);
  _ : forall G s, s \in G -> lprf G s;
  _ : forall G O s, lprf G s -> {subset G <= O} -> lprf O s;
  _ : forall G a b, lprf (a :: G) b -> lprf (lneg a :: G) b -> lprf G b;
  _ : forall G a, lprf G (lneg a) -> lprf G a -> lprf G lbot;
  _ : forall G b, lprf G lbot -> lprf G b }.

Module CExtend.

Section Lindenbaum.

Variable C : lcalc.

Local Notation X := (lform C).
Local Notation lprf := (@lprf C).
Local Notation lprfb := (@lprfb C).
Local Notation lneg := (@lneg C).
Local Notation lbot := (@lbot C).

Implicit Types (G O L : seq X) (a b F : X).

(* The axioms of [lcalc]. *)
Lemma lprfP G s : reflect (lprf G s) (lprfb G s).
Proof. by move: G s; case: C => ? ? ? ? ? P. Qed.

Lemma lprfA G s : s \in G -> lprf G s.
Proof. by move: G s; case: C => ? ? ? ? ? ? P. Qed.

Lemma lprfW G O s : lprf G s -> {subset G <= O} -> lprf O s.
Proof. by move: G O s; case: C => ? ? ? ? ? ? ? P. Qed.

(* A formula derived both from a formula and from its negation is
   derived. *)
Lemma lprf_case G a b : lprf (a :: G) b -> lprf (lneg a :: G) b -> lprf G b.
Proof. by move: G a b; case: C => ? ? ? ? ? ? ? ? P. Qed.

(* A formula and its negation derive falsity. *)
Lemma lprf_bot G a : lprf G (lneg a) -> lprf G a -> lprf G lbot.
Proof. by move: G a; case: C => ? ? ? ? ? ? ? ? ? P. Qed.

(* Falsity derives everything. *)
Lemma lprf_exf G b : lprf G lbot -> lprf G b.
Proof. by move: G b; case: C => ? ? ? ? ? ? ? ? ? ? P. Qed.

(* A formula and its negation derive everything. *)
Lemma lprf_neg G a b : lprf G (lneg a) -> lprf G a -> lprf G b.
Proof. by move=> H1 H2; apply/lprf_exf/(lprf_bot H1 H2). Qed.

Fixpoint negateAll L :=
  if L is a :: L' then [:: a, lneg a & negateAll L'] else [::].

(* The formulas and negated formulas of a list. *)
Lemma negateAll_in_iff L a :
  a \in negateAll L <-> a \in L \/ exists2 b, a = lneg b & b \in L.
Proof.
elim: L a => [|b L IH] a /=; first by split=> [//|[//|[]]].
rewrite !inE; split.
  case/or3P=> [/eqP->|/eqP->|/IH[aL|[c -> cL]]]; first by left; rewrite eqxx.
  - by right; exists b; rewrite ?mem_head.
  - by left; rewrite aL orbT.
  by right; exists c; rewrite // inE cL orbT.
case=> [/predU1P[->|aL]|[c -> /predU1P[->|cL]]]; rewrite ?eqxx ?orbT //.
  by apply/orP; right; apply/orP; right; apply/IH; left.
by apply/orP; right; apply/orP; right; apply/IH; right; exists c.
Qed.

Definition single_extend O F a :=
  if lprfb (a :: O) F then lneg a :: O else a :: O.

Fixpoint extend O F L :=
  if L is a :: L' then single_extend (extend O F L') F a else O.

(* A single extension contains the context. *)
Lemma single_extend_subcontext F O b : {subset O <= single_extend O F b}.
Proof. by rewrite /single_extend; case: lprfb => v; apply: sub_cons. Qed.

(* A single extension adds the formula or its negation. *)
Lemma extend_two_possibilites G F b :
  (single_extend G F b = lneg b :: G /\ lprf (b :: G) F) \/
  (single_extend G F b = b :: G /\ ~ lprf (b :: G) F).
Proof. by rewrite /single_extend; case: lprfP; [left|right]. Qed.

(* An extension does not derive the excluded formula. *)
Lemma extend_does_not_derive O F L : ~ lprf O F -> ~ lprf (extend O F L) F.
Proof.
elim: L => //= a L IH /IH nA.
case: (extend_two_possibilites (extend O F L) F a) => -[-> H] // H'.
exact/nA/(lprf_case H).
Qed.

(* An extension contains the context. *)
Lemma extend_subset O L F : {subset O <= extend O F L}.
Proof. by elim: L => //= a L IH v /IH; apply: single_extend_subcontext. Qed.

(* An extension contains each formula of the list or its negation. *)
Lemma extend_adds_all O L F b : b \in L ->
  b \in extend O F L \/ lneg b \in extend O F L.
Proof.
elim: L => //= a L IH; rewrite inE => /predU1P[->|/IH[H|H]].
- by case: (extend_two_possibilites (extend O F L) F a) => -[-> _];
    [right|left]; apply: mem_head.
- by left; apply: single_extend_subcontext.
by right; apply: single_extend_subcontext.
Qed.

(* An extension contains the formulas of the list that it derives. *)
Lemma extend_locally_dclosed L O F b : ~ lprf O F ->
  lprf (extend O F L) b -> b \in L -> b \in extend O F L.
Proof.
move=> nA H /(extend_adds_all O F)[//|nb].
by case: (extend_does_not_derive (L := L) nA); apply: lprf_neg (lprfA nb) H.
Qed.

(* An extension adds formulas of the list and their negations. *)
Lemma extend_sub G F L : {subset extend G F L <= G ++ negateAll L}.
Proof.
elim: L => [|a L IH] v /=; first by rewrite cats0.
rewrite /single_extend mem_cat.
case: lprfb; rewrite !inE => /predU1P[->|/IH]; rewrite ?eqxx ?orbT //;
  by rewrite mem_cat => /orP[]->; rewrite ?orbT.
Qed.

(* The worlds of the canonical model on the formulas of [U] and their
   negations: the consistent sets that contain each formula of [U] or its
   negation. *)
Section Worlds.

Variable U : seq X.

Local Notation NU := (negateAll U).
Local Notation S := (seq_sub NU).

Definition wf (Y : {set S}) :=
  ~~ lprfb (ctx Y) lbot &&
  [forall x : S, (val x \in U) ==> (x \in Y) || (lneg (val x) \in ctx Y)].

Definition mcTheory : finType := {Y : {set S} | wf Y}.

Implicit Types (w : mcTheory).

Definition thy w := ctx (val w).

(* The formulas of [U] are in [NU]. *)
Lemma U'_NU a : a \in U -> a \in NU.
Proof. by move=> aU; apply/negateAll_in_iff; left. Qed.

(* A world is made of formulas of [NU]. *)
Lemma Tsubs w : {subset thy w <= NU}.
Proof. by move=> v /mapP[x _ ->]; apply: valP. Qed.

(* A world is consistent. *)
Lemma Tcons w : ~ lprf (thy w) lbot.
Proof. by have /andP[/lprfP] := valP w. Qed.

(* A world contains each formula of [U] or its negation. *)
Lemma Tmax w a : a \in U -> a \in thy w \/ lneg a \in thy w.
Proof.
move=> aU; have /andP[_ /forallP/(_ (SeqSub (U'_NU aU)))] := valP w.
by rewrite /= aU -mem_ctx /= => /orP[]; [left|right].
Qed.

(* A world contains the formulas of [NU] that it derives. *)
Lemma Tdedclos w a : a \in NU -> lprf (thy w) a -> a \in thy w.
Proof.
case/negateAll_in_iff=> [aU|[b -> bU]] H.
  by case: (Tmax w aU) => // /lprfA /lprf_bot /(_ H) /Tcons.
by case: (Tmax w bU) => // /lprfA /(lprf_bot H) /Tcons.
Qed.

(* An extension of a part of [NU] is included in [NU]. *)
Lemma lindenbaum_subset2 G F : {subset G <= NU} -> {subset extend G F U <= NU}.
Proof. by move=> GU v /extend_sub; rewrite mem_cat => /orP[/GU|]. Qed.

(* The extension of a part of [NU] not deriving [F] is a world. *)
Lemma Lindenbaum_wf G F : {subset G <= NU} -> ~ lprf G F ->
  wf (rep NU (extend G F U)).
Proof.
move=> GU nA; have E := ctx_repE (lindenbaum_subset2 (F := F) GU).
apply/andP; split.
  apply/lprfP => /lprfW H; apply: (extend_does_not_derive (L := U) nA).
  by apply/lprf_exf/H => v; rewrite E.
apply/forallP => x; apply/implyP => xU; rewrite inE E.
exact/orP/extend_adds_all.
Qed.

Definition Lindenbaum G F (H : {subset G <= NU}) (H' : ~ lprf G F) :
  mcTheory := exist wf _ (Lindenbaum_wf H H').

(* The Lindenbaum world is the extension. *)
Lemma thy_Lindenbaum G F H H' : thy (@Lindenbaum G F H H') =i extend G F U.
Proof. exact/ctx_repE/lindenbaum_subset2. Qed.

(* The Lindenbaum world contains the context. *)
Lemma Lindenbaum_sub G F H H' : {subset G <= thy (@Lindenbaum G F H H')}.
Proof. by move=> v /(extend_subset U F); rewrite thy_Lindenbaum. Qed.

(* The Lindenbaum world does not derive the excluded formula. *)
Lemma Lindenbaum_nd G F H H' : ~ lprf (thy (@Lindenbaum G F H H')) F.
Proof.
move=> /lprfW D; apply: (extend_does_not_derive (L := U) H').
by apply: D => v; rewrite thy_Lindenbaum.
Qed.

End Worlds.

(* Derivability is stable under double negation. *)
Lemma prf_stable G F : ~ ~ lprf G F -> lprf G F.
Proof. by case: (lprfP G F). Qed.

End Lindenbaum.

End CExtend.

(* Intuitionistic Lindenbaum extension of a context by a list of
   formulas: a formula is added unless it makes the context derive the
   excluded formula. *)
Module IExtend.

Section Extend.

Variables (X : eqType) (P : seq X -> X -> Prop) (Pb : seq X -> X -> bool).
Hypothesis PP : forall G s, reflect (P G s) (Pb G s).

Implicit Types (G O L : seq X) (a b A B : X).

Definition single_extend O A a := if Pb (a :: O) A then O else a :: O.

Fixpoint extend O A L :=
  if L is a :: L' then single_extend (extend O A L') A a else O.

(* A single extension contains the context. *)
Lemma single_extend_subcontext A O B : {subset O <= single_extend O A B}.
Proof. by rewrite /single_extend; case: Pb => // v; apply: sub_cons. Qed.

(* A single extension either leaves the context unchanged or adds the
   formula. *)
Lemma extend_two_possibilites G A B :
  (single_extend G A B = G /\ P (B :: G) A) \/
  (single_extend G A B = B :: G /\ ~ P (B :: G) A).
Proof. by rewrite /single_extend; case: PP; [left|right]. Qed.

(* An extension does not derive the excluded formula. *)
Lemma extend_does_not_derive O A L : ~ P O A -> ~ P (extend O A L) A.
Proof.
elim: L => //= a L IH /IH nA.
by case: (extend_two_possibilites (extend O A L) A a) => -[->].
Qed.

(* An extension contains the context. *)
Lemma extend_subset O L A : {subset O <= extend O A L}.
Proof. by elim: L => //= a L IH v /IH; apply: single_extend_subcontext. Qed.

(* An extension is included in the context and the list. *)
Lemma extend_locally_easy_subset O A L : {subset extend O A L <= O ++ L}.
Proof.
elim: L => /= [|a L IH] v; first by rewrite cats0.
rewrite /single_extend mem_cat inE; case: Pb => [/IH|];
  first by rewrite mem_cat => /orP[]->; rewrite ?orbT.
by rewrite inE => /predU1P[->|/IH]; rewrite ?eqxx ?orbT // mem_cat =>
  /orP[]->; rewrite ?orbT.
Qed.

(* The extension of a part of the list is included in the list. *)
Lemma extend_locally_subset L A O :
  {subset O <= L} -> {subset extend O A L <= L}.
Proof.
move=> OL v /extend_locally_easy_subset; rewrite mem_cat.
by case/orP=> [/OL|].
Qed.

End Extend.

End IExtend.

(* Completeness of intuitionistic propositional logic for finite Kripke
   models, constructive (phase B2 of SOUNDNESS-PLAN.md).

   Every formula [f] is either provable in a cut-free multi-conclusion
   sequent calculus (G3-style, Dragalin's restriction on the right rule of
   implication), hence true in [Prop] ([prv_sound]), or refuted by a
   finite Kripke model ([countermodel]).  So a formula forced in every
   world of every finite Kripke model holds in [Prop] ([fmp_complete]),
   and with [icheckp_sound] (MesonIConn.v) a checked intuitionistic
   connection proof proves its goal ([icheckp_fsem], and [icheck_fsem]
   for [icheck = icheckp f [::]]).  No axiom.

   The method follows C. Hagemeier and D. Kirst, "Constructive and
   Mechanised Meta-Theory of IEL and Similar Modal Logics" (decision of a
   cut-free calculus, then a finite canonical model of saturated sets of
   subformulas), restricted to IPC and written anew with mathcomp:
   - a node is a signed subformula of [f] ([true]: hypothesis, [false]:
     conclusion); nodes form a [finType] ([seq_sub]) and a sequent is a
     [{set _}] of nodes, so there are finitely many sequents;
   - provability [prv] is the least fixpoint ([fixset]) of one rule step
     over the finite set of sequents: no termination argument is needed;
   - a world of the countermodel is a saturated unprovable sequent, worlds
     are ordered by inclusion of their hypotheses.

   Definitions:
           subs f == the subformulas of f, f included
           rule n == the premises of the invertible rule on the node n
                     (Some [::]: an axiom, None: no invertible rule)
           dual n == the node of the same formula on the other side
   In the section on a formula f:
           nodes s == the nodes of the sequent s, a seq node
             mks p == the sequent of the nodes added by the premise p
            hyps s == the hypotheses of s
   by_rule S s n == s follows from sequents of S by a rule on n
            step S == the sequents that follow from S in one step
               prv == the provable sequents, least fixpoint of step
           valid s == s holds in Prop (env, benv)
             sat s == s is saturated
             world == the saturated unprovable sequents, a finType
     wle w w', wval == the order and the valuation of the countermodel *)

From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From mathcomp Require Import choice fintype finset.
From Meson Require Import MesonCore MesonNC MesonLJ MesonIConn.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* [form] is a countType, through mathcomp's generic trees. *)
Fixpoint enc f : GenTree.tree nat :=
  match f with
  | FAtom k => GenTree.Leaf k
  | FTop => GenTree.Node 0 [::]
  | FBot => GenTree.Node 1 [::]
  | FAnd a b => GenTree.Node 2 [:: enc a; enc b]
  | FOr a b => GenTree.Node 3 [:: enc a; enc b]
  | FImp a b => GenTree.Node 4 [:: enc a; enc b]
  | FBool a => GenTree.Node 5 [:: enc a]
  end.

Fixpoint dec t :=
  match t with
  | GenTree.Leaf k => FAtom k
  | GenTree.Node 0 _ => FTop
  | GenTree.Node 2 [:: a; b] => FAnd (dec a) (dec b)
  | GenTree.Node 3 [:: a; b] => FOr (dec a) (dec b)
  | GenTree.Node 4 [:: a; b] => FImp (dec a) (dec b)
  | GenTree.Node 5 [:: a] => FBool (dec a)
  | _ => FBot
  end.

Lemma encK : cancel enc dec.
Proof. by elim=> //= [a -> b ->|a -> b ->|a -> b ->|a ->]. Qed.

(* HB derives eqType, choiceType and countType at once; the projections
   it declares again for the intermediate structures are only noise. *)
#[warnings="-redundant-canonical-projection"]
HB.instance Definition _ := Countable.copy form (can_type encK).

Fixpoint subs f :=
  f :: match f with
       | FAnd a b | FOr a b | FImp a b => subs a ++ subs b
       | FBool a => subs a
       | _ => [::]
       end.

(* A formula is its own subformula. *)
Lemma subs_refl g : g \in subs g.
Proof. by case: g => *; apply: mem_head. Qed.

(* A subformula of a subformula is a subformula. *)
Lemma subs_trans f g h : g \in subs f -> h \in subs g -> h \in subs f.
Proof.
elim: f => [k|||a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa] /=;
  rewrite in_cons => /predU1P[-> //|]; rewrite ?in_cons ?mem_cat //.
all: by [case/orP=> [/IHa|/IHb] /[apply] ->; rewrite ?orbT
        |move/IHa/[apply] ->; rewrite orbT].
Qed.

(* The invertible rules: [rule n] lists the premises of the rule on the
   node [n], a premise being the hypotheses and conclusions it adds;
   [Some [::]] closes the sequent, [None]: no invertible rule. *)
Definition rule (n : node) : option (seq (seq form * seq form)) :=
  match n with
  | (true, FBot) | (false, FTop) => Some [::]
  | (true, FAnd a b) => Some [:: ([:: a; b], [::])]
  | (true, FOr a b) => Some [:: ([:: a], [::]); ([:: b], [::])]
  | (true, FImp a b) => Some [:: ([::], [:: a]); ([:: b], [::])]
  | (true, FBool a) => Some [:: ([:: a], [::])]
  | (false, FAnd a b) => Some [:: ([::], [:: a]); ([::], [:: b])]
  | (false, FOr a b) => Some [:: ([::], [:: a; b])]
  | (false, FBool a) => Some [:: ([::], [:: a])]
  | _ => None
  end.

(* The rules only add subformulas of the node they decompose. *)
Lemma rule_subs n ps p g :
  rule n = Some ps -> p \in ps -> g \in p.1 ++ p.2 -> g \in subs n.2.
Proof.
case: n => -[] [k|||a b|a b|a b|a] //= [<-]; rewrite !inE.
all: rewrite ?in_nil ?mem_cat //; do ?case/orP; move/eqP=> -> /=.
all: rewrite !inE ?in_nil ?orbF; do ?case/orP.
all: by move/eqP->; rewrite subs_refl ?orbT.
Qed.

Definition dual (n : node) : node := (~~ n.1, n.2).

Section Calculus.

Variable f : form.

(* The nodes: the signed subformulas of [f]. *)
Definition univ := [seq (b, g) | b <- [:: true; false], g <- subs f].

(* A node is in the universe when its formula is a subformula of [f]. *)
Lemma in_univ b g : ((b, g) \in univ) = (g \in subs f).
Proof.
apply/allpairsP/idP => [[[b' g'] /= [_ ? [_ ->]]] //|gf].
by exists (b, g); case: b.
Qed.

Local Notation T := (seq_sub univ).

Definition sequent := {set T}.

Implicit Types (s A B : sequent) (S : {set sequent}).

Definition nodes s := [seq val x | x in s].
Definition mks (p : seq form * seq form) : sequent :=
  [set x | (val x).2 \in if (val x).1 then p.1 else p.2].
Definition hyps s : sequent := s :&: [set x | (val x).1].

(* [s] follows from sequents of [S] by an axiom, an invertible rule, or
   the right rule of implication on its node [n] (which keeps the
   hypotheses only). *)
Definition by_rule S s (n : node) :=
  [|| dual n \in nodes s,
      oapp (all (fun p => s :|: mks p \in S)) false (rule n)
    | if n is (false, FImp a b) then hyps s :|: mks ([:: a], [:: b]) \in S
      else false].

Definition step S := [set s | has (by_rule S s) (nodes s)].

Definition prv := fixset step.

(* [step] is monotone. *)
Lemma step_mono : {homo step : S S' / S \subset S'}.
Proof.
move=> S S' /subsetP SS'; apply/subsetP => s; rewrite !inE.
apply: sub_has => n; rewrite /by_rule => /or3P[-> //|H|H]; apply/or3P.
  by apply: Or32; case: (rule n) H => //= ps; apply: sub_all => p /SS'.
by apply: Or33; case: n H => -[] [] // a b /SS'.
Qed.

(* [prv] is closed under the rules. *)
Lemma prvK : step prv = prv.
Proof. exact: fixsetK step_mono. Qed.

Lemma mem_nodes s x : (val x \in nodes s) = (x \in s).
Proof. by rewrite mem_map ?mem_enum //; apply: val_inj. Qed.

Lemma nodesP s n : reflect (exists2 x, x \in s & n = val x) (n \in nodes s).
Proof.
by apply: (iffP mapP) => -[x xs ->]; exists x; rewrite ?mem_enum in xs *.
Qed.

Lemma nodesU A B n :
  (n \in nodes (A :|: B)) = (n \in nodes A) || (n \in nodes B).
Proof.
apply/nodesP/orP => [[x + ->]|[] /nodesP[x xs ->]]; rewrite ?mem_nodes.
- by move/setUP.
- by exists x; rewrite // inE xs.
by exists x; rewrite // inE xs orbT.
Qed.

Lemma nodes_mks p b g :
  ((b, g) \in nodes (mks p)) = (g \in subs f) && (g \in if b then p.1 else p.2).
Proof.
rewrite -(in_univ b); apply/nodesP/andP => [[x + E]|[bg gp]].
  by rewrite inE -E => gp; rewrite E ssvalP.
by exists (SeqSub bg); rewrite ?inE.
Qed.

Lemma nodes_hyps s n : (n \in nodes (hyps s)) = n.1 && (n \in nodes s).
Proof.
apply/nodesP/andP => [[x + ->]|[n1 /nodesP[x xs En]]].
  by rewrite !inE mem_nodes => /andP[].
by exists x; rewrite // !inE xs -En.
Qed.

Lemma nodesS A B : A \subset B -> {subset nodes A <= nodes B}.
Proof. by move=> /subsetP AB n /nodesP[x /AB xB ->]; rewrite mem_nodes. Qed.

Section Soundness.

Variables (env : seq Prop) (benv : seq bool).

Local Notation asem := (asem env benv).

(* A sequent holds in [Prop]: its hypotheses imply one of its conclusions. *)
Definition valid s := (forall g, (true, g) \in nodes s -> asem g) ->
  exists2 g, (false, g) \in nodes s & asem g.

(* The invertible rules are sound. *)
Lemma valid_rule s n ps : n \in nodes s -> rule n = Some ps ->
  {in ps, forall p, valid (s :|: mks p)} -> valid s.
Proof.
move=> sn Ens Hps Hs; set C := exists2 g, _ & _.
have prem p : p \in ps -> {in p.1, forall g, asem g} ->
    {in p.2, forall g, asem g -> C} -> C.
  move=> /Hps Hv H1 H2; have [g|g] := Hv; rewrite nodesU nodes_mks /=.
    by case/orP=> [/Hs|/andP[_ /H1]].
  by case/orP=> [|/andP[_ /H2]//]; exists g.
have p1 (x : seq form * seq form) y : x \in x :: y by apply: mem_head.
have p2 (x y : seq form * seq form) : y \in [:: x; y].
  by rewrite !inE eqxx orbT.
case: n sn Ens => -[] [k|||a b|a b|a b|a] //= sn [<-] in prem *.
- by case: (Hs _ sn).
- by case: (Hs _ sn) => Ha Hb; apply: prem (p1 _ _) _ _ => g //=;
    rewrite !inE => /orP[]/eqP->.
- by case: (Hs _ sn) => [Ha|Hb];
    [apply: prem (p1 _ _) _ _|apply: prem (p2 _ _) _ _] => g //=;
    rewrite inE => /eqP->.
- apply: (prem) (p1 _ _) _ _ => g //=; rewrite inE => /eqP-> Ha.
  by apply: prem (p2 _ _) _ _ => h //=; rewrite inE => /eqP->; apply: Hs sn Ha.
- by apply: prem (p1 _ _) _ _ => g //=; rewrite inE => /eqP->; apply: Hs sn.
- by exists FTop.
- apply: (prem) (p1 _ _) _ _ => g //=; rewrite inE => /eqP-> Ha.
  by apply: prem (p2 _ _) _ _ => h //=; rewrite inE => /eqP-> Hb;
    exists (FAnd a b).
- by apply: prem (p1 _ _) _ _ => g //=; rewrite !inE => /orP[]/eqP-> Hg;
    exists (FOr a b) => //; [left|right].
- by apply: prem (p1 _ _) _ _ => g //=; rewrite inE => /eqP-> Hg;
    exists (FBool a).
Qed.

(* A step from valid sequents gives a valid sequent. *)
Lemma valid_step S s : {in S, forall s', valid s'} -> s \in step S -> valid s.
Proof.
move=> HS; rewrite inE => /hasP[n sn] /or3P[Hd|Hr|Hi] Hs.
- by case: n sn Hd => -[] g /= sn Hd; exists g => //; apply: Hs.
- case E: (rule n) Hr => [ps|] //= /allP Hps.
  by apply: valid_rule sn E _ Hs => p /Hps /HS.
case: n sn Hi => -[] [k|||a b|a b|a b|a] //= sn /HS Hv.
exists (FImp a b) => // Ha.
have [g|g] := Hv; rewrite nodesU nodes_hyps nodes_mks /=.
  by case/orP=> [/Hs|/andP[_]]; rewrite ?inE // => /eqP->.
by case/andP=> _; rewrite inE => /eqP->.
Qed.

(* Provable sequents are valid. *)
Lemma prv_valid s : s \in prv -> valid s.
Proof.
rewrite /prv /fixset; elim: #|_| s => [|k IH] s /=; first by rewrite inE.
by apply: valid_step => s' /IH.
Qed.

End Soundness.

(* A sequent is saturated when each invertible rule on one of its nodes
   has a premise already included in it. *)
Definition sat s :=
  all (fun n => oapp (has (fun p => mks p \subset s)) true (rule n)) (nodes s).

Definition good s := (s \notin prv) && sat s.

(* Every unprovable sequent extends to a saturated unprovable one. *)
Lemma saturate s : s \notin prv -> exists2 s', good s' & s \subset s'.
Proof.
have [k] := ubnP #|~: s|; elim: k s => // k IH s Hk Hs.
have [Hsat|/allPn[n sn]] := boolP (sat s); first by exists s; rewrite /good ?Hs.
case E: (rule n) => [ps|] //= /hasPn Hps.
move: Hs; rewrite -prvK inE => /hasPn/(_ n sn); rewrite /by_rule E /=.
case/norP=> _ /norP[/allPn[p Hp Hsp] _].
have Hlt : #|~: (s :|: mks p)| < k.
  rewrite -ltnS (leq_trans _ Hk) // ltnS proper_card //.
  by rewrite properC properUl // Hps.
have [s' Hs' Hss'] := IH _ Hlt Hsp; exists s' => //.
exact: subset_trans (subsetUl _ _) Hss'.
Qed.

(* No rule derives an unprovable sequent from provable ones. *)
Lemma notprv s n : s \notin prv -> n \in nodes s -> ~~ by_rule prv s n.
Proof. by rewrite -{1}prvK inE => /hasPn H /H. Qed.

(* The formula of a node is a subformula of [f]. *)
Lemma nodes_subs s b g : (b, g) \in nodes s -> g \in subs f.
Proof. by case/nodesP=> x _ E; rewrite -(in_univ b) E ssvalP. Qed.

(* In a saturated sequent, some premise of each invertible rule is
   included. *)
Lemma sat_rule s n ps : sat s -> n \in nodes s -> rule n = Some ps ->
  exists2 p, p \in ps &
    forall b g, g \in (if b then p.1 else p.2) -> (b, g) \in nodes s.
Proof.
move=> /allP/(_ n) H sn E; move: {H}(H sn); rewrite E.
case/hasP=> p Hp /nodesS sub.
exists p => // b g Hg; apply: sub; rewrite nodes_mks Hg andbT.
case: n sn E => b' h sn E; apply: subs_trans (nodes_subs sn) (rule_subs E Hp _).
by rewrite mem_cat; case: b Hg => ->; rewrite ?orbT.
Qed.

(* The canonical finite model. *)
Definition world := {s : sequent | good s}.

Definition wle (w w' : world) := hyps (val w) \subset hyps (val w').

Definition wval k (w : world) := (true, FAtom k) \in nodes (val w).

(* Truth lemma: a world forces its hypotheses and not its conclusions. *)
Lemma truth g (w : world) b :
  (b, g) \in nodes (val w) -> forces wle wval w g = b.
Proof.
elim: g w b => [k|||a IHa c IHc|a IHa c IHc|a IHa c IHc|a IHa] w b gw;
  have /andP[Hs Hsat] := valP w; case: b gw => gw //=.
- by apply/negbTE; case/norP: (notprv Hs gw).
- by case: (sat_rule Hsat gw erefl).
- by case: (sat_rule Hsat gw erefl).
- have [p] := sat_rule Hsat gw erefl; rewrite inE => /eqP-> /= H.
  by rewrite (IHa w true) ?(IHc w true) // H ?inE ?eqxx ?orbT.
- have [p] := sat_rule Hsat gw erefl; rewrite !inE => /orP[]/eqP-> /= H.
    by rewrite (IHa w false) // H ?inE.
  by rewrite (IHc w false) ?andbF // H ?inE.
- have [p] := sat_rule Hsat gw erefl; rewrite !inE => /orP[]/eqP-> /= H.
    by rewrite (IHa w true) // H ?inE.
  by rewrite (IHc w true) ?orbT // H ?inE.
- have [p] := sat_rule Hsat gw erefl; rewrite inE => /eqP-> /= H.
  by rewrite (IHa w false) ?(IHc w false) // H ?inE ?eqxx ?orbT.
- apply/forallP => w'; apply/implyP => /nodesS Hle.
  have gw' : (true, FImp a c) \in nodes (val w').
    by move: (Hle (true, FImp a c)); rewrite !nodes_hyps gw; apply.
  have /andP[_ Hsat'] := valP w'.
  have [p] := sat_rule Hsat' gw' erefl; rewrite !inE => /orP[]/eqP-> /= H.
    by rewrite (IHa w' false) // H ?inE.
  by rewrite (IHc w' true) ?implybT // H ?inE.
- have := notprv Hs gw; rewrite /by_rule /= => /norP[_ Hp].
  have [s' gs' /[!subUset]/andP[hs' ms']] := saturate Hp.
  have sub := subs_trans (nodes_subs gw).
  have as' : (true, a) \in nodes s'.
    apply: (nodesS ms'); rewrite nodes_mks inE eqxx sub //=.
    by rewrite inE mem_cat subs_refl orbT.
  have cs' : (false, c) \in nodes s'.
    apply: (nodesS ms'); rewrite nodes_mks inE eqxx sub //=.
    by rewrite inE mem_cat subs_refl !orbT.
  pose w' : world := exist _ s' gs'.
  apply/negbTE/forallPn; exists w'; rewrite !negb_imply.
  rewrite (IHa w' true as') (IHc w' false cs').
  by rewrite /wle /hyps subsetI subsetIr !andbT.
- have [p] := sat_rule Hsat gw erefl; rewrite inE => /eqP-> /= H.
  by rewrite (IHa w true) // H ?inE.
- have [p] := sat_rule Hsat gw erefl; rewrite inE => /eqP-> /= H.
  by rewrite (IHa w false) // H ?inE.
Qed.

(* The canonical model is a Kripke model. *)
Lemma wle_refl : reflexive wle.
Proof. by move=> w; apply: subxx. Qed.

Lemma wle_trans : transitive wle.
Proof. by move=> w2 w1 w3; apply: subset_trans. Qed.

Lemma wval_mono k w w' : wle w w' -> wval k w -> wval k w'.
Proof.
rewrite /wval => /nodesS Hle Hk.
by move: (Hle (true, FAtom k)); rewrite !nodes_hyps Hk; apply.
Qed.

(* The sequent with [f] as only conclusion. *)
Definition goal := mks ([::], [:: f]).

(* If [f] is not provable, a world of the canonical model does not force
   it. *)
Lemma countermodel :
  goal \notin prv -> exists w : world, ~~ forces wle wval w f.
Proof.
move=> /saturate[s Hg Hs]; exists (exist _ s Hg).
rewrite (truth (b := false)) //.
by apply: (nodesS Hs); rewrite nodes_mks subs_refl inE /=.
Qed.

End Calculus.

(* If [f] is provable, it holds in [Prop]. *)
Theorem prv_sound env benv f : goal f \in prv f -> asem env benv f.
Proof.
move=> /(@prv_valid _ env benv)[g|g]; rewrite nodes_mks /= ?inE ?andbF //.
by case/andP=> _ /eqP->.
Qed.

(* A formula forced in every finite Kripke model holds in [Prop]. *)
Theorem fmp_complete env benv f :
  (forall (W : finType) (le : rel W) (val : nat -> W -> bool),
     reflexive le -> transitive le ->
     (forall k w w', le w w' -> val k w -> val k w') ->
     forall w, forces le val w f) ->
  asem env benv f.
Proof.
move=> Hf; have [/prv_sound//|/countermodel[w]] := boolP (goal f \in prv f).
by rewrite Hf //; [apply: wle_refl|apply: wle_trans|apply: wval_mono].
Qed.

(* A checked intuitionistic connection proof proves its goal, whatever
   the positions [rs] where the path of the model prefers the second
   child. *)
Theorem icheckp_fsem env benv f rs t : icheckp (flat false f) rs t -> fsem env benv f.
Proof.
move=> /icheckp_sound H.
by apply/fsem_sem/(asem_flat env benv); apply: fmp_complete.
Qed.

(* The same with no position [rs]. *)
Theorem icheck_fsem env benv f t : icheck (flat false f) t -> fsem env benv f.
Proof. exact: icheckp_fsem. Qed.

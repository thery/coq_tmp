(* The sequent calculus of IEL: weakening, inversion, cut elimination,
   agreement with natural deduction, disjunction property.

   Transcription in mathcomp style of the first half of the file
   decidability.v (and of the context functions of toolbox.v) of
   C. Hagemeier and D. Kirst, "Constructive and Mechanised Meta-Theory of
   IEL and Similar Modal Logics" (Coq development, github uds-psl/
   intuitionistic-epistemic-logic, branch extension).  Private comparison
   copy, not to be published.

   Rules are data: a calculus is a function [prems] giving, for each
   sequent, the list of the premise lists of the rules that conclude it.
   Derivability, heights and the transport of derivations along a
   relation ([liftable]) are defined once for all calculi; weakening and
   height-preserving inversion are instances of the transport.  The rules
   of IEL are shapes: a premise is a context operation and a succedent
   ([None] for the succedent of the conclusion), so that a left rule only
   depends on its principal formula.

   Definitions:
         derivable prems s == s has a derivation with the rules prems
         derivh prems n s == the same, with a derivation of height <= n
      liftable prems R == derivations can be transported along R
           remNotK G == the formulas s such that K s is in G
              unK G == G and remNotK G: the context of the premise of the
                       right rule for K
    capp box (L, b) G == L ++ G if b, L ++ box G otherwise
        rshapes D u == the right rules for u (and the rule of IEL for D)
       lshapes u a == the left rules for a (and the axioms)
         gen D G s == the cut-free sequent calculus
      genh D n G s == the same, with derivations of height at most n *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Meson Require Import iel_forms iel_nd.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Fixpoint allp (T : Type) (P : T -> Prop) s :=
  if s is x :: s' then P x /\ allp P s' else True.

(* A property of all the elements of a list is a conjunction. *)
Lemma allpP (T : eqType) (P : T -> Prop) s :
  allp P s <-> forall x, x \in s -> P x.
Proof.
elim: s => //= x s IH; split=> [[Px /IH H] y /predU1P[->|/H]//|H].
by split; [apply/H/mem_head|apply/IH => y /predU1r/H].
Qed.

Section Derivations.

Variables (S : eqType) (prems : S -> seq (seq S)).

Implicit Types (s : S) (ps : seq S) (R : S -> S -> Prop).

Inductive derivable s : Prop :=
  Derivable ps of ps \in prems s & (forall p, p \in ps -> derivable p).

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
elim=> {}s ps Hps _ IH.
suff [n Hn] : exists n, forall p, p \in ps -> derivh n p.
  by exists n.+1, ps.
elim: ps {Hps} IH => [|p ps IHps] IH; first by exists 0.
have [n1 H1] := IH p (mem_head _ _).
have [n2 H2] : exists n, forall q, q \in ps -> derivh n q.
  by apply: IHps => q Hq; apply: IH; rewrite inE Hq orbT.
exists (maxn n1 n2) => q /predU1P[->|/H2];
  [apply: derivh_leq H1|apply: derivh_leq]; by rewrite ?leq_maxl ?leq_maxr.
Qed.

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

Implicit Types (D : dtype) (G O : seq form) (s t u : form).

Definition remNotK G := pmap (fun f => if f is K s then Some s else None) G.
Definition unK G := G ++ remNotK G.

(* The unboxed formulas of a context. *)
Lemma remNotK_in_iff G s : (s \in remNotK G) = (K s \in G).
Proof.
rewrite mem_pmap; apply/mapP/idP => [[[] // x Hx [->]] //|Hs].
by exists (K s).
Qed.

(* The formulas of [unK G]. *)
Lemma unK_in_iff G s : (s \in unK G) = (s \in G) || (K s \in G).
Proof. by rewrite mem_cat remNotK_in_iff. Qed.

(* [unK] is monotone. *)
Lemma unK_incl G O : {subset G <= O} -> {subset unK G <= unK O}.
Proof.
by move=> GO s; rewrite !unK_in_iff => /orP[/GO|/GO] ->; rewrite ?orbT.
Qed.

(* A context is in its [unK]. *)
Lemma unK_sub G : {subset G <= unK G}.
Proof. by move=> s; rewrite unK_in_iff => ->. Qed.

Definition notK G := [seq f <- G | if f is K _ then false else true].

(* [remNotK] is monotone. *)
Lemma remNotK_subset G O : {subset G <= O} -> {subset remNotK G <= remNotK O}.
Proof. by move=> GO s; rewrite !remNotK_in_iff => /GO. Qed.

(* A context splits into its unboxed part and its boxed part. *)
Lemma unK_justKNoK G : perm_eq G (notK G ++ map K (remNotK G)).
Proof.
elim: G => // -[a|a b|a b|a b||k] G IH //=; rewrite ?perm_cons //.
by rewrite perm_sym -cat1s perm_catCA /= perm_cons perm_sym.
Qed.

(* Inclusion in an extended context. *)
Lemma sub_cons2 G O x : {subset G <= O} -> {subset x :: G <= x :: O}.
Proof.
by move=> GO u; rewrite !inE => /predU1P[->|/GO->]; rewrite ?eqxx ?orbT.
Qed.

(* Inclusion in an extended context. *)
Lemma sub_cons x G : {subset G <= x :: G}.
Proof. by move=> v Hv; rewrite inE Hv orbT. Qed.

(* Inclusion in a context extended with the cut formula. *)
Lemma sub_cut B G O x : {subset G <= B :: O} -> {subset x :: G <= B :: x :: O}.
Proof.
move=> GO u; rewrite !inE => /predU1P[->|/GO]; first by rewrite eqxx orbT.
by rewrite inE => /orP[->|->]; rewrite ?orbT.
Qed.

Section Properties.

Variable E : seq form -> form -> Prop.

Definition Monotonicity := forall G O s, {subset G <= O} -> E G s -> E O s.
Definition Reflexivity := forall G s, s \in G -> E G s.
Definition Cut := forall G s t, E G s -> E (s :: G) t -> E G t.
Definition Consistency := exists s, ~ E [::] s.
Definition CharFal := forall G, E G ⊥ <-> forall s, E G s.
Definition CharImp := forall G s t, E G (s ⊃ t) <-> E (s :: G) t.
Definition CharAnd :=
  forall G s t, E G (s ∧ t) <-> forall u, E [:: s, t & G] u -> E G u.
Definition CharOr :=
  forall G s t, E G (s ∨ t) <-> forall u, E (s :: G) u -> E (t :: G) u -> E G u.

End Properties.

Definition capp box (o : seq form * bool) G := o.1 ++ if o.2 then G else box G.
Arguments capp box !o G /.

(* A context operation with a monotone box is monotone. *)
Lemma capp_sub box o G O :
  (forall G O, {subset G <= O} -> {subset box G <= box O}) ->
  {subset G <= O} -> {subset capp box o G <= capp box o O}.
Proof.
move=> boxW GO v; rewrite !mem_cat => /orP[->//|].
by case: o.2 => [/GO|/(boxW _ _ GO)] ->; rewrite orbT.
Qed.

Definition premise := (seq form * bool * option form)%type.

Definition rshapes D u : seq (seq premise) :=
  (if D is normal then [:: [:: ([::], true, Some (K ⊥))]] else [::]) ++
  match u with
  | s ⊃ t => [:: [:: ([:: s], true, Some t)]]
  | s ∧ t => [:: [:: ([::], true, Some s); ([::], true, Some t)]]
  | s ∨ t => [:: [:: ([::], true, Some s)]; [:: ([::], true, Some t)]]
  | K s => [:: [:: ([::], false, Some s)]]
  | _ => [::]
  end.

Definition lshapes u a : seq (seq premise) :=
  match a with
  | Var _ => if u == a then [:: [::]] else [::]
  | ⊥ => [:: [::]]
  | s ⊃ t => [:: [:: ([::], true, Some s); ([:: t], true, None)]]
  | s ∧ t => [:: [:: ([:: s; t], true, None)]]
  | s ∨ t => [:: [:: ([:: s], true, None); ([:: t], true, None)]]
  | K _ => [::]
  end.

Definition shapes D G u := rshapes D u ++ flatten [seq lshapes u a | a <- G].

Definition inst G u (sh : seq premise) :=
  [seq (capp unK p.1 G, odflt u p.2) | p <- sh].

Definition prems D (g : seq form * form) :=
  [seq inst g.1 g.2 sh | sh <- shapes D g.1 g.2].

Definition gen D G u := derivable (prems D) (G, u).
Definition genh D n G u := derivh (prems D) n (G, u).

Section Gen.

Variable D : dtype.

Local Notation gen := (gen D).
Local Notation genh := (genh D).

Definition gens G u (sh : seq premise) :=
  allp (fun p => gen (capp unK p.1 G) (odflt u p.2)) sh.
Definition genhs n G u (sh : seq premise) :=
  allp (fun p => genh n (capp unK p.1 G) (odflt u p.2)) sh.

(* A rule whose premises are derivable. *)
Lemma gen_rule G u sh : sh \in shapes D G u -> gens G u sh -> gen G u.
Proof.
move=> Hsh /allpP H; apply: (Derivable (ps := inst G u sh)).
  exact: map_f.
by move=> _ /mapP[p /H Hp ->].
Qed.

(* A rule whose premises are derivable with height [n]. *)
Lemma genh_rule n G u sh : sh \in shapes D G u -> genhs n G u sh ->
  genh n.+1 G u.
Proof.
move=> Hsh /allpP H; exists (inst G u sh); first exact: map_f.
by move=> _ /mapP[p /H Hp ->].
Qed.

(* Induction on derivations: a property preserved by every rule holds for
   every derivable sequent. *)
Lemma gen_ind (P : seq form -> form -> Prop) :
  (forall G u sh, sh \in shapes D G u -> gens G u sh ->
     allp (fun p => P (capp unK p.1 G) (odflt u p.2)) sh -> P G u) ->
  forall G u, gen G u -> P G u.
Proof.
move=> HP; suff H g : derivable (prems D) g -> P g.1 g.2 by move=> G u /H.
elim=> -[G u] _ /mapP[sh Hsh ->] H IH; apply: HP Hsh _ _; apply/allpP => p.
  by move=> /(map_f (fun p => (capp unK p.1 G, odflt u p.2))) /H.
by move=> /(map_f (fun p => (capp unK p.1 G, odflt u p.2))) /IH.
Qed.

(* A derivable sequent is the conclusion of a rule with derivable
   premises. *)
Lemma genE G u : gen G u -> exists2 sh, sh \in shapes D G u & gens G u sh.
Proof. by move: G u; apply: gen_ind => G u sh Hsh H _; exists sh. Qed.

(* The right rules and the left rules of the formulas of the context are
   rules. *)
Lemma shapesR G u sh : sh \in rshapes D u -> sh \in shapes D G u.
Proof. by move=> H; rewrite mem_cat H. Qed.

Lemma shapesL G u a sh : a \in G -> sh \in lshapes u a -> sh \in shapes D G u.
Proof.
move=> aG Hsh; rewrite mem_cat; apply/orP; right.
by apply/flatten_mapP; exists a.
Qed.

Lemma rIR G s t : [:: ([:: s], true, Some t)] \in shapes D G (s ⊃ t).
Proof. by apply: shapesR; case: D; rewrite !inE eqxx ?orbT. Qed.

Lemma rAR G s t :
  [:: ([::], true, Some s); ([::], true, Some t)] \in shapes D G (s ∧ t).
Proof. by apply: shapesR; case: D; rewrite !inE eqxx ?orbT. Qed.

Lemma rOR1 G s t : [:: ([::], true, Some s)] \in shapes D G (s ∨ t).
Proof. by apply: shapesR; case: D; rewrite !inE eqxx ?orbT. Qed.

Lemma rOR2 G s t : [:: ([::], true, Some t)] \in shapes D G (s ∨ t).
Proof. by apply: shapesR; case: D; rewrite !inE eqxx ?orbT. Qed.

Lemma rKI G s : [:: ([::], false, Some s)] \in shapes D G (K s).
Proof. by apply: shapesR; case: D; rewrite !inE eqxx ?orbT. Qed.

Lemma rKB G u : D = normal -> [:: ([::], true, Some (K ⊥))] \in shapes D G u.
Proof. by move=> ED; apply: shapesR; rewrite ED mem_head. Qed.

Lemma genV G k : Var k \in G -> gen G (Var k).
Proof.
by move=> Hk; apply: (gen_rule (sh := [::]) (shapesL Hk _)); rewrite //= eqxx.
Qed.

Lemma genF G u : ⊥ \in G -> gen G u.
Proof. by move=> Hb; apply: gen_rule (shapesL Hb (mem_head _ _)) _. Qed.

Lemma genIR G s t : gen (s :: G) t -> gen G (s ⊃ t).
Proof. by move=> H; apply: gen_rule (rIR _ _ _) _. Qed.

Lemma genIL G s t u : s ⊃ t \in G -> gen G s -> gen (t :: G) u -> gen G u.
Proof. by move=> Hi H1 H2; apply: gen_rule (shapesL Hi (mem_head _ _)) _. Qed.

Lemma genAL G s t u : s ∧ t \in G -> gen [:: s, t & G] u -> gen G u.
Proof. by move=> Ha H; apply: gen_rule (shapesL Ha (mem_head _ _)) _. Qed.

Lemma genAR G s t : gen G s -> gen G t -> gen G (s ∧ t).
Proof. by move=> H1 H2; apply: gen_rule (rAR _ _ _) _. Qed.

Lemma genOL G s t u : s ∨ t \in G -> gen (s :: G) u -> gen (t :: G) u ->
  gen G u.
Proof. by move=> Ho H1 H2; apply: gen_rule (shapesL Ho (mem_head _ _)) _. Qed.

Lemma genOR1 G s t : gen G s -> gen G (s ∨ t).
Proof. by move=> H; apply: gen_rule (rOR1 _ _ _) _. Qed.

Lemma genOR2 G s t : gen G t -> gen G (s ∨ t).
Proof. by move=> H; apply: gen_rule (rOR2 _ _ _) _. Qed.

Lemma genKI G s : gen (unK G) s -> gen G (K s).
Proof. by move=> H; apply: gen_rule (rKI _ _) _. Qed.

Lemma genKB G s : D = normal -> gen G (K ⊥) -> gen G s.
Proof. by move=> ED H; apply: gen_rule (rKB _ _ ED) _. Qed.

Definition Rsub (g g' : seq form * form) := g.2 = g'.2 /\ {subset g.1 <= g'.1}.

(* The rules of a context are rules of a larger context. *)
Lemma shapes_sub G O u :
  {subset G <= O} -> {subset shapes D G u <= shapes D O u}.
Proof.
move=> GO sh; rewrite !mem_cat => /orP[->//|/flatten_mapP[a /GO aO Ha]].
by apply/orP; right; apply/flatten_mapP; exists a.
Qed.

(* Derivations are transported to larger contexts. *)
Lemma liftable_sub : liftable (prems D) Rsub.
Proof.
move=> [G u] [O _] _ [/= <- GO] /mapP[sh /(shapes_sub GO) Hsh ->]; right.
exists (inst O u sh); first exact: map_f.
move=> _ /mapP[p Hp ->]; exists (capp unK p.1 G, odflt u p.2) => //.
  exact: map_f.
by split=> //; apply: capp_sub GO; apply: unK_incl.
Qed.

(* Weakening preserves the height. *)
Lemma genhW n G O s : genh n G s -> {subset G <= O} -> genh n O s.
Proof. by move=> H GO; apply: derivh_lift liftable_sub _ H. Qed.

(* Weakening. *)
Lemma genW G O s : gen G s -> {subset G <= O} -> gen O s.
Proof. by move=> H GO; apply: derivable_lift liftable_sub _ H. Qed.

Lemma gen_mono : Monotonicity gen.
Proof. by move=> G O s GO H; apply: genW H GO. Qed.

(* Initial sequents hold for all formulas. *)
Lemma genA : Reflexivity gen.
Proof.
move=> G s; elim: s G => [a IHa|a IHa b IHb|a IHa b IHb|a IHa b IHb||k] G Hs.
- by apply/genKI/IHa; rewrite unK_in_iff Hs orbT.
- apply/genIR/(genIL (s := a) (t := b)); first by rewrite inE Hs orbT.
    by apply: IHa; rewrite mem_head.
  by apply: IHb; rewrite mem_head.
- apply: genAL Hs _; apply: genAR; [apply: IHa|apply: IHb];
  by rewrite !inE eqxx ?orbT.
- apply: genOL Hs _ _; [apply/genOR1/IHa|apply/genOR2/IHb]; exact: mem_head.
- exact: genF.
- exact: genV.
Qed.

(* Permuting the context. *)
Lemma genPerm G O s : gen G s -> perm_eq G O -> gen O s.
Proof. by move=> H /perm_mem GO; apply: genW H _ => u; rewrite GO. Qed.

End Gen.

Arguments shapesL {D G u a sh}.

Arguments genW {D G O s}.

Definition subf s :=
  match s with
  | Imp a b | And a b | Or a b => [:: a; b]
  | K a => [:: a]
  | _ => [::]
  end.

(* Induction on formulas through their immediate subformulas: the
   outer induction of the cut-elimination proofs. *)
Lemma subf_ind (P : form -> Prop) :
  (forall s, (forall u, u \in subf s -> P u) -> P s) -> forall s, P s.
Proof.
move=> H; elim=> [a IHa|a IHa b IHb|a IHa b IHb|a IHa b IHb||k];
  apply: H => //=.
  by move=> u /[!inE] /eqP->.
all: by move=> u /[!inE] /orP[]/eqP->.
Qed.

Section CutElimination.

Variable D : dtype.

Local Notation gen := (gen D).
Local Notation gens := (gens D).

(* An extended context is included in the extended context with the cut
   formula. *)
Lemma sub_cat_cut B L G O : {subset G <= B :: O} ->
  {subset L ++ G <= B :: L ++ O}.
Proof.
move=> GO v; rewrite !(inE, mem_cat) => /orP[->|/GO]; rewrite ?orbT //.
by rewrite inE => /orP[->|->]; rewrite ?orbT.
Qed.

(* The unboxed context, with the cut formula unboxed when it is a box. *)
Lemma unK_cut B G O : {subset G <= B :: O} ->
  {subset unK G <= B :: remNotK [:: B] ++ unK O}.
Proof.
move=> GO v; rewrite unK_in_iff => /orP[]/GO.
all: by rewrite !(inE, mem_cat, unK_in_iff, remNotK_in_iff) => /orP[]->;
  rewrite ?orbT.
Qed.

(* The rules of a context with [B] are the rules of the context without
   [B] and the left rules of [B]. *)
Lemma shapes_cons B G O u sh : {subset G <= B :: O} ->
  sh \in shapes D G u -> sh \in shapes D O u \/ sh \in lshapes u B.
Proof.
move=> GO; rewrite !mem_cat => /orP[->|/flatten_mapP[a /GO]]; first by left.
case/predU1P=> [->|aO Ha]; first by right.
by left; apply/orP; right; apply/flatten_mapP; exists a.
Qed.

(* Cut on [B] in a right premise, given the principal cases: the left
   rules of [B] and the right rule for [K] when [B] is a box. *)
Lemma cut_right B G :
  (forall u sh O, sh \in lshapes u B -> {subset G <= O} -> gens O u sh ->
     gen O u) ->
  (forall L O u, {subset G <= O} -> gen (L ++ remNotK [:: B] ++ unK O) u ->
     gen (L ++ unK O) u) ->
  forall O A, gen O A -> forall O', {subset O <= B :: O'} ->
  {subset G <= O'} -> gen O' A.
Proof.
move=> pL pK; apply: gen_ind => O A sh Hsh _ /allpP IH O' OO' GO'.
have prem p : p \in sh -> gen (capp unK p.1 O') (odflt A p.2).
  move=> /IH {}IH; case: p => [[L []] v] /= in IH *; rewrite /capp /= in IH *.
    by apply: IH => [|w /GO']; [exact: sub_cat_cut|rewrite mem_cat orbC => ->].
  apply: (pK _ _ _ GO'); apply: IH => [|w /GO' /unK_sub].
    exact: sub_cat_cut (unK_cut OO').
  by rewrite !mem_cat => ->; rewrite !orbT.
case: (shapes_cons OO' Hsh) => [/gen_rule|/pL]; apply.
1,3: exact/allpP.
exact: GO'.
Qed.

(* A context is included in its image by a context operation. *)
Lemma capp_sup o G : {subset G <= capp unK o G}.
Proof.
move=> v vG; rewrite mem_cat.
by case: o.2 => /=; rewrite ?(unK_sub vG) ?vG orbT.
Qed.

(* Cut is admissible. *)
Lemma gen_cut : Cut gen.
Proof.
move=> G B; elim/subf_ind: B G => B IHs G A HB; move: G B HB IHs A.
apply: gen_ind => G B sh + /allpP H /allpP IH IHs A HA.
rewrite mem_cat => /orP[|/flatten_mapP[a aG Hl]]; last first.
  case: a aG Hl => [b|s t|s t|s t||k] aG Hl //=; last first.
    move: Hl => /=; case: eqP => // EB _; apply: (genW HA) => v.
    by rewrite inE EB => /predU1P[->|].
  1-4: apply: (gen_rule (@shapesL D _ A _ _ aG Hl)); apply/allpP.
  1-4: move=> -[o [w|]] Hp; first exact: H _ Hp.
  1-4: have := IH _ Hp IHs A; apply; apply: (genW HA); apply: sub_cons2.
  1-4: exact: capp_sup.
rewrite mem_cat => /orP[|Hr].
  case ED: D => //; rewrite inE => /eqP Esh; subst sh; rewrite -ED.
  by apply: (@genKB D G A ED); exact: (H _ (mem_head _ _)).
have cr : (forall u sh O, sh \in lshapes u B -> {subset G <= O} ->
    gens O u sh -> gen O u) ->
  (forall L O u, {subset G <= O} -> gen (L ++ remNotK [:: B] ++ unK O) u ->
    gen (L ++ unK O) u) -> gen G A.
  by move=> pL pK; apply: (cut_right pL pK HA (fun _ x => x)).
case: B IHs IH H HA Hr cr => [b|s t|s t|s t||k] /= IHs IH H HA //; rewrite ?inE.
  move=> /eqP Esh cr; subst sh; apply: cr => // L O u GO Hb.
  have Hu : gen (unK G) b := H _ (mem_head _ _).
  apply: (IHs b (mem_head _ _)).
    by apply: (genW Hu) => w /(unK_incl GO) /sub_catr.
  apply: (genW Hb) => w; rewrite !(inE, mem_cat).
  by case/orP=> [->|/orP[]->]; rewrite ?orbT.
all: have [cs ct] := (IHs s (mem_head _ _), IHs t (mem_last s [:: t])).
- move=> /eqP Esh cr; subst sh; have Hst : gen (s :: G) t := H _ (mem_head _ _).
  apply: cr => // u sh O; rewrite inE => /eqP-> GO [/= Hs [Ht _]].
  apply: (ct _ _ _ Ht); apply: (cs _ _ Hs).
  by apply: (genW Hst); exact: sub_cons2.
- move=> /eqP Esh cr; subst sh; have Hs : gen G s := H _ (mem_head _ _).
  have Ht : gen G t by apply: (H ([::], true, Some t)); rewrite !inE eqxx orbT.
  apply: cr => // u sh O; rewrite inE => /eqP-> GO [/= Hu _].
  apply: ct; first by apply: (genW Ht).
  by apply: (cs _ _ _ Hu); apply: (genW Hs) => w /GO; apply: sub_cons.
case/orP=> /eqP Esh cr; subst sh; apply: cr => // u sh O.
all: rewrite inE => /eqP-> GO [/= H1 [H2 _]].
  exact: cs _ _ (genW (H _ (mem_head _ _)) GO) H1.
exact: ct _ _ (genW (H _ (mem_head _ _)) GO) H2.
Qed.

End CutElimination.

Section Characterisation.

Variable D : dtype.

Local Notation gen := (gen D).

(* Cut against a sequent with a single hypothesis. *)
Lemma genCW G s t : gen G s -> gen [:: s] t -> gen G t.
Proof.
move=> Hs Ht; apply: gen_cut Hs (genW Ht _) => v.
by rewrite inE => /eqP->; rewrite mem_head.
Qed.

(* Falsity entails everything. *)
Lemma gen_fal : CharFal gen.
Proof.
move=> G; split=> [HF s|]; last exact.
by apply: gen_cut HF _; apply/genF/mem_head.
Qed.

(* Implication is characterised by the deduction theorem. *)
Lemma gen_imp : CharImp gen.
Proof.
move=> G s t; split=> [H|]; last exact: genIR.
apply: gen_cut (genW H (@sub_cons _ _)) _.
by apply: (genIL (s := s) (t := t)); rewrite ?mem_head //; apply: genA;
  rewrite !inE eqxx ?orbT.
Qed.

(* Conjunction is characterised by its elimination. *)
Lemma gen_and : CharAnd gen.
Proof.
move=> G s t; split=> [H u Hu|H].
  apply: gen_cut H (genAL (s := s) (t := t) (mem_head _ _) _).
  by apply: (genW Hu) => v; rewrite !inE => /or3P[] ->; rewrite ?orbT.
by apply: H; apply: genAR; apply: genA; rewrite !inE eqxx ?orbT.
Qed.

(* Both conjuncts of a derivable conjunction are derivable. *)
Lemma gen_and_both G s t : gen G (s ∧ t) -> gen G s /\ gen G t.
Proof.
by move=> /gen_and H; split; apply: H; apply: genA; rewrite !inE eqxx ?orbT.
Qed.

(* Disjunction is characterised by its elimination. *)
Lemma gen_or : CharOr gen.
Proof.
move=> G s t; split=> [H u Hs Ht|H].
  apply: gen_cut H (genOL (s := s) (t := t) (mem_head _ _) _ _).
    by apply: (genW Hs) => v; rewrite !inE => /orP[] ->; rewrite ?orbT.
  by apply: (genW Ht) => v; rewrite !inE => /orP[] ->; rewrite ?orbT.
by apply: H; [apply: genOR1|apply: genOR2]; apply/genA/mem_head.
Qed.

(* The sequent calculus is sound for natural deduction. *)
Lemma gen2nd G s : gen G s -> nd D G s.
Proof.
move: G s; apply: gen_ind => G u sh + _ IH.
rewrite mem_cat => /orP[|/flatten_mapP[[b|s t|s t|s t||k] aG]] //=;
  rewrite ?inE.
2-5: move=> /eqP Esh; subst sh; move: IH => /= IH.
- rewrite mem_cat => /orP[|].
    case ED: D => //; rewrite inE => /eqP Esh; subst sh; case: IH => /= IH _.
    by rewrite -ED; apply/ndE/(ndIE (ndIntRefl ED IH)); apply/ndII/ndA/mem_head.
  case: u IH => [b|s t|s t|s t||k] IH //; rewrite ?inE.
  4: by case/orP=> /eqP Esh; subst sh; case: IH => /= H _;
    [apply: ndDIL|apply: ndDIR].
  1-3: move=> /eqP Esh; subst sh; case: IH => /= H1 H2.
  + apply: (ndW (G := G ++ map K (remNotK G))); last first.
      move=> v; rewrite mem_cat => /orP[//|/mapP[w]].
      by rewrite remNotK_in_iff => ? ->.
    apply: (ndKKrupski (L1 := remNotK G)); apply: (ndW H1) => v.
    by rewrite unK_in_iff !mem_cat -remNotK_in_iff => /orP[]->; rewrite ?orbT.
  + exact: ndII.
  by case: H2 => H2 _; apply: ndCI.
- by case: IH => H1 [H2 _]; apply: ndIE (ndII H2) _; apply: ndIE H1; apply: ndA.
- case: IH => IH _; have Ha := ndA D aG.
  exact: ndIE (ndIE (ndII (ndII IH)) (ndCER Ha)) (ndCEL Ha).
- by case: IH => H1 [H2 _]; apply: ndDE (ndA _ aG) (ndII H1) (ndII H2).
- exact/ndE/ndA.
by case: eqP => // -> _; apply: ndA.
Qed.

(* Natural deduction is sound for the sequent calculus. *)
Lemma nd2gen G s : nd D G s -> gen G s.
Proof.
elim=> {G s} [G s Hs|G s _ /gen_fal IH|G s t _ IH|G s t _ IH1 _ IH2|
  G s t _ IH|G s _ IH|G s t _ IH|G s t _ IH|G s t _ IH1 _ IH2|G s t _ IH|
  G s t _ IH|G s t u _ IH1 _ IH2 _ IH3|G s E _ IH].
- exact: genA.
- exact: IH.
- exact: genIR.
- exact/(gen_cut IH2)/gen_imp.
- apply/genIR/(gen_cut (genW IH (@sub_cons _ _)))/genKI.
  apply: (genIL (s := s) (t := t)); last by apply/genA/mem_head.
    by rewrite unK_in_iff !inE eqxx !orbT.
  by apply: genA; rewrite unK_in_iff !inE eqxx !orbT.
- by apply/genKI/(genW IH) => v Hv; rewrite unK_in_iff Hv.
- exact: (proj1 (gen_and_both IH)).
- exact: (proj2 (gen_and_both IH)).
- exact: genAR.
- exact: genOR1.
- exact: genOR2.
- apply: (proj1 (gen_or _ _ _) IH1).
    apply: gen_cut (genW IH2 (@sub_cons _ _)) _.
    apply: (genIL (s := s) (t := u)); first by rewrite mem_head.
      by apply: genA; rewrite !inE eqxx ?orbT.
    by apply/genA/mem_head.
  apply: gen_cut (genW IH3 (@sub_cons _ _)) _.
  apply: (genIL (s := t) (t := u)); first by rewrite mem_head.
    by apply: genA; rewrite !inE eqxx ?orbT.
  by apply/genA/mem_head.
- apply/genIR/(gen_cut (genW IH (@sub_cons _ _))).
  apply: (genKB _ E); apply: genKI.
  apply: (genIL (s := s) (t := ⊥)); first by rewrite unK_in_iff !inE eqxx !orbT.
    by apply: genA; rewrite unK_in_iff !inE eqxx !orbT.
  by apply/genF/mem_head.
Qed.

(* Natural deduction and the sequent calculus agree. *)
Lemma ndgen_iff G s : nd D G s <-> gen G s.
Proof. by split=> [/nd2gen|/gen2nd]. Qed.

(* Disjunction property of the sequent calculus. *)
Lemma disjunction_SC s t : gen [::] (s ∨ t) -> gen [::] s \/ gen [::] t.
Proof.
case/genE=> sh; rewrite /shapes /= cats0 mem_cat => /orP[|].
  case: D => //; rewrite inE => /eqP-> [/= H _].
  by left; apply: (@genKB normal _ _ erefl).
by rewrite !inE => /orP[]/eqP-> [/= H _]; [left|right].
Qed.

(* Disjunction property of natural deduction. *)
Lemma disjunction_ND s t : nd D [::] (s ∨ t) -> nd D [::] s \/ nd D [::] t.
Proof. by move=> /nd2gen/disjunction_SC[] /gen2nd; [left|right]. Qed.

End Characterisation.

Section Height.

Variable D : dtype.

Local Notation gen := (gen D).
Local Notation genh := (genh D).

(* Increasing the bound preserves derivability. *)
Lemma genhS n G s : genh n G s -> genh n.+1 G s.
Proof. exact: derivhS. Qed.

Lemma genhInc n1 n2 G s : genh n1 G s -> n1 <= n2 -> genh n2 G s.
Proof. by move=> H le; apply: derivh_leq le H. Qed.

(* A sequent is derivable if and only if it has a derivation of bounded
   height. *)
Lemma genh_iff_gen G s : gen G s <-> exists n, genh n G s.
Proof. exact: derivableP. Qed.

(* Case analysis on a derivation of bounded height: the last rule is an
   axiom at height 0, otherwise its premises have smaller height. *)
Lemma genhE n G u : genh n G u -> exists2 sh, sh \in shapes D G u &
  if n is m.+1 then genhs D m G u sh else sh = [::].
Proof.
case: n => [|m] [_ /mapP[sh Hsh ->] H]; exists sh => //.
  by case: sh {Hsh} H => // p sh /(_ _ (mem_head _ _)).
by apply/allpP => p /(map_f (fun p => (capp unK p.1 G, odflt u p.2))) /H.
Qed.

(* An axiom has height 0. *)
Lemma genh_ax G u : [::] \in shapes D G u -> genh 0 G u.
Proof. by move=> H; exists [::] => //; apply: (map_f (inst G u) H). Qed.

Lemma genhV G k : Var k \in G -> genh 0 G (Var k).
Proof. by move=> Hk; apply/genh_ax/(shapesL Hk); rewrite /= eqxx. Qed.

Lemma genhF G u : ⊥ \in G -> genh 0 G u.
Proof. by move=> Hb; apply/genh_ax/(shapesL Hb (mem_head _ _)). Qed.

Lemma genhIR n G s t : genh n (s :: G) t -> genh n.+1 G (s ⊃ t).
Proof. by move=> H; apply: genh_rule (rIR _ _ _ _) _. Qed.

Lemma genhIL n G s t u : s ⊃ t \in G -> genh n G s -> genh n (t :: G) u ->
  genh n.+1 G u.
Proof. by move=> Hi H1 H2; apply: genh_rule (shapesL Hi (mem_head _ _)) _. Qed.

Lemma genhAL n G s t u : s ∧ t \in G -> genh n [:: s, t & G] u ->
  genh n.+1 G u.
Proof. by move=> Ha H; apply: genh_rule (shapesL Ha (mem_head _ _)) _. Qed.

Lemma genhAR n G s t : genh n G s -> genh n G t -> genh n.+1 G (s ∧ t).
Proof. by move=> H1 H2; apply: genh_rule (rAR _ _ _ _) _. Qed.

Lemma genhOL n G s t u : s ∨ t \in G -> genh n (s :: G) u ->
  genh n (t :: G) u -> genh n.+1 G u.
Proof. by move=> Ho H1 H2; apply: genh_rule (shapesL Ho (mem_head _ _)) _. Qed.

Lemma genhOR1 n G s t : genh n G s -> genh n.+1 G (s ∨ t).
Proof. by move=> H; apply: genh_rule (rOR1 _ _ _ _) _. Qed.

Lemma genhOR2 n G s t : genh n G t -> genh n.+1 G (s ∨ t).
Proof. by move=> H; apply: genh_rule (rOR2 _ _ _ _) _. Qed.

Lemma genhKI n G s : genh n (unK G) s -> genh n.+1 G (K s).
Proof. by move=> H; apply: genh_rule (rKI _ _ _) _. Qed.

Lemma genhKB n G s : D = normal -> genh n G (K ⊥) -> genh n.+1 G s.
Proof. by move=> ED H; apply: genh_rule (rKB _ _ ED) _. Qed.

Definition Rrem B (L : seq form) (g g' : seq form * form) :=
  [/\ g.2 = g'.2, {subset g.1 <= B :: g'.1} & {subset L <= g'.1}].

(* Height-preserving removal of a left formula [B], not a box, from a
   context that contains [L], when each left rule of [B] has a premise
   that only adds formulas of [L]. *)
Lemma genh_inv B (L : seq form) n G O u : remNotK [:: B] = [::] ->
  (forall v sh, sh \in lshapes v B ->
     exists2 L', (L', true, None) \in sh & {subset L' <= L}) ->
  genh n G u -> {subset G <= B :: O} -> {subset L <= O} -> genh n O u.
Proof.
move=> nK pB H GO LO; apply: (derivh_lift (R := Rrem B L)) H => //.
move=> [G' v] [O' _] _ [/= <- GO' LO'] /mapP[sh Hsh ->].
case: (shapes_cons GO' Hsh) => [HO|/pB[L' HL' L'L]]; last first.
  left; exists (L' ++ G', v); first exact: (map_f _ HL').
  split=> // w; rewrite mem_cat => /orP[/L'L/LO'|/GO'//]; exact: sub_cons.
right; exists (inst O' v sh); first exact: map_f.
move=> _ /mapP[p Hp ->]; exists (capp unK p.1 G', odflt v p.2).
  exact: (map_f _ Hp).
split=> // [|w /LO']; last exact: capp_sup.
case: p.1 => L2 [] /=; first exact: sub_cat_cut.
by apply: sub_cat_cut; move: (unK_cut GO'); rewrite nK.
Qed.

(* Height-preserving inversion of the left rule for conjunction. *)
Lemma inversionAnd G s t C n :
  genh n (s ∧ t :: G) C -> genh n [:: s, t & G] C.
Proof.
move=> H; apply: (genh_inv (B := s ∧ t) (L := [:: s; t])) H _ _ => //.
- by move=> v sh; rewrite inE => /eqP->; exists [:: s; t]; rewrite ?mem_head.
all: by move=> w; rewrite !inE => /orP[]->; rewrite ?orbT.
Qed.

(* Height-preserving inversion of the left rule for disjunction, left
   branch. *)
Lemma inversionOR1 G s t C n :
  s \in G -> genh n (s ∨ t :: G) C -> genh n G C.
Proof.
move=> sG H; apply: (genh_inv (B := s ∨ t) (L := [:: s])) H _ _ => //.
- by move=> v sh; rewrite inE => /eqP->; exists [:: s]; rewrite ?mem_head.
by move=> w /[!inE] /eqP->.
Qed.

(* Height-preserving inversion of the left rule for disjunction, right
   branch. *)
Lemma inversionOR2 G s t C n :
  t \in G -> genh n (s ∨ t :: G) C -> genh n G C.
Proof.
move=> tG H; apply: (genh_inv (B := s ∨ t) (L := [:: t])) H _ _ => //.
- move=> v sh; rewrite inE => /eqP->; exists [:: t] => //.
  by rewrite !inE eqxx orbT.
by move=> w /[!inE] /eqP->.
Qed.

(* Height-preserving inversion of the left rule for implication. *)
Lemma inversionIL G s t r n :
  t \in G -> genh n (s ⊃ t :: G) r -> genh n G r.
Proof.
move=> tG H; apply: (genh_inv (B := s ⊃ t) (L := [:: t])) H _ _ => //.
- move=> v sh; rewrite inE => /eqP->; exists [:: t] => //.
  by rewrite !inE eqxx orbT.
by move=> w /[!inE] /eqP->.
Qed.

End Height.

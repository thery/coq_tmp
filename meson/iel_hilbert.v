(* The classical modal logics KT and KD: Hilbert systems and their
   completeness for reflexive, respectively serial, Kripke models, assuming
   that derivability is decidable.

   Transcription in mathcomp style of the files kt.v and kd.v of
   C. Hagemeier and D. Kirst, "Constructive and Mechanised Meta-Theory of
   IEL and Similar Modal Logics" (Coq development, github uds-psl/
   intuitionistic-epistemic-logic, branch extension).  Private comparison
   copy, not to be published.

   Their two files differ only in the modal axiom and the frame
   condition; they are merged here into one development parametrised by
   the logic.  Decidability of derivability is a section hypothesis
   ([prf_dec]), as in their files.  The lemmas they admitted (double
   negation elimination, [unK_in_iff], ex falso, the case analysis on a
   formula and its negation) are proved.

   Definitions:
      hform == the formulas: implication, falsity, variables, box
    logic == the two logics KT and KD
   prf L G p == the Hilbert system of the logic L
   frame L M == the frame condition of L: reflexive or serial
   entails L G s == s holds in every world of every model of L where G
                    holds *)

From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From mathcomp Require Import fintype finset.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Inductive hform :=
| Imp of hform & hform
| Bot
| Var of nat
| Box of hform.

Fixpoint henc f : GenTree.tree nat :=
  match f with
  | Imp a b => GenTree.Node 0 [:: henc a; henc b]
  | Bot => GenTree.Node 1 [::]
  | Var k => GenTree.Leaf k
  | Box a => GenTree.Node 2 [:: henc a]
  end.

Fixpoint hdec t :=
  match t with
  | GenTree.Leaf k => Var k
  | GenTree.Node 0 [:: a; b] => Imp (hdec a) (hdec b)
  | GenTree.Node 2 [:: a] => Box (hdec a)
  | _ => Bot
  end.

Lemma hencK : cancel henc hdec. Proof. by elim=> //= [a -> b ->|a ->]. Qed.

#[warnings="-redundant-canonical-projection"]
HB.instance Definition _ := Countable.copy hform (can_type hencK).

Declare Scope hilbert_scope.
Delimit Scope hilbert_scope with H.
Open Scope hilbert_scope.

Notation "⊥" := Bot : hilbert_scope.
Notation "A ⊃ B" := (Imp A B) (at level 55, right associativity)
  : hilbert_scope.
Notation "¬ A" := (Imp A Bot) (at level 35, right associativity)
  : hilbert_scope.

Definition Diamond a := ¬ Box (¬ a).

Inductive logic := KT | KD.

Implicit Types (L : logic) (G O : seq hform) (p q r s a b : hform).

(* The modal axiom of a logic. *)
Definition laxiom L p := if L is KT then Box p ⊃ p else Box p ⊃ Diamond p.

Inductive prf L : seq hform -> hform -> Prop :=
| ax G p : p \in G -> prf L G p
| pl1 G p q : prf L G (p ⊃ q ⊃ p)
| pl2 G p q r : prf L G ((p ⊃ q ⊃ r) ⊃ (p ⊃ q) ⊃ p ⊃ r)
| pl3 G p q : prf L G ((¬ p ⊃ ¬ q) ⊃ (¬ p ⊃ q) ⊃ p)
| kax G p q : prf L G (Box (p ⊃ q) ⊃ Box p ⊃ Box q)
| lax G p : prf L G (laxiom L p)
| mp G p q : prf L G (p ⊃ q) -> prf L G p -> prf L G q
| nec G p : prf L [::] p -> prf L G (Box p).

Arguments ax {L G p}.
Arguments pl1 {L G}.
Arguments pl2 {L G}.
Arguments pl3 {L G}.
Arguments kax {L G}.
Arguments lax {L G}.
Arguments mp {L G p q}.
Arguments nec {L G p}.

Section Hilbert.

Variable L : logic.

Local Notation prf := (prf L).

(* Implication is reflexive. *)
Lemma p_imp_p G p : prf G (p ⊃ p).
Proof.
apply: (mp (mp (pl2 p (p ⊃ p) p) (pl1 _ _))).
exact: pl1.
Qed.

(* Derivability is monotone in the context. *)
Lemma weakening G p : prf G p -> forall O, {subset G <= O} -> prf O p.
Proof.
elim=> {G p} [G p Hp|G p q|G p q r|G p q|G p q|G p|G p q _ IH1 _ IH2|
  G p Hp _] O GO.
- exact/ax/GO.
- exact: pl1.
- exact: pl2.
- exact: pl3.
- exact: kax.
- exact: lax.
- exact: mp (IH1 _ GO) (IH2 _ GO).
exact: nec.
Qed.

(* Weakening by one formula. *)
Lemma weaken1 G p q : prf G p -> prf (q :: G) p.
Proof. by move=> H; apply: (weakening H) => v vG; rewrite inE vG orbT. Qed.

(* The deduction theorem. *)
Theorem deduction_thm G p q : prf G (p ⊃ q) <-> prf (p :: G) q.
Proof.
split=> [H|H]; first by apply: mp (weaken1 _ H) (ax (mem_head _ _)).
elim: H {1 3}G (erefl (p :: G)) => {q} [G' q Hq|G' q r|G' q r t|G' q r|
  G' q r|G' q|G' q r _ IH1 _ IH2|G' q Hq _] O EO; subst G'.
- case/predU1P: Hq => [->|Hq]; first exact: p_imp_p.
  by apply: mp (pl1 _ _) (ax Hq).
- exact: mp (pl1 _ _) (pl1 _ _).
- exact: mp (pl1 _ _) (pl2 _ _ _).
- exact: mp (pl1 _ _) (pl3 _ _).
- exact: mp (pl1 _ _) (kax _ _).
- exact: mp (pl1 _ _) (lax _).
- exact: mp (mp (pl2 _ _ _) (IH1 _ erefl)) (IH2 _ erefl).
exact: mp (pl1 _ _) (nec Hq).
Qed.

(* Ex falso quodlibet. *)
Lemma exfalso_qoudlibet G a b : prf G (¬ a ⊃ a ⊃ b).
Proof.
apply/deduction_thm/deduction_thm.
have H1 : prf [:: a, ¬ a & G] (¬ b ⊃ ¬ a).
  by apply: mp (pl1 _ _) (ax _); rewrite !inE eqxx orbT.
have H2 : prf [:: a, ¬ a & G] (¬ b ⊃ a).
  exact: mp (pl1 _ _) (ax (mem_head _ _)).
exact: mp (mp (pl3 _ _) H1) H2.
Qed.

(* Falsity implies everything. *)
Lemma prf_bot_to_arb G a : prf G (⊥ ⊃ a).
Proof. exact: mp (exfalso_qoudlibet _ ⊥ a) (p_imp_p _ _). Qed.

(* Falsity derives everything. *)
Lemma hil_exfalso G : prf G ⊥ -> forall a, prf G a.
Proof. by move=> H a; apply: mp (prf_bot_to_arb _ _) H. Qed.

(* An implication holds if its premise is refuted or its conclusion
   holds. *)
Lemma prf_imp_char G s t : prf G (¬ s) \/ prf G t -> prf G (s ⊃ t).
Proof.
case=> H; last exact: mp (pl1 _ _) H.
apply/deduction_thm/hil_exfalso; apply: mp (weaken1 _ H) _.
exact/ax/mem_head.
Qed.

(* Double negation elimination. *)
Lemma hilbert_dne G s : prf G (¬ ¬ s) -> prf G s.
Proof.
move=> H; apply: (mp (mp (pl3 s (¬ s)) (mp (pl1 _ _) H))).
exact: p_imp_p.
Qed.

(* Double negation introduction. *)
Lemma hilbert_dni G s : prf G s -> prf G (¬ ¬ s).
Proof.
move=> H; apply/deduction_thm; apply: mp (ax (mem_head _ _)) _.
exact: weaken1.
Qed.

(* Excluded middle: a formula derived both from a formula and from its
   negation is derived. *)
Lemma a_does_not_matter G a b : prf (a :: G) b -> prf (¬ a :: G) b ->
  prf G b.
Proof.
move=> /deduction_thm H1 /deduction_thm H2.
apply: (mp (mp (pl3 b a) _)).
  apply/deduction_thm/deduction_thm; apply: (mp (p := b)).
    by apply: ax; rewrite !inE eqxx orbT.
  by apply: mp (ax (mem_head _ _)); do 2 apply: weaken1.
apply/deduction_thm/hilbert_dne/deduction_thm; apply: (mp (p := b)).
  by apply: ax; rewrite !inE eqxx orbT.
by apply: mp (ax (mem_head _ _)); do 2 apply: weaken1.
Qed.

Fixpoint unK G :=
  if G is a :: G' then (if a is Box b then b :: unK G' else unK G') else [::].

(* The unboxed formulas of a context. *)
Lemma unK_in_iff G a : (a \in unK G) = (Box a \in G).
Proof.
elim: G => //= b G IH; rewrite inE -IH.
by case: b => //= c; rewrite inE; congr (_ || _); apply/eqP/eqP => [->|[]].
Qed.

(* The necessitation rule for contexts. *)
Lemma admissibility_K G s : prf (unK G) s -> prf G (Box s).
Proof.
elim: G s => [s /nec //|a G IH s]; case: a => /= [a b||k|a] H;
  try by apply/weaken1/IH.
apply: mp (mp (kax a s) _) (ax (mem_head _ _)).
by apply/weaken1/IH/deduction_thm.
Qed.

Record kmodel := KModel {
  kworld :> Type;
  acc : kworld -> kworld -> Prop;
  kval : kworld -> nat -> Prop
}.

(* The frame condition of the logic. *)
Definition frame (M : kmodel) :=
  if L is KT then forall w : M, acc w w
  else forall w : M, exists w', acc w w'.

Fixpoint evalK (M : kmodel) s (w : M) : Prop :=
  match s with
  | Box a => forall w', acc w w' -> evalK a w'
  | Bot => False
  | Var k => kval w k
  | a ⊃ b => evalK b w \/ ~ evalK a w
  end.

Definition evalK' (M : kmodel) G (w : M) := forall s, s \in G -> evalK s w.

Definition entails G s :=
  forall M : kmodel, frame M -> forall w : M, evalK' G w -> evalK s w.

Definition hsubf s :=
  match s with
  | Imp a b => [:: a; b]
  | Box a => [:: a]
  | _ => [::]
  end.

Definition sf_closed G := forall u, u \in G -> {subset hsubf u <= G}.

Fixpoint scl1 s :=
  s :: match s with
       | Imp a b => scl1 a ++ scl1 b
       | Box a => scl1 a
       | _ => [::]
       end.

(* A formula is in its subformulas. *)
Lemma scl1_in s : s \in scl1 s.
Proof. by case: s => *; apply: mem_head. Qed.

(* The subformulas of a formula are closed under subformulas. *)
Lemma scl1_closed s : sf_closed (scl1 s).
Proof.
have sub u v : u \in scl1 v -> {subset scl1 u <= scl1 v}.
  elim: v => [a IHa b IHb||k|a IHa] /=.
  - rewrite inE mem_cat => /predU1P[->//|/orP[/IHa|/IHb] H x /H];
    by rewrite inE mem_cat => ->; rewrite ?orbT.
  - by rewrite inE => /eqP->.
  - by rewrite inE => /eqP->.
  rewrite inE => /predU1P[->//|/IHa H x /H].
  by rewrite inE => ->; rewrite orbT.
move=> u /sub H v Hv; apply: H.
case: u Hv => //= [a b|a].
  by rewrite !inE mem_cat => /orP[]/eqP->; rewrite scl1_in ?orbT.
by rewrite !inE => /eqP->; rewrite scl1_in orbT.
Qed.

Definition scl G := flatten (map scl1 G).

(* A context is in its subformulas. *)
Lemma scl_incl' G : {subset G <= scl G}.
Proof.
elim: G => //= a G IH v; rewrite inE mem_cat => /predU1P[->|/IH->];
  by rewrite ?scl1_in ?orbT.
Qed.

(* The subformulas of a context are closed under subformulas. *)
Lemma scl_closed G : sf_closed (scl G).
Proof.
elim: G => //= a G IH u; rewrite mem_cat => /orP[/scl1_closed|/IH] sub v;
  by move=> /sub; rewrite mem_cat => ->; rewrite ?orbT.
Qed.

Fixpoint negateAll G :=
  if G is a :: G' then [:: a, ¬ a & negateAll G'] else [::].

(* The formulas and negated formulas of a list. *)
Lemma negateAll_in_iff G a :
  a \in negateAll G <-> a \in G \/ exists2 b, a = ¬ b & b \in G.
Proof.
elim: G a => [|b G IH] a /=; first by split=> [//|[//|[]]].
rewrite !inE; split.
  case/or3P=> [/eqP->|/eqP->|/IH[aG|[c -> cG]]]; first by left; rewrite eqxx.
  - by right; exists b; rewrite ?mem_head.
  - by left; rewrite aG orbT.
  by right; exists c; rewrite // inE cG orbT.
case=> [/predU1P[->|aG]|[c -> /predU1P[->|cG]]]; rewrite ?eqxx ?orbT //.
  by apply/orP; right; apply/orP; right; apply/IH; left.
by apply/orP; right; apply/orP; right; apply/IH; right; exists c.
Qed.

Hypothesis prf_dec : forall G s, {prf G s} + {~ prf G s}.

Definition prfb G s := if prf_dec G s then true else false.

(* The boolean decision of derivability. *)
Lemma prfP G s : reflect (prf G s) (prfb G s).
Proof. by rewrite /prfb; case: prf_dec => H; constructor. Qed.

Section Canonical.

Variables (A0 : seq hform) (s0 : hform).

Definition U' := scl [:: s0, ⊥ & A0].

Local Notation NU := (negateAll U').
Local Notation S := (seq_sub NU).

Definition ctx (X : {set S}) := [seq \val x | x in X].
Definition rep G : {set S} := [set x : S | \val x \in G].

(* Membership in the context of a set. *)
Lemma mem_ctx X x : (\val x \in ctx X) = (x \in X).
Proof. by rewrite mem_map ?mem_enum //; apply: val_inj. Qed.

(* The context of the representation of a part of [NU] is itself. *)
Lemma ctx_repE G : {subset G <= NU} -> ctx (rep G) =i G.
Proof.
move=> GU v; apply/idP/idP => [/mapP[x]|vG].
  by rewrite mem_enum inE => + ->.
by rewrite -[v]/(\val (SeqSub (GU _ vG))) mem_ctx inE.
Qed.

(* Falsity is a subformula of the input. *)
Lemma botU' : ⊥ \in U'.
Proof. by apply: scl_incl'; rewrite !inE eqxx orbT. Qed.

(* The subformulas of the input are in [NU]. *)
Lemma U'_NU a : a \in U' -> a \in NU.
Proof. by move=> aU; apply/negateAll_in_iff; left. Qed.

(* The immediate subformulas of an element of [NU] are in [U']. *)
Lemma NU_subf a : a \in NU -> {subset hsubf a <= U'}.
Proof.
case/negateAll_in_iff=> [/scl_closed//|[b -> bU] v].
by rewrite !inE => /orP[] /eqP->; rewrite ?botU'.
Qed.

Definition wf (X : {set S}) :=
  ~~ prfb (ctx X) ⊥ &&
  [forall x : S, (\val x \in U') ==> (x \in X) || (¬ \val x \in ctx X)].

Definition mcTheory : finType := {X : {set S} | wf X}.

Implicit Types (w : mcTheory).

Definition T w := ctx (\val w).

(* A world is made of formulas of [NU]. *)
Lemma Tsubs w : {subset T w <= NU}.
Proof. by move=> v /mapP[x _ ->]; apply: valP. Qed.

(* A world is consistent. *)
Lemma Tcons w : ~ prf (T w) ⊥.
Proof. by have /andP[/prfP] := valP w. Qed.

(* A world contains each subformula or its negation. *)
Lemma Tmax w a : a \in U' -> a \in T w \/ ¬ a \in T w.
Proof.
move=> aU; have /andP[_ /forallP/(_ (SeqSub (U'_NU aU)))] := valP w.
by rewrite /= aU -mem_ctx /= => /orP[]; [left|right].
Qed.

(* A world contains the formulas of [NU] that it derives. *)
Lemma Tdedclos w a : a \in NU -> prf (T w) a -> a \in T w.
Proof.
case/negateAll_in_iff=> [aU|[b -> bU]] H.
  case: (Tmax w aU) => // naT; case: (@Tcons w).
  exact: mp (ax naT) H.
case: (Tmax w bU) => // bT; case: (@Tcons w).
exact: mp H (ax bT).
Qed.

Definition subsetVerif (w1 w2 : mcTheory) := {subset unK (T w1) <= T w2}.

Definition single_extend O F a :=
  if prfb (a :: O) F then ¬ a :: O else a :: O.

Fixpoint extend O F G :=
  if G is a :: G' then single_extend (extend O F G') F a else O.

(* A single extension contains the context. *)
Lemma single_extend_subcontext F O b : {subset O <= single_extend O F b}.
Proof.
by rewrite /single_extend; case: prfb => v vO; rewrite inE vO orbT.
Qed.

(* A single extension adds the formula or its negation. *)
Lemma extend_two_possibilites G F b :
  (single_extend G F b = ¬ b :: G /\ prf (b :: G) F) \/
  (single_extend G F b = b :: G /\ ~ prf (b :: G) F).
Proof. by rewrite /single_extend; case: prfP; [left|right]. Qed.

(* An extension does not derive the excluded formula. *)
Lemma extend_does_not_derive O F G : ~ prf O F -> ~ prf (extend O F G) F.
Proof.
elim: G => //= a G IH /IH nA.
case: (extend_two_possibilites (extend O F G) F a) => -[-> H] // H'.
exact/nA/(a_does_not_matter H).
Qed.

(* An extension contains the context. *)
Lemma extend_subset O G F : {subset O <= extend O F G}.
Proof. by elim: G => //= a G IH v /IH; apply: single_extend_subcontext. Qed.

(* An extension contains each formula of the list or its negation. *)
Lemma extend_adds_all O G F b : b \in G ->
  b \in extend O F G \/ ¬ b \in extend O F G.
Proof.
elim: G => //= a G IH; rewrite inE => /predU1P[->|/IH[H|H]].
- by case: (extend_two_possibilites (extend O F G) F a) => -[-> _];
    [right|left]; apply: mem_head.
- by left; apply: single_extend_subcontext.
by right; apply: single_extend_subcontext.
Qed.

(* An extension contains the formulas of the list that it derives. *)
Lemma extend_locally_dclosed G O F b : ~ prf O F ->
  prf (extend O F G) b -> b \in G -> b \in extend O F G.
Proof.
move=> nA H /(extend_adds_all O F)[//|nb].
by case: (extend_does_not_derive (G := G) nA); apply/hil_exfalso/(mp (ax nb) H).
Qed.

(* A formula of the list not derived by the extension implies the
   excluded formula. *)
Lemma extend_does_not_derive_imp O G F b : ~ prf O F -> b \in G ->
  ~ prf (extend O F G) b -> prf (extend O F G) (b ⊃ F).
Proof.
move=> nA; elim: G => //= a G IH; rewrite inE => /predU1P[<-|bG] nb.
  case: (extend_two_possibilites (extend O F G) F b) => -[E H].
    by rewrite E; apply/weaken1/deduction_thm.
  by case: nb; rewrite E; apply/ax/mem_head.
have sub := @single_extend_subcontext F (extend O F G) a.
apply: (weakening _ sub); by apply: IH bG _ => /weakening /(_ _ sub).
Qed.

(* An extension by [U'] is included in the context and [NU]. *)
Lemma lindenbaum_subset_helper G F : {subset extend G F U' <= G ++ NU}.
Proof.
have sub O : {subset extend G F O <= G ++ negateAll O}.
  elim: O => [|a O IH] v /=; first by rewrite cats0.
  rewrite /single_extend mem_cat.
  case: prfb; rewrite !inE => /predU1P[->|/IH]; rewrite ?eqxx ?orbT //;
    by rewrite mem_cat => /orP[]->; rewrite ?orbT.
exact: sub.
Qed.

(* An extension of subformulas is included in [NU]. *)
Lemma lindenbaum_subset G F : {subset G <= U'} ->
  {subset extend G F U' <= NU}.
Proof.
move=> GU v /lindenbaum_subset_helper; rewrite mem_cat.
by case/orP=> // /GU /U'_NU.
Qed.

(* An extension of a part of [NU] is included in [NU]. *)
Lemma lindenbaum_subset2 G F : {subset G <= NU} ->
  {subset extend G F U' <= NU}.
Proof.
by move=> GU v /lindenbaum_subset_helper; rewrite mem_cat => /orP[/GU|].
Qed.

(* The extension of a consistent part of [NU] is a world. *)
Lemma Lindenbaum_wf G F : {subset G <= NU} -> ~ prf G F ->
  wf (rep (extend G F U')).
Proof.
move=> GU nA; have E := ctx_repE (lindenbaum_subset2 (F := F) GU).
have nE := extend_does_not_derive (G := U') nA.
apply/andP; split.
  by apply/prfP => /weakening H; apply/nE/hil_exfalso/H => v; rewrite E.
apply/forallP => x; apply/implyP => xU; rewrite inE E.
exact/orP/extend_adds_all.
Qed.

Definition Lindenbaum G F (H : {subset G <= NU}) (H' : ~ prf G F) :
  mcTheory := exist wf _ (Lindenbaum_wf H H').

(* The Lindenbaum world is the extension. *)
Lemma T_Lindenbaum G F H H' : T (@Lindenbaum G F H H') =i extend G F U'.
Proof. exact/ctx_repE/lindenbaum_subset2. Qed.

(* The Lindenbaum world contains the context. *)
Lemma Lindenbaum_sub G F H H' : {subset G <= T (@Lindenbaum G F H H')}.
Proof. by move=> v /(extend_subset U' F); rewrite T_Lindenbaum. Qed.

(* The Lindenbaum world does not derive the excluded formula. *)
Lemma Lindenbaum_nd G F H H' : ~ prf (T (@Lindenbaum G F H H')) F.
Proof.
move=> /weakening D; apply: (extend_does_not_derive (G := U') H').
by apply: D => v; rewrite T_Lindenbaum.
Qed.

(* The subformulas of an implication of [U'] are in [U']. *)
Lemma U'_scl_closed_imp x y : x ⊃ y \in U' -> x \in U' /\ y \in U'.
Proof.
by move=> /scl_closed sub; split; apply: sub; rewrite !inE eqxx ?orbT.
Qed.

(* The subformula of a box of [U'] is in [U']. *)
Lemma U'_scl_closed_Box x : Box x \in U' -> x \in U'.
Proof. by move=> /scl_closed; apply; apply: mem_head. Qed.

(* The subformula of a box of [NU] is in [NU]. *)
Lemma negAllKClosed x : Box x \in NU -> x \in NU.
Proof. by move=> /NU_subf/(_ x (mem_head _ _)) /U'_NU. Qed.

(* The subformulas of an implication of [NU] are in [NU]. *)
Lemma negAllImoClosed x1 x2 : x1 ⊃ x2 \in NU -> x1 \in NU /\ x2 \in NU.
Proof.
move=> /NU_subf sub; split; apply: U'_NU; apply: sub;
  by rewrite !inE eqxx ?orbT.
Qed.

(* The unboxed formulas of a world are in [NU]. *)
Lemma unK_NU w : {subset unK (T w) <= NU}.
Proof. by move=> v; rewrite unK_in_iff => /Tsubs /negAllKClosed. Qed.

(* The canonical model satisfies the frame condition. *)
Lemma canonical_frame : frame (KModel subsetVerif (fun w k => Var k \in T w)).
Proof.
rewrite /frame; case E: {1}L => /= w.
  move=> a; rewrite unK_in_iff => Ha.
  apply: (Tdedclos (negAllKClosed (Tsubs Ha))); apply: mp (ax Ha).
  have lE : laxiom L a = Box a ⊃ a by rewrite /laxiom E.
  by rewrite -lE; apply: lax.
have lE : laxiom L ⊥ = Box ⊥ ⊃ Diamond ⊥ by rewrite /laxiom E.
have nb : ~ prf (unK (T w)) ⊥.
  move=> /admissibility_K Hb; apply: (@Tcons w).
  apply: mp (hilbert_dni (nec (p_imp_p _ ⊥))) _.
  by apply: mp Hb; rewrite -lE; apply: lax.
by exists (Lindenbaum (@unK_NU w) nb) => v /Lindenbaum_sub.
Qed.

Definition canonical := KModel subsetVerif (fun w k => Var k \in T w).

(* Truth lemma: a formula of [NU] holds in a world of the canonical model
   if and only if it belongs to it. *)
Lemma truth_lemma x : x \in NU ->
  forall t : canonical, evalK x t <-> x \in T t.
Proof.
elim: x => [a IHa b IHb||k|a IHa] xNU w /=.
- have [aNU bNU] := negAllImoClosed xNU.
  split=> [[/(IHb bNU) bT|na]|ab].
    by apply/(Tdedclos xNU)/deduction_thm/ax; rewrite inE bT orbT.
    have aU : a \in U'.
      by case/negateAll_in_iff: xNU => [/U'_scl_closed_imp[]|[c [-> _] ->]].
    case: (Tmax w aU) => [/(IHa aNU w)//|naT].
    apply/(Tdedclos xNU)/deduction_thm/hil_exfalso.
    by apply: mp (ax _) (ax (mem_head _ _)); rewrite inE naT orbT.
  case: (boolP (b \in T w)) => [/(IHb bNU)|nb]; first by left.
  right=> /(IHa aNU) aT; case/negP: nb.
  exact/(Tdedclos bNU)/(mp (ax ab) (ax aT)).
- by split=> // bT; apply: (@Tcons w) (ax bT).
- by [].
have aNU : a \in NU by apply: negAllKClosed.
split=> [H|Ka w' ww']; last by apply/IHa/ww' => //; rewrite unK_in_iff.
case: (boolP (Box a \in T w)) => // nK; exfalso.
have na : ~ prf (unK (T w)) a.
  by move=> /admissibility_K /(Tdedclos xNU); apply/negP.
apply: (@Lindenbaum_nd _ _ (@unK_NU w) na); apply/ax/IHa => //.
by apply: H => v /Lindenbaum_sub.
Qed.

(* Derivability is stable. *)
Lemma prf_stable G F : ~ ~ prf G F -> prf G F.
Proof. by case: (prfP G F). Qed.

(* Completeness for subformulas of the input. *)
Lemma completeness' O F : F \in U' -> {subset O <= NU} -> entails O F ->
  prf O F.
Proof.
move=> AU OU H; apply: prf_stable => nA.
pose w := Lindenbaum OU nA.
have /(truth_lemma (U'_NU AU)) AT : evalK F (w : canonical).
  apply: H canonical_frame _ _ => v vO.
  exact/(truth_lemma (OU _ vO))/Lindenbaum_sub.
exact/(@Lindenbaum_nd _ _ OU nA)/ax.
Qed.

End Canonical.

(* Completeness of the Hilbert system with respect to the models of the
   logic, assuming that derivability is decidable. *)
Lemma completeness O F : entails O F -> prf O F.
Proof.
apply: (@completeness' O F); first by apply: scl_incl'; rewrite mem_head.
by move=> v vO; apply/negateAll_in_iff; left; apply: scl_incl';
  rewrite !inE vO !orbT.
Qed.

End Hilbert.

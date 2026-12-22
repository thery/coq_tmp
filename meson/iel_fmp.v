(* Constructive completeness and finite model property of IEL and IEL^-,
   admissibility of the reflection rule.

   Transcription in mathcomp style of the file constructiveCompleteness.v
   of C. Hagemeier and D. Kirst, "Constructive and Mechanised Meta-Theory
   of IEL and Similar Modal Logics" (Coq development, github uds-psl/
   intuitionistic-epistemic-logic, branch extension).  Private comparison
   copy, not to be published.

   The worlds of the canonical model are the sets of subformulas of the
   input that are consistent, prime and deductively closed: a subtype of
   a finite type, hence a finite type, which makes the model finite
   without any enumeration of candidate worlds.

   Definitions:
    single_extend Pb O A a == O extended with a, unless Pb (a :: O) A
          extend Pb O A L == O extended in turn with the formulas of L
                  wf D X == X is a consistent, prime, deductively closed
                            set of subformulas
                cworld D == the worlds of the canonical model
                   thy w == the context of the world w
       canonical_model D == the canonical model on the subformulas of
                            A0 and s0
           finiteModel M == M has finitely many worlds up to [cogn]
      reflectionModel M == M with a new root seeing every world *)

From mathcomp Require Import all_boot.
From Meson Require Import iel_forms iel_rules iel_nd iel_models.
From Meson Require Import iel_sc iel_decide.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Implicit Types (D : dtype) (G O L : seq form) (s t u A B C : form).

(* Derivability is stable under double negation. *)
Lemma nd_stable D G A : ~ ~ nd D G A -> nd D G A.
Proof. by case: (ndP D G A) => // H /(_ H). Qed.

(* The sequent calculus is stable under double negation. *)
Lemma gen_stable D G A : ~ ~ gen D G A -> gen D G A.
Proof. by case: (genP D G A) => // H /(_ H). Qed.

Section Extend.

(* The extension is generic in the decided entailment relation: it serves
   for natural deduction here and for the sequent calculus in the semantic
   cut elimination. *)
Variables (P : seq form -> form -> Prop) (Pb : seq form -> form -> bool).
Hypothesis PP : forall G s, reflect (P G s) (Pb G s).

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

Section ExtendND.

Variable D : dtype.

Local Notation extend := (extend (ndb D)).
Local Notation extend_two_possibilites := (extend_two_possibilites (ndP D)).
Local Notation extend_does_not_derive := (extend_does_not_derive (ndP D)).

(* A formula of the list not derived by the extension implies the
   excluded formula. *)
Lemma extend_does_not_derive_imp O L A B :
  ~ nd D O A -> B \in L -> ~ nd D (extend O A L) B ->
  nd D (extend O A L) (B ⊃ A).
Proof.
move=> nA; elim: L => //= a L IH; rewrite inE => /predU1P[<-|BL] nB.
  case: (extend_two_possibilites (extend O A L) A B) => -[E H].
    by rewrite E; apply: ndII.
  by case: nB; rewrite E; apply/ndA/mem_head.
have sub := @single_extend_subcontext (ndb D) A (extend O A L) a.
apply: (ndW _ sub); apply: IH BL _ => /ndW /(_ sub); exact: nB.
Qed.

(* An extension contains the formulas of the list that it derives. *)
Lemma extend_locally_dclosed L O A B :
  ~ nd D O A -> nd D (extend O A L) B -> B \in L -> B \in extend O A L.
Proof.
move=> nA; elim: L => //= a L IH H; rewrite inE => /predU1P[EB|BL].
  case: (extend_two_possibilites (extend O A L) A a) => -[E Ha].
    case: (extend_does_not_derive (L := L) nA).
    by rewrite E EB in H; apply: ndIE (ndII Ha) H.
  by rewrite E EB mem_head.
case: (extend_two_possibilites (extend O A L) A a) => -[E Ha]; rewrite E in H *.
  exact: IH.
case: (ndP D (extend O A L) B) => [/IH /(_ BL) Hb|nB].
  by rewrite inE Hb orbT.
case: Ha; apply: ndIE H; apply: (ndW (extend_does_not_derive_imp nA BL nB)).
exact: sub_cons.
Qed.

(* An extension is prime for the formulas of the list. *)
Lemma extend_locally_prime L O A B C :
  ~ nd D O A -> nd D (extend O A L) (B ∨ C) -> B \in L -> C \in L ->
  B \in extend O A L \/ C \in extend O A L.
Proof.
move=> nA H BL CL.
case: (boolP (B \in extend O A L)) => [|nB]; first by left.
case: (boolP (C \in extend O A L)) => [|nC]; first by right.
case: (extend_does_not_derive (L := L) nA); apply: ndDE H _ _.
  apply: (extend_does_not_derive_imp nA BL) => /extend_locally_dclosed.
  by move=> /(_ nA BL); apply/negP.
apply: (extend_does_not_derive_imp nA CL) => /extend_locally_dclosed.
by move=> /(_ nA CL); apply/negP.
Qed.

End ExtendND.

Section Canonical.

Variables (D : dtype) (A0 : seq form) (s0 : form).

Local Notation U := (U A0 s0).
Local Notation S := (seq_sub U).
Local Notation rep := (rep U).
Local Notation ctx := (ctx (U := U)).

Implicit Types X Y : {set S}.

Definition wf X :=
  [&& ~~ ndb D (ctx X) ⊥,
      [forall x in X,
        if \val x is a ∨ b then (a \in ctx X) || (b \in ctx X) else true] &
      [forall x : S, ndb D (ctx X) (\val x) ==> (x \in X)]].

Definition cworld : finType := {X : {set S} | wf X}.

Definition thy (w : cworld) := ctx (\val w).

(* A world is made of subformulas. *)
Lemma Tsubs (w : cworld) : {subset thy w <= U}.
Proof. by move=> v /mapP[x _ ->]; apply: valP. Qed.

(* A world is consistent. *)
Lemma Tcons (w : cworld) : ~ nd D (thy w) ⊥.
Proof. by have /and3P[/ndP] := valP w. Qed.

(* A world is prime. *)
Lemma TUPrime (w : cworld) a b :
  a ∨ b \in thy w -> a \in thy w \/ b \in thy w.
Proof.
have /and3P[_ /forallP H _] := valP w; move=> /mapP[x xX Ex].
by move: (H x); rewrite -mem_enum xX -Ex /= => /orP[]; [left|right].
Qed.

(* A world is deductively closed for subformulas. *)
Lemma Tdedclos (w : cworld) a : a \in U -> nd D (thy w) a -> a \in thy w.
Proof.
have /and3P[_ _ /forallP H] := valP w; move=> aU /ndP.
rewrite -[a]/(\val (SeqSub aU)) mem_ctx; apply: implyP; exact: H.
Qed.

(* Inclusion of sets of subformulas is inclusion of contexts. *)
Lemma ctx_sub X Y : X \subset Y -> {subset ctx X <= ctx Y}.
Proof.
move=> /subsetP XY v /mapP[x xX ->]; rewrite mem_ctx; apply: XY.
by rewrite -mem_enum.
Qed.

(* Inclusion of contexts is inclusion of sets of subformulas. *)
Lemma sub_ctx X Y : {subset ctx X <= ctx Y} -> X \subset Y.
Proof. by move=> XY; apply/subsetP => x; rewrite -!mem_ctx => /XY. Qed.

Definition canonical_model : model.
Proof.
apply: (@Model cworld (fun w1 w2 => \val w1 \subset \val w2)
  (fun w1 w2 => {subset unK (thy w1) <= thy w2})
  (fun w k => Var k \in thy w)).
- by move=> w; apply: subxx.
- by move=> w1 w2 w3; apply: subset_trans.
- by move=> k w1 w2 /ctx_sub; apply.
- by move=> w1 w2 H; apply: sub_ctx => v Hv; apply/H/unK_sub.
- by move=> w1 w2 w3 /ctx_sub/unK_incl H1 H2 v /H1/H2.
Defined.

Local Notation extend := (extend (ndb D)).

(* The extension of a context of subformulas is a world. *)
Lemma Lindenbaum_wf G A : {subset G <= U} -> ~ nd D G A ->
  wf (rep (extend G A U)).
Proof.
move=> GU nA; have EU := extend_locally_subset (Pb := ndb D) (A := A) GU.
have E := ctx_repE EU.
have nE := extend_does_not_derive (ndP D) (L := U) nA.
apply/and3P; split.
- apply/ndP => /ndW H; case: nE; apply: ndE; apply: H => v.
  by rewrite E.
- apply/forallP => x; apply/implyP; rewrite inE => xE.
  case Ex: (\val x) => [|||a b||] //; rewrite !E.
  have /subfU sub := valP x; rewrite Ex in sub.
  have aU : a \in U by apply/sub/mem_head.
  have bU : b \in U by apply: sub; rewrite !inE eqxx orbT.
  rewrite Ex in xE.
  by case: (extend_locally_prime nA (ndA _ xE) aU bU) => ->; rewrite ?orbT.
apply/forallP
 => x; apply/implyP => /ndP H; rewrite inE.
apply: extend_locally_dclosed nA _ (valP x).
by apply: (ndW H) => v; rewrite E.
Qed.

Definition Lindenbaum G A (H : {subset G <= U}) (H' : ~ nd D G A) : cworld :=
  exist wf _ (Lindenbaum_wf H H').

(* The context of the Lindenbaum world is the extension. *)
Lemma thy_Lindenbaum G A (H : {subset G <= U}) (H' : ~ nd D G A) :
  thy (Lindenbaum H H') =i extend G A U.
Proof. exact/ctx_repE/extend_locally_subset. Qed.

(* The Lindenbaum world contains the context. *)
Lemma Lindenbaum_sub G A (H : {subset G <= U}) (H' : ~ nd D G A) :
  {subset G <= thy (Lindenbaum H H')}.
Proof. by move=> v /extend_subset; rewrite thy_Lindenbaum; apply. Qed.

(* The Lindenbaum world does not derive the excluded formula. *)
Lemma Lindenbaum_nd G A (H : {subset G <= U}) (H' : ~ nd D G A) :
  ~ nd D (thy (Lindenbaum H H')) A.
Proof.
move=> /ndW HA; apply: (extend_does_not_derive (ndP D) (L := U) H').
by apply: HA => v; rewrite thy_Lindenbaum.
Qed.

Arguments thy_Lindenbaum {G A} H H'.
Arguments Lindenbaum_sub {G A} H H'.
Arguments Lindenbaum_nd {G A} H H'.

(* The unboxed formulas of a world are subformulas. *)
Lemma unK_sub_U (w : cworld) : {subset unK (thy w) <= U}.
Proof.
move=> v; rewrite unK_in_iff => /orP[/Tsubs //|/Tsubs/subfU]; apply.
exact: mem_head.
Qed.

(* The canonical models of IEL have [verif]-successors. *)
Lemma are_iel_models : D = normal -> isIEL canonical_model.
Proof.
move=> ED w; have nB : ~ nd D (unK (thy w)) ⊥.
  by move=> /nd2gen/genKI/(genKB ⊥ ED)/gen2nd /Tcons.
by exists (Lindenbaum (@unK_sub_U w) nB); apply: Lindenbaum_sub.
Qed.

(* Truth lemma: a subformula is forced at a world if and only if it is in
   the world. *)
Lemma truth_lemma x : x \in U ->
  forall t : world canonical_model, evalK x t <-> x \in thy t.
Proof.
elim: x => [a IHa|a IHa b IHb|a IHa b IHb|a IHa b IHb||k] xU w /=;
  have /subfU sub := xU.
- have aU : a \in U by apply/sub/mem_head.
  split=> [H|Ka w' ww']; last by apply/(IHa aU)/ww'; rewrite unK_in_iff Ka orbT.
  case: (boolP (K a \in thy w)) => // nKa; exfalso.
  have na : ~ nd D (unK (thy w)) a.
    move=> /nd2gen/genKI/gen2nd /(Tdedclos xU); exact/negP.
  apply: (Lindenbaum_nd (@unK_sub_U w) na); apply/ndA/IHa => //.
  by apply: H; apply: Lindenbaum_sub.
- have aU : a \in U by apply/sub/mem_head.
  have bU : b \in U by apply: sub; rewrite !inE eqxx orbT.
  split=> [H|ab w' ww' /(IHa aU) Ha]; last first.
    apply/(IHb bU)/(Tdedclos bU)/(ndIE (s := a)); apply: ndA => //.
    by apply: ctx_sub ab.
  case: (boolP (a ⊃ b \in thy w)) => // nab; exfalso.
  have aGU : {subset a :: thy w <= U}.
    by move=> v; rewrite inE => /predU1P[->|/Tsubs].
  have nb : ~ nd D (a :: thy w) b.
    by move=> /ndII /(Tdedclos xU); apply/negP.
  apply: (Lindenbaum_nd aGU nb); apply/ndA/IHb => //.
  apply: H; first by apply: sub_ctx => v Hv; apply/Lindenbaum_sub/sub_cons.
  by apply/IHa => //; apply/Lindenbaum_sub/mem_head.
- have aU : a \in U by apply/sub/mem_head.
  have bU : b \in U by apply: sub; rewrite !inE eqxx orbT.
  split=> [[/(IHa aU) Ha /(IHb bU) Hb]|H].
    by apply: (Tdedclos xU); apply: ndCI; apply: ndA.
  split; [apply/(IHa aU)/(Tdedclos aU)|apply/(IHb bU)/(Tdedclos bU)].
    exact: ndCEL (ndA _ H).
  exact: ndCER (ndA _ H).
- have aU : a \in U by apply/sub/mem_head.
  have bU : b \in U by apply: sub; rewrite !inE eqxx orbT.
  split=> [[/(IHa aU)|/(IHb bU)] H|/TUPrime[/(IHa aU)|/(IHb bU)]];
    [|by apply: (Tdedclos xU); apply/ndDIR/ndA|by left|by right].
  by apply: (Tdedclos xU); apply/ndDIL/ndA.
- by split=> // /ndA /Tcons.
- by [].
Qed.

(* Completeness for subformulas of the input. *)
Lemma completeness' O A : A \in U -> {subset O <= U} -> entails D O A ->
  nd D O A.
Proof.
move=> AU OU H; apply: nd_stable => nA.
have HM : model_constraint D canonical_model.
  by case ED: D => //; apply: are_iel_models.
apply: (Lindenbaum_nd OU nA); apply/ndA/(truth_lemma AU).
apply: H HM _ _ => v vO; apply/(truth_lemma (OU _ vO)).
exact: Lindenbaum_sub.
Qed.

End Canonical.

(* Strong completeness, constructively. *)
Lemma completeness D O A : entails D O A -> nd D O A.
Proof.
apply: (@completeness' D O A); first by apply: scl_incl'; rewrite mem_head.
by move=> v vO; apply: scl_incl'; rewrite !inE vO !orbT.
Qed.

Definition finiteModel M := exists n (f : 'I_n -> world M),
  forall w, exists i, cogn w (f i) /\ cogn (f i) w.

Definition fentails D G A := forall M, model_constraint D M -> finiteModel M ->
  forall w : world M, evalK' G w -> evalK A w.

Definition fmp D := forall G A, fentails D G A -> nd D G A.

Definition finiteModelProperty D := forall G A, ~ nd D G A ->
  exists M : model, [/\ exists w : world M, evalK' G w /\ ~ evalK A w,
                        finiteModel M & model_constraint D M].

(* The canonical models are finite. *)
Lemma canonicalFinite D G A : finiteModel (canonical_model D G A).
Proof.
exists #|cworld D G A|, enum_val => w; exists (enum_rank w).
by rewrite enum_rankK; split; apply: subxx.
Qed.

(* The two formulations of the finite model property agree. *)
Lemma fmp_two_versions D : finiteModelProperty D -> fmp D.
Proof.
move=> H G A HA; apply: nd_stable => /H [M [[w [Gw nA]] MF MC]].
exact/nA/(HA M MC MF).
Qed.

(* IEL and IEL^- have the finite model property. *)
Lemma ielHasFmp D : finiteModelProperty D.
Proof.
move=> G A nA; exists (canonical_model D G A).
have GU : {subset G <= U G A}.
  by move=> v vG; apply: scl_incl'; rewrite !inE vG !orbT.
have AU : A \in U G A by apply: scl_incl'; rewrite mem_head.
split; [|exact: canonicalFinite|by case ED: D => //; apply: are_iel_models].
exists (Lindenbaum GU nA); split.
  by move=> v vG; apply/truth_lemma; [apply: GU|apply: Lindenbaum_sub].
by move/(truth_lemma AU)/(ndA D); apply: Lindenbaum_nd.
Qed.

Section Admissibility.

Definition liftRelOne (X : Type) (R : X -> X -> Prop) (r1 r2 : option X) :=
  match r1, r2 with
  | Some x, Some y => R x y
  | None, _ => True
  | _, _ => False
  end.

Definition liftProp (X : Type) (R : X -> nat -> Prop) (r : option X) n :=
  if r is Some x then R x n else False.

Definition reflectionModel (M : model) : model.
Proof.
apply: (@Model (option (world M)) (liftRelOne cogn) (liftRelOne verif)
  (liftProp val)).
- by case=> //= w; apply: cogn_refl.
- by case=> [w1|] [w2|] [w3|] //=; apply: cogn_trans.
- by move=> k [w1|] [w2|] //=; apply: monotone.
- by move=> [w1|] [w2|] //=; apply: vericont.
- by case=> [w1|] [w2|] [w3|] //=; apply: transvalid.
Defined.

(* The reflection model forces the same formulas at the old worlds. *)
Lemma derivReflSomeIdent M A (w : world M) :
  evalK A w <-> evalK (A : form) (Some w : world (reflectionModel M)).
Proof.
elim: A w => [a IHa|a IHa b IHb|a IHa b IHb|a IHa b IHb||k] w /=.
- split=> [H [w'|] //= ww'|H w' ww']; first by apply/IHa/H.
  by apply/IHa/(H (Some w')).
- split=> [H [w'|] //= ww' /IHa Ha|H w' ww' /IHa Ha]; first by apply/IHb/H.
  by apply/IHb/(H (Some w')).
- by split=> -[/IHa Ha /IHb Hb].
- by split=> -[/IHa|/IHb]; [left|right|left|right].
- by [].
- by [].
Qed.

(* The new root of the reflection model does not know a formula refuted
   somewhere. *)
Lemma derivRefl M A : (exists w : world M, ~ evalK A w) ->
  ~ evalK (K A) (None : world (reflectionModel M)).
Proof. by move=> [w nA] /(_ (Some w) I) /derivReflSomeIdent. Qed.

(* The reflection of an IEL model is an IEL model. *)
Lemma reflectionPreservesIEL M : isIEL M -> isIEL (reflectionModel M).
Proof.
move=> H [w|]; last by exists None.
by have [w' ww'] := H w; exists (Some w').
Qed.

(* The reflection rule is admissible. *)
Lemma reflectionAdmissible D A : nd D [::] (K A) -> nd D [::] A.
Proof.
move=> /soundness HK; apply: nd_stable => nA.
have GU : {subset [::] <= U [::] A} by [].
have AU : A \in U [::] A by apply: scl_incl'; rewrite mem_head.
have MC : model_constraint D (reflectionModel (canonical_model D [::] A)).
  by case ED: D => //; apply/reflectionPreservesIEL/are_iel_models.
apply: (derivRefl (M := canonical_model D [::] A)).
  exists (Lindenbaum GU nA).
  by move/(truth_lemma AU)/(ndA D); apply: Lindenbaum_nd.
by apply: HK MC _ _.
Qed.

End Admissibility.

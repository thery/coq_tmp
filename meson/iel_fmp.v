(* Constructive completeness and finite model property of IEL and IEL^-,
   admissibility of the reflection rule.

   Main results: [completeness] (every semantic consequence is derivable,
   without excluded middle), [ielHasFmp] (a non-derivable sequent has a
   finite countermodel), [reflectionAdmissible] (from [⊢ K A] infer
   [⊢ A]).  The worlds of the canonical model are the consistent, prime
   and deductively closed sets of subformulas of the input: a subtype of a
   finite type, hence a [finType], which makes the model finite
   ([canonicalFinite]) without enumerating candidate worlds.  The
   Lindenbaum extension is [IExtend.extend] of rules.v; the case
   analyses on derivability use the decision procedure of decide.v.
   Relies on forms.v, rules.v, nd.v, models.v, sc.v and decide.v.

   Follows constructiveCompleteness.v of Hagemeier and Kirst, see
   README.md (private comparison copy, not to be published).

   Definitions:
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

Import IExtend.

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
have sub := @single_extend_subcontext _ (ndb D) A (extend O A L) a.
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

Definition canonical_model := set_model (fun w : cworld => \val w).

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
  have /subfU_all := valP x; rewrite Ex /= => /and3P[aU bU _].
  rewrite Ex in xE.
  by case: (extend_locally_prime nA (ndA _ xE) aU bU) => ->; rewrite ?orbT.
apply/forallP => x; apply/implyP => /ndP H; rewrite inE.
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
Proof. exact/unK_U/Tsubs. Qed.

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
  move: (xU) => /subfU_all /=.
- case/andP=> aU _.
  split=> [H|Ka w' ww']; last by apply/(IHa aU)/ww'; rewrite unK_in_iff Ka orbT.
  case: (boolP (K a \in thy w)) => // nKa; exfalso.
  have na : ~ nd D (unK (thy w)) a.
    move=> /nd2gen/genKI/gen2nd /(Tdedclos xU); exact/negP.
  apply: (Lindenbaum_nd (@unK_sub_U w) na); apply/ndA/IHa => //.
  by apply: H; apply: Lindenbaum_sub.
- case/and3P=> aU bU _.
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
- case/and3P=> aU bU _.
  split=> [[/(IHa aU) Ha /(IHb bU) Hb]|H].
    by apply: (Tdedclos xU); apply: ndCI; apply: ndA.
  split; [apply/(IHa aU)/(Tdedclos aU)|apply/(IHb bU)/(Tdedclos bU)].
    exact: ndCEL (ndA _ H).
  exact: ndCER (ndA _ H).
- case/and3P=> aU bU _.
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
exact: completeness' (s0U _ _) (@A0U _ _).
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
have [GU AU] := (@A0U G A, s0U G A).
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
have AU := s0U [::] A.
have MC : model_constraint D (reflectionModel (canonical_model D [::] A)).
  by case ED: D => //; apply/reflectionPreservesIEL/are_iel_models.
apply: (derivRefl (M := canonical_model D [::] A)).
  exists (Lindenbaum GU nA).
  by move/(truth_lemma AU)/(ndA D); apply: Lindenbaum_nd.
by apply: HK MC _ _.
Qed.

End Admissibility.

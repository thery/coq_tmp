(* Natural deduction for IEL and IEL^-.

   The calculus [nd D G s] for contexts and its extension [ndT D T s] to
   theories (predicates on formulas); weakening and transport between IEL
   and IEL^- ([nd_trans], [ielmReducesIEL]), Krupski's rule
   ([ndKKrupski]), the Lindenbaum construction for theories, up to double
   negation ([Lindenbaum]), and sample derivations of IEL ([t6] ..
   [t9]).  Relies on forms.v and rules.v ([sub_cons], [bound_seq]).

   Follows nd.v of Hagemeier and Kirst, see README.md (private comparison
   copy, not to be published).

   Definitions:
          dtype == minus (IEL^-) or normal (IEL, with intuitionistic
                   reflection K s -> ¬ ¬ s)
        nd D G s == natural deduction
       ndT D T s == derivation from a finite part of the theory T
       maxT T phi == the Lindenbaum extension of T avoiding phi *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From EpistemicLogic Require Import forms rules.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Inductive dtype := minus | normal.

Definition theory := form -> Prop.

Implicit Types (D : dtype) (G O : seq form) (T U : theory) (s t u : form).

(* Natural deduction: [ndIntRefl] is the rule of IEL only. *)
Inductive nd D : seq form -> form -> Prop :=
| ndA G s : s \in G -> nd D G s
| ndE G s : nd D G ⊥ -> nd D G s
| ndII G s t : nd D (s :: G) t -> nd D G (s ⊃ t)
| ndIE G s t : nd D G (s ⊃ t) -> nd D G s -> nd D G t
| ndKImp G s t : nd D G (K (s ⊃ t)) -> nd D G (K s ⊃ K t)
| ndKpos G s : nd D G s -> nd D G (K s)
| ndCEL G s t : nd D G (s ∧ t) -> nd D G s
| ndCER G s t : nd D G (s ∧ t) -> nd D G t
| ndCI G s t : nd D G s -> nd D G t -> nd D G (s ∧ t)
| ndDIL G s t : nd D G s -> nd D G (s ∨ t)
| ndDIR G s t : nd D G t -> nd D G (s ∨ t)
| ndDE G s t u : nd D G (s ∨ t) -> nd D G (s ⊃ u) -> nd D G (t ⊃ u) ->
    nd D G u
| ndIntRefl G s : D = normal -> nd D G (K s) -> nd D G (¬ ¬ s).

(* Derivation from a theory: from a finite part of it. *)
Definition ndT D T s := exists2 L, (forall u, u \in L -> T u) & nd D L s.

Definition subset T U := forall s, T s -> U s.
Definition consT s T : theory := fun u => u = s \/ T u.
Definition ctx2thy G : theory := fun u => u \in G.
Definition empty : theory := fun _ => False.

(* Membership in a small context. *)
Ltac mem := apply: ndA; rewrite !inE ?eqxx ?orbT.

(* Transport of a derivation to a larger context [O] and to a calculus
   [D'], when the intuitionistic reflection of [D] holds in [D'] in the
   contexts that contain [O]. *)
Lemma nd_trans D D' G O s :
  (D = normal -> forall O' t, {subset O <= O'} -> nd D' O' (K t) ->
     nd D' O' (¬ ¬ t)) ->
  nd D G s -> {subset G <= O} -> nd D' O s.
Proof.
move=> HR H; elim: H O HR => {G s} [G s Hs|G s _ IH|G s t _ IH|
  G s t _ IH1 _ IH2|G s t _ IH|G s _ IH|G s t _ IH|G s t _ IH|
  G s t _ IH1 _ IH2|G s t _ IH|G s t _ IH|G s t u _ IH1 _ IH2 _ IH3|
  G s E _ IH] O HR GO.
- exact/ndA/GO.
- exact/ndE/IH.
- apply/ndII/IH; last exact: sub_cons2.
  by move=> E O' u sO; apply: HR E O' u (fun v vO => sO _ (sub_cons _ vO)).
- exact: ndIE (IH1 _ HR GO) (IH2 _ HR GO).
- exact/ndKImp/IH.
- exact/ndKpos/IH.
- exact: ndCEL (IH _ HR GO).
- exact: ndCER (IH _ HR GO).
- exact: ndCI (IH1 _ HR GO) (IH2 _ HR GO).
- exact/ndDIL/IH.
- exact/ndDIR/IH.
- exact: ndDE (IH1 _ HR GO) (IH2 _ HR GO) (IH3 _ HR GO).
- exact: HR E O s (fun _ x => x) (IH _ HR GO).
Qed.

Section Weakening.

Variable D : dtype.

(* Weakening for contexts. *)
Lemma ndW G O s : nd D G s -> {subset G <= O} -> nd D O s.
Proof. by apply: nd_trans => E O' t _; apply: ndIntRefl. Qed.

(* Weakening for theories. *)
Lemma ndtW T U s : ndT D T s -> subset T U -> ndT D U s.
Proof. by case=> L HL Hs TU; exists L => // u /HL/TU. Qed.

(* A derivation from a theory extended by [x] is a derivation from a part
   of the theory extended by [x]. *)
Lemma ndT_cons T x s : ndT D (consT x T) s ->
  exists2 L, (forall u, u \in L -> T u) & nd D (x :: L) s.
Proof.
case=> L HL H; exists (filter (predC1 x) L).
  by move=> u; rewrite mem_filter => /andP[/eqP Hu /HL[]].
by apply: (ndW H) => u Hu; rewrite inE mem_filter /=; case: eqP.
Qed.

(* Weakening by one formula. *)
Lemma consWeak G s t : nd D G s -> nd D (t :: G) s.
Proof. by move=> /ndW; apply; apply: sub_cons. Qed.

(* Contexts with the same elements derive the same formulas. *)
Lemma derivationExtensional G O : G =i O -> forall s, nd D O s <-> nd D G s.
Proof. by move=> GO s; split=> /ndW; apply=> u; rewrite GO. Qed.

End Weakening.

Section ndTAdmissible.

Variables (D : dtype) (T : theory).

(* A rule with one premise holds for theories. *)
Lemma ndt1 s t : (forall G, nd D G s -> nd D G t) -> ndT D T s -> ndT D T t.
Proof. by move=> H [L HL /H]; exists L. Qed.

(* A rule with two premises holds for theories. *)
Lemma ndt2 s1 s2 t : (forall G, nd D G s1 -> nd D G s2 -> nd D G t) ->
  ndT D T s1 -> ndT D T s2 -> ndT D T t.
Proof.
move=> H [L1 H1 D1] [L2 H2 D2]; exists (L1 ++ L2).
  by move=> u; rewrite mem_cat => /orP[/H1|/H2].
by apply: H; [apply: ndW D1 _|apply: ndW D2 _];
  [apply: sub_catl|apply: sub_catr].
Qed.

(* The rules of natural deduction hold for theories: [ndtA] .. [ndtIntRefl]. *)
Lemma ndtA s : T s -> ndT D T s.
Proof. by exists [:: s]; [move=> u; rewrite inE => /eqP->|mem]. Qed.

Lemma ndtE s : ndT D T ⊥ -> ndT D T s.
Proof. by move=> H; apply: ndt1 H => G; apply: ndE. Qed.

Lemma ndtII s t : ndT D (consT s T) t -> ndT D T (s ⊃ t).
Proof. by case/ndT_cons=> L HL H; exists L => //; apply: ndII. Qed.

Lemma ndtIE s t : ndT D T (s ⊃ t) -> ndT D T s -> ndT D T t.
Proof. by move=> H1 H2; apply: ndt2 H1 H2 => G; apply: ndIE. Qed.

Lemma ndtKImp s t : ndT D T (K (s ⊃ t)) -> ndT D T (K s ⊃ K t).
Proof. by move=> H; apply: ndt1 H => G; apply: ndKImp. Qed.

Lemma ndtKpos s : ndT D T s -> ndT D T (K s).
Proof. by move=> H; apply: ndt1 H => G; apply: ndKpos. Qed.

Lemma ndtCEL s t : ndT D T (s ∧ t) -> ndT D T s.
Proof. by move=> H; apply: ndt1 H => G; apply: ndCEL. Qed.

Lemma ndtCER s t : ndT D T (s ∧ t) -> ndT D T t.
Proof. by move=> H; apply: ndt1 H => G; apply: ndCER. Qed.

Lemma ndtCI s t : ndT D T s -> ndT D T t -> ndT D T (s ∧ t).
Proof. by move=> H1 H2; apply: ndt2 H1 H2 => G; apply: ndCI. Qed.

Lemma ndtDIL s t : ndT D T s -> ndT D T (s ∨ t).
Proof. by move=> H; apply: ndt1 H => G; apply: ndDIL. Qed.

Lemma ndtDIR s t : ndT D T t -> ndT D T (s ∨ t).
Proof. by move=> H; apply: ndt1 H => G; apply: ndDIR. Qed.

Lemma ndtDE s t u :
  ndT D T (s ∨ t) -> ndT D T (s ⊃ u) -> ndT D T (t ⊃ u) -> ndT D T u.
Proof.
move=> H1 H2 H3; apply: ndt2 H1 (ndtCI H2 H3) => G H /[dup] /ndCEL.
by move=> /(ndDE H) + /ndCER; apply.
Qed.

Lemma ndtIntRefl s : D = normal -> ndT D T (K s) -> ndT D T (¬ ¬ s).
Proof. by move=> E; apply/ndt1 => G /ndIntRefl; apply. Qed.

End ndTAdmissible.

Arguments ndtA {D T s}.

(* Implication agrees with extending the theory. *)
Lemma ImpAgree D T s t : ndT D T (s ⊃ t) <-> ndT D (consT s T) t.
Proof.
split=> [H|]; last exact: ndtII.
apply: ndtIE (ndtW H _) (ndtA _); first by move=> u; right.
by left.
Qed.

(* Derivation from a context is derivation from its theory. *)
Lemma ndTEq D G s : nd D G s <-> ndT D (ctx2thy G) s.
Proof. by split=> [H|[L HL /ndW]]; [exists G|apply]. Qed.

(* A theory derives what the empty context derives. *)
Lemma nd_ndT D T s : nd D [::] s -> ndT D T s.
Proof. by exists [::]. Qed.

(* [shift [a1; ..; an] s] is a1 ⊃ .. ⊃ an ⊃ s. *)
Fixpoint shift G s := if G is a :: G' then a ⊃ shift G' s else s.

Definition unbox T : theory := fun s => T (K s).

Section shifting.

Variable D : dtype.

(* Distribution of K over implication. *)
Lemma ImplDistr G s t : nd D G (K (s ⊃ t)) -> nd D G (K s ⊃ K t).
Proof. exact: ndKImp. Qed.

(* Implication agrees with extending the context. *)
Lemma ImpAss G s t : nd D G (s ⊃ t) <-> nd D (s :: G) t.
Proof. by split=> [H|]; [apply: ndIE (consWeak _ H) _; mem|apply: ndII]. Qed.

(* K distributes over a chain of implications. *)
Lemma kIfys2 L s G : nd D G (K (shift L s)) -> nd D G (shift (map K L) (K s)).
Proof.
by elim: L G => //= a L IH G H; apply/ndII/IH/ImpAss/ndKImp.
Qed.

(* Moving the end of a context to the conclusion. *)
Lemma partialShift L1 L2 s : nd D (L1 ++ L2) s <-> nd D L1 (shift L2 s).
Proof.
elim: L2 L1 s => [|a L2 IH] L1 s /=; first by rewrite cats0.
have E : a :: L1 ++ L2 =i L1 ++ a :: L2.
  by move=> u; rewrite !(inE, mem_cat) orbCA.
split=> [/(derivationExtensional _ E)/(IH (a :: L1))/ImpAss //|].
by move=> /ImpAss/(IH (a :: L1))/(derivationExtensional _ E).
Qed.

(* Krupski's rule of the sequent calculus is admissible. *)
Lemma ndKKrupski L1 L2 s :
  nd D (L1 ++ L2 ++ map K L1) s -> nd D (L2 ++ map K L1) (K s).
Proof.
move=> H; apply: (ndW (G := (L2 ++ map K L1) ++ map K L1)); last first.
  by move=> u; rewrite !mem_cat; do !case: (_ \in _).
apply/(partialShift (L2 ++ map K L1))/kIfys2/ndKpos/(partialShift _ L1).
by apply: (ndW H) => u; rewrite !mem_cat; do !case: (_ \in _).
Qed.

(* Modal shifting: a formula derived from the unboxed theory is known. *)
Lemma modalShiftingLemma T s : ndT D (unbox T) s -> ndT D T (K s).
Proof.
case=> L HL H; exists (map K L); first by move=> u /mapP[v /HL Hv ->].
by apply/(partialShift [::])/kIfys2/ndKpos/(partialShift [::] L).
Qed.

End shifting.

Section Contexts.

Variable D : dtype.

Definition dedClosed T := forall s, ndT D T s -> T s.
Definition consistent T := ~ ndT D T ⊥.
Definition is_prime T := forall s t, ndT D T (s ∨ t) -> ndT D T s \/ ndT D T t.
Definition is_primeDN T :=
  forall s t, ~ ~ (ndT D T (s ∨ t) -> ndT D T s \/ ndT D T t).

(* The Lindenbaum construction: [decode n] is added at step [n] when it
   does not lead to a derivation of [phi]. *)
Definition insert_form T phi psi : theory :=
  fun z => T z \/ (~ ndT D (consT psi T) phi /\ psi = z).

Fixpoint maxnT T phi n : theory :=
  if n is n'.+1 then insert_form (maxnT T phi n') phi (decode n') else T.

Definition maxT T phi : theory := fun z => exists n, maxnT T phi n z.

(* The construction extends the theory. *)
Lemma max_subset T phi : subset T (maxT T phi).
Proof. by move=> s Hs; exists 0. Qed.

(* The steps form a chain. *)
Lemma maxn_subset_ij T phi i j :
  i <= j -> subset (maxnT T phi i) (maxnT T phi j).
Proof.
elim: j => [|j IH]; first by rewrite leqn0 => /eqP->.
by rewrite leq_eqVlt => /predU1P[->//|/IH H] s /H; left.
Qed.

(* A finite part of the limit is in some step. *)
Lemma maxnlist (L : seq form) T phi : (forall s, s \in L -> maxT T phi s) ->
  exists i, forall s, s \in L -> maxnT T phi i s.
Proof. by apply: bound_seq => i j s ij; apply: maxn_subset_ij. Qed.

(* The limit derives what some step derives. *)
Lemma maxn_chain T phi s :
  ndT D (maxT T phi) s <-> exists i, ndT D (maxnT T phi i) s.
Proof.
split=> [[L /maxnlist[i Hi] Hs]|[i /ndtW H]]; first by exists i; exists L.
by apply: H => u Hu; exists i.
Qed.

(* No step derives [phi]. *)
Lemma does_not_derive_i T phi i : ~ ndT D T phi -> ~ ndT D (maxnT T phi i) phi.
Proof.
move=> nT; elim: i => //= i IH H; apply: IH.
have sub : subset (maxnT T phi i.+1) (consT (decode i) (maxnT T phi i)).
  by move=> s [Hs|[_ <-]]; [right|left].
by apply: (ndtW H) => s [//|[Hn _]]; case: Hn; apply: ndtW H sub.
Qed.

(* The limit does not derive [phi]. *)
Lemma does_not_derive T phi : ~ ndT D T phi -> ~ ndT D (maxT T phi) phi.
Proof. by move=> nT /maxn_chain[i]; apply: does_not_derive_i. Qed.

(* A smaller theory derives less. *)
Lemma subset_derives T U s : subset T U -> ~ ndT D U s -> ~ ndT D T s.
Proof. by move=> TU nU /ndtW/(_ TU). Qed.

(* The limit is deductively closed. *)
Lemma maxIsTheory T phi s :
  ~ ndT D T phi -> ndT D (maxT T phi) s -> maxT T phi s.
Proof.
move=> nT Hs; have [n En] := decode_surj s; exists n.+1; right; split=> // H.
apply: (does_not_derive nT); apply: ndtIE (ndtII (ndtW H _)) Hs => u.
by rewrite En => -[->|Hu]; [left|right; exists n].
Qed.

(* In the limit, membership is derivability. *)
Lemma max_nd_is_in T phi s :
  ~ ndT D T phi -> ndT D (maxT T phi) s <-> maxT T phi s.
Proof. by move=> nT; split=> [/maxIsTheory|/ndtA]; apply. Qed.

(* A formula not in the limit implies [phi] there, up to double negation. *)
Lemma max_does_not_derive_lemma T phi s : ~ ndT D T phi -> ~ maxT T phi s ->
  ~ ~ ndT D (maxT T phi) (s ⊃ phi).
Proof.
move=> nT nM nI; have [n En] := decode_surj s.
apply: nM; exists n.+1; right; rewrite En; split=> // H.
by apply/nI/ImpAgree; apply: ndtW H _ => u [->|Hu]; [left|right; exists n].
Qed.

(* The limit is prime, up to double negation. *)
Lemma maxprime T phi : ~ ndT D T phi -> is_primeDN (maxT T phi).
Proof.
move=> nT s t nP.
have nt : ~ maxT T phi t by move=> Ht; apply: nP => _; right; apply: ndtA.
have ns : ~ maxT T phi s by move=> Hs; apply: nP => _; left; apply: ndtA.
apply: (max_does_not_derive_lemma nT nt) => Ht.
apply: (max_does_not_derive_lemma nT ns) => Hs.
by apply: nP => /ndtDE/(_ Hs Ht)/(does_not_derive nT).
Qed.

(* Lindenbaum lemma. *)
Lemma Lindenbaum T phi : ~ ndT D T phi ->
  [/\ subset T (maxT T phi), ~ ndT D (maxT T phi) phi,
      is_primeDN (maxT T phi) & dedClosed (maxT T phi)].
Proof.
move=> nT; split; [exact: max_subset|exact: does_not_derive|exact: maxprime|].
by move=> s; apply: maxIsTheory.
Qed.

End Contexts.

(* The empty theory derives what the empty context derives. *)
Lemma ndT_empty D s : ndT D empty s <-> nd D [::] s.
Proof.
split=> [[[|a L] HL Hs] //|]; last exact: nd_ndT.
by case: (HL a (mem_head _ _)).
Qed.

Section Derivations.

(* Triple negation. *)
Lemma tripleNegIEL D T s : ndT D T (¬ s) <-> ndT D T (¬ ¬ ¬ s).
Proof.
have H1 : nd D [::] ((¬ s) ⊃ ¬ ¬ ¬ s).
  by apply/ndII/ndII/(ndIE (s := ¬ s)); mem.
have H2 : nd D [::] ((¬ ¬ ¬ s) ⊃ ¬ s).
  by apply/ndII/ndII/(ndIE (s := ¬ ¬ s)); [mem|apply/ndII/(ndIE (s := s)); mem].
by split=> H; [apply: ndtIE (nd_ndT _ H1) H|apply: ndtIE (nd_ndT _ H2) H].
Qed.

(* A closed derivation holds in any context. *)
Lemma nd0W D G s : nd D [::] s -> nd D G s.
Proof. by move/ndW; apply. Qed.

(* Contraposition. *)
Lemma IELContra D T s t : ndT D T (s ⊃ t) -> ndT D T ((¬ t) ⊃ (¬ s)).
Proof.
apply: ndtIE; apply: nd_ndT; apply/ndII/ndII/ndII/(ndIE (s := t)); first by mem.
by apply: (ndIE (s := s)); mem.
Qed.

(* Not known implies not true. *)
Lemma nK_n D G s : nd D G (¬ K s) -> nd D G (¬ s).
Proof.
by move=> H; apply/ndII/(ndIE (s := K s)); [apply: consWeak|apply/ndKpos; mem].
Qed.

(* The derivations below are in IEL. *)
Local Notation ndn := (nd normal) (only parsing).
Local Notation ndTn := (ndT normal) (only parsing).

(* Knowledge of falsity is refutable. *)
Lemma IELKBot : ndTn empty (¬ K ⊥).
Proof.
apply/ndT_empty/ndII/(ndIE (s := ¬ ⊥)); first by apply: ndIntRefl => //; mem.
by apply: ndII; mem.
Qed.

(* A formula cannot be both known and false. *)
Lemma IELTruthB s : ndTn empty (¬ (K s ∧ ¬ s)).
Proof.
apply/ndT_empty/ndII/(ndIE (s := ¬ ¬ s)).
  by apply/ndII/(ndIE (s := ¬ s)); [mem|apply: (ndCER (s := K s)); mem].
by apply: ndIntRefl => //; apply: (ndCEL (t := ¬ s)); mem.
Qed.

(* A false formula is not known, in context. *)
Lemma IELTruthC_nd s : ndn [::] ((¬ s) ⊃ (¬ K s)).
Proof.
apply/ndII/ndII/(ndIE (s := ¬ ¬ s)); last by apply: ndIntRefl => //; mem.
by apply/ndII/(ndIE (s := ¬ s)); mem.
Qed.

(* A false formula is not known. *)
Lemma IELTruthC s : ndTn empty ((¬ s) ⊃ (¬ K s)).
Proof. exact/ndT_empty/IELTruthC_nd. Qed.

(* Double negation commutes with implication. *)
Lemma ndTautologyNotNotX D X Y :
  ndT D empty (((¬ ¬ X) ⊃ (¬ ¬ Y)) ⊃ (¬ ¬ (X ⊃ Y))) /\
  ndT D empty ((¬ ¬ (X ⊃ Y)) ⊃ ((¬ ¬ X) ⊃ (¬ ¬ Y))).
Proof.
split; apply/ndT_empty.
  apply/ndII/ndII/(ndIE (s := X ⊃ Y)); first by mem.
  apply/ndII/ndE/(ndIE (s := ¬ Y)).
    apply: (ndIE (s := ¬ ¬ X)); first by mem.
    by apply/ndII/(ndIE (s := X)); mem.
  by apply/ndII/(ndIE (s := X ⊃ Y)); [mem|apply: ndII; mem].
apply/ndII/ndII/ndII/(ndIE (s := ¬ (X ⊃ Y))); first by mem.
apply/ndII/(ndIE (s := ¬ X)); first by mem.
by apply/ndII/(ndIE (s := Y)); [mem|apply: (ndIE (s := X)); mem].
Qed.

(* It is not false that knowledge implies truth. *)
Lemma IELTruthD s : ndTn empty (¬ ¬ (K s ⊃ s)).
Proof.
apply/ndT_empty/ndII/(ndIE (s := ¬ s)).
  apply/ndII/(ndIE (s := K s ⊃ s)); first by mem.
  apply/ndII/ndE/(ndIE (s := K s)); last by mem.
  by apply: (ndIE (s := ¬ s)); [apply: nd0W; apply: IELTruthC_nd|mem].
by apply/ndII/(ndIE (s := K s ⊃ s)); [mem|apply: ndII; mem].
Qed.

(* Knowing a negation implies the negation, in context. *)
Lemma t6_nd G s : ndn G ((K (¬ s)) ⊃ ¬ s).
Proof.
apply/ndII/ndII/(ndIE (s := ¬ ¬ s)); first by apply: ndIntRefl => //; mem.
by apply/ndII/(ndIE (s := s)); mem.
Qed.

(* Knowing a negation implies the negation. *)
Lemma t6 T s : ndTn T ((K (¬ s)) ⊃ ¬ s).
Proof. exact/nd_ndT/t6_nd. Qed.

(* Modus ponens on theories. *)
Lemma implToCoq D T s t : ndT D T (s ⊃ t) -> ndT D T s -> ndT D T t.
Proof. exact: ndtIE. Qed.

(* Knowing a negation gives the negation. *)
Lemma t6C T s : ndTn T (K (¬ s)) -> ndTn T (¬ s).
Proof. exact/implToCoq/t6. Qed.

(* Not knowing is knowing the negation, in context. *)
Lemma t7_nd s : ndn [::] ((¬ (K s)) ⊃ (K (¬ s))) /\
                ndn [::] ((K (¬ s)) ⊃ ¬ (K s)).
Proof.
split; apply: ndII.
  by apply/ndKpos/ndII/(ndIE (s := K s)); [mem|apply/ndKpos; mem].
apply/ndII/(ndIE (s := ¬ ¬ s)); last by apply: ndIntRefl => //; mem.
by apply/ndII/(ndIE (s := ¬ s)); [mem|apply: ndIE (t6_nd _ _) _; mem].
Qed.

(* Not knowing is knowing the negation. *)
Lemma t7 s : ndTn empty ((¬ (K s)) ⊃ (K (¬ s))) /\
             ndTn empty ((K (¬ s)) ⊃ ¬ (K s)).
Proof. by have [H1 H2] := t7_nd s; split; apply/ndT_empty. Qed.

(* Not knowing is the negation. *)
Lemma t8 s : ndTn empty ((¬ K s) <--> (¬ s)).
Proof.
apply/ndT_empty/ndCI; first by apply/ndII/nK_n; mem.
exact: IELTruthC_nd.
Qed.

(* A formula cannot be both unknown and with an unknown negation. *)
Lemma t9 s : ndTn empty (¬ ((¬ K s) ∧ ¬ (K (¬ s)))).
Proof.
apply/ndT_empty/ndII/(ndIE (s := ¬ s)).
  by apply/nK_n/(ndCER (s := ¬ K s)); mem.
by apply/nK_n/(ndCEL (t := ¬ K (¬ s))); mem.
Qed.

End Derivations.

Section IELMtoIEL.

(* IEL derivations are IEL^- derivations from ¬ K ⊥. *)
Lemma ielToIELM G s : nd normal G s -> nd minus (¬ K ⊥ :: G) s.
Proof.
move=> H; apply: nd_trans H _ => [_ O t sO HK|]; last exact: sub_cons.
apply/ndII/(ndIE (s := K ⊥)); first by apply/ndA/sub_cons/sO/mem_head.
by apply: ndIE (consWeak _ HK); apply/ndKImp/ndKpos; mem.
Qed.

(* IEL^- derivations are IEL derivations. *)
Lemma ielmToIEL D G s : nd D G s -> nd normal G s.
Proof. by move=> H; apply: nd_trans H _ => // _ O t _; apply: ndIntRefl. Qed.

(* Discharging ¬ K ⊥ in IEL. *)
Lemma ielmToIELKb G s : nd minus (¬ K ⊥ :: G) s ->
  forall G', {subset G <= G'} -> nd normal G' s.
Proof.
move=> H G' GG'; apply: (ndIE (s := ¬ K ⊥)); last exact/nd0W/ndT_empty/IELKBot.
exact/ndII/(ndW (ielmToIEL H))/sub_cons2.
Qed.

(* IEL is IEL^- with the axiom ¬ K ⊥. *)
Lemma ielmReducesIEL G s : nd minus (¬ K ⊥ :: G) s <-> nd normal G s.
Proof. by split=> [/ielmToIELKb|/ielToIELM]; apply. Qed.

(* The same for theories. *)
Lemma ielmReducesIEL_theories T s :
  ndT minus (consT (¬ K ⊥) T) s <-> ndT normal T s.
Proof.
split=> [/ndT_cons[L HL /ielmReducesIEL H]|[L HL /ielToIELM H]];
  first by exists L.
by exists (¬ K ⊥ :: L) => // u; rewrite inE => /predU1P[->|/HL]; [left|right].
Qed.

End IELMtoIEL.

(* Excluded middle is not refutable. *)
Lemma wm (P : Prop) : ~ ~ (P \/ ~ P).
Proof. by move=> H; apply: (H); right=> p; apply: H; left. Qed.

(* Double negation commutes with implication in Prop. *)
Lemma linCoq (X Y : Prop) : (~ ~ X -> ~ ~ Y) -> ~ ~ (X -> Y).
Proof. by move=> H nI; apply: (H) => [nX|y]; apply: nI => // x; case: nX. Qed.

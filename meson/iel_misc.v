(* Embeddings of IEL into type theory and into IPC, finiteness notions,
   the knowability paradox and Percival's criticism, and the remaining
   tools on contexts.

   Transcription in mathcomp style of the files embeddingCoq.v,
   embeddingIPC.v, finiteness.v, percival.v and toolbox.v of C. Hagemeier
   and D. Kirst, "Constructive and Mechanised Meta-Theory of IEL and Similar
   Modal Logics" (Coq development, github uds-psl/intuitionistic-epistemic-
   logic, branch extension).  Private comparison copy, not to be published.

   Their file percival.v states its premises as axioms; here they are
   section variables and hypotheses, so nothing is assumed globally.

   Definitions:
   ndt G s == type-valued natural deduction for IEL
   translate env s == the type of proofs of s, K read as inhabitation
   ndI G s == natural deduction for IPC
   emb s == the embedding of IEL into IPC, K s read as (s -> E) -> s *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From Meson Require Import iel_forms iel_nd iel_sc.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Shallow.

Implicit Types (G : seq form) (s t u : form).

Variable env : nat -> Type.

Inductive inhabited (A : Type) : Type := inhabits of A.

Inductive ndt : seq form -> form -> Type :=
| ndtE G s : ndt G ⊥ -> ndt G s
| ndtA G s : s \in G -> ndt G s
| ndtII G s t : ndt (s :: G) t -> ndt G (s ⊃ t)
| ndtIE G s t : ndt G (s ⊃ t) -> ndt G s -> ndt G t
| ndtCI G s t : ndt G s -> ndt G t -> ndt G (s ∧ t)
| ndtCEL G s t : ndt G (s ∧ t) -> ndt G s
| ndtCER G s t : ndt G (s ∧ t) -> ndt G t
| ndtDIL G s t : ndt G s -> ndt G (s ∨ t)
| ndtDIR G s t : ndt G t -> ndt G (s ∨ t)
| ndtDE G s t u : ndt G (s ⊃ u) -> ndt G (t ⊃ u) -> ndt G (s ∨ t) ->
    ndt G u
| ndtKpos G s : ndt G s -> ndt G (K s)
| ndtKImp G s t : ndt G (K (s ⊃ t)) -> ndt G (K s ⊃ K t)
| ndtPosIntro G s : ndt G (K s) -> ndt G (¬ ¬ s).

Fixpoint translate s : Type :=
  match s with
  | K a => inhabited (translate a)
  | a ⊃ b => translate a -> translate b
  | a ∧ b => translate a * translate b
  | a ∨ b => translate a + translate b
  | ⊥ => False
  | Var k => env k
  end.

Definition multiTrans G s := (forall a, a \in G -> translate a) -> translate s.

(* A derivation gives a function from the translations of its context to
   the translation of its conclusion. *)
Lemma ndCorrect G s : ndt G s -> multiTrans G s.
Proof.
rewrite /multiTrans; elim=> {G s} /=.
- by move=> G s _ IH /IH.
- by move=> G s sG H; apply: H.
- move=> G s t _ IH H x; apply: IH => a; rewrite inE.
  by case: eqP => [-> _|_ /H].
- by move=> G s t _ IH1 _ IH2 H; apply: (IH1 H) (IH2 H).
- by move=> G s t _ IH1 _ IH2 H; split; [apply: IH1|apply: IH2].
- by move=> G s t _ IH /IH[].
- by move=> G s t _ IH /IH[].
- by move=> G s t _ IH /IH; left.
- by move=> G s t _ IH /IH; right.
- by move=> G s t u _ IH1 _ IH2 _ IH3 H; case: (IH3 H) => [/(IH1 H)|/(IH2 H)].
- by move=> G s _ IH /IH.
- by move=> G s t _ IH /IH[f] [x]; split; apply: f.
by move=> G s _ IH /IH[x]; apply.
Qed.

(* A closed derivation gives an inhabitant of the translation. *)
Lemma ndCorrectNil s : ndt [::] s -> translate s.
Proof. by move=> /ndCorrect; apply. Qed.

(* Type-valued natural deduction is consistent. *)
Lemma nd_type_consistent : ndt [::] ⊥ -> False.
Proof. exact: ndCorrectNil. Qed.

End Shallow.

Section Embedding.

Definition E := VarI 0.

Fixpoint emb f :=
  match f with
  | K x => ImpI (ImpI (emb x) E) (emb x)
  | Imp a b => ImpI (emb a) (emb b)
  | And a b => AndI (emb a) (emb b)
  | Or a b => OrI (emb a) (emb b)
  | Bot => BotI
  | Var k => VarI k
  end.

Inductive ndI : seq formIPC -> formIPC -> Prop :=
| ndiE A s : ndI A BotI -> ndI A s
| ndiA A s : s \in A -> ndI A s
| ndiII A s t : ndI (s :: A) t -> ndI A (ImpI s t)
| ndiIE A s t : ndI A (ImpI s t) -> ndI A s -> ndI A t
| ndiCI A s t : ndI A s -> ndI A t -> ndI A (AndI s t)
| ndiCEL A s t : ndI A (AndI s t) -> ndI A s
| ndiCER A s t : ndI A (AndI s t) -> ndI A t
| ndiDIL A s t : ndI A s -> ndI A (OrI s t)
| ndiDIR A s t : ndI A t -> ndI A (OrI s t)
| ndiDE A s t v : ndI A (ImpI s v) -> ndI A (ImpI t v) -> ndI A (OrI s t) ->
    ndI A v.

(* Derivations in IPC are preserved by context extension. *)
Lemma ndiWeak A s : ndI A s -> forall B, {subset A <= B} -> ndI B s.
Proof.
elim=> {A s} [A s _ IH|A s sA|A s t _ IH|A s t _ IH1 _ IH2|A s t _ IH1 _ IH2|
  A s t _ IH|A s t _ IH|A s t _ IH|A s t _ IH|A s t v _ IH1 _ IH2 _ IH3] B AB.
- exact/ndiE/IH.
- exact/ndiA/AB.
- by apply/ndiII/IH => x; rewrite !inE => /orP[->|/AB->]; rewrite ?orbT.
- exact: ndiIE (IH1 _ AB) (IH2 _ AB).
- exact: ndiCI (IH1 _ AB) (IH2 _ AB).
- exact: ndiCEL (IH _ AB).
- exact: ndiCER (IH _ AB).
- exact: ndiDIL (IH _ AB).
- exact: ndiDIR (IH _ AB).
exact: ndiDE (IH1 _ AB) (IH2 _ AB) (IH3 _ AB).
Qed.

(* Extension of a context by one formula. *)
Lemma ndiW1 A s t : ndI A s -> ndI (t :: A) s.
Proof. by move=> H; apply: (ndiWeak H) => x xA; rewrite inE xA orbT. Qed.

(* Modus ponens with a hypothesis of the context. *)
Lemma ndiMP A s t : ImpI s t \in A -> ndI A s -> ndI A t.
Proof. by move=> H; apply/ndiIE/ndiA. Qed.

(* The embedding maps derivations of IEL to derivations of IPC. *)
Lemma embedding D G s : nd D G s -> ndI (map emb G) (emb s).
Proof.
elim=> {G s} /= [G s sG|G s _ IH|G s t _ IH|G s t _ IH1 _ IH2|G s t _ IH|
  G s _ IH|G s t _ IH|G s t _ IH|G s t _ IH1 _ IH2|G s t _ IH|G s t _ IH|
  G s t u _ IH1 _ IH2 _ IH3|G s _ _ IH].
- exact/ndiA/map_f.
- exact: ndiE.
- exact: ndiII.
- exact: ndiIE IH1 IH2.
- (* K (s -> t) -> K s -> K t *)
  do 2 apply: ndiII; set A := [:: _, _ & _].
  have AB B : {subset A <= B} -> emb s \in B -> ndI B (emb t).
    move=> AB sB; have GB : {subset [seq emb i | i <- G] <= B}.
      by move=> x xG; apply: AB; rewrite !inE xG !orbT.
    apply: ndiIE (ndiIE (ndiWeak IH GB) _) (ndiA sB).
    apply/ndiII/(ndiMP (s := emb t)).
      by rewrite !inE AB ?orbT // mem_head.
    apply: (ndiMP (s := emb s)); first exact: mem_head.
    by apply: ndiA; rewrite inE sB orbT.
  have es : ndI A (emb s).
    apply: (ndiMP (s := ImpI (emb s) E)); first by rewrite !inE eqxx orbT.
    apply/ndiII/(ndiMP (s := emb t)); first by rewrite !inE eqxx orbT.
    by apply: AB => [x xA|]; rewrite inE ?xA ?orbT ?eqxx.
  apply: ndiIE (ndiII (AB _ _ (mem_head _ _))) es => x xA.
  by rewrite inE xA orbT.
- by apply/ndiII/ndiW1.
- exact: ndiCEL IH.
- exact: ndiCER IH.
- exact: ndiCI IH1 IH2.
- exact: ndiDIL IH.
- exact: ndiDIR IH.
- exact: ndiDE IH2 IH3 IH1.
(* K s -> ~~ s *)
apply/ndiII/(ndiMP (s := emb s)); first exact: mem_head.
apply: ndiIE (ndiW1 _ IH) _; apply/ndiII/ndiE.
by apply: (ndiMP (s := emb s)); [rewrite !inE eqxx orbT|apply/ndiA/mem_head].
Qed.

End Embedding.

Section Finiteness.

Definition lfin (A : eqType) := exists L : seq A, forall a, a \in L.

Definition nfin (A : Type) :=
  exists f : A -> nat, injective f /\ exists B, forall a, f a <= B.

Definition injection A B := exists f : A -> B, injective f.

(* Finiteness by a bounded injection into the natural numbers is
   transported back along injections. *)
Lemma travel_nfin (A B : Type) : nfin B -> injection A B -> nfin A.
Proof.
move=> [f [fI [b fb]]] [g gI]; exists (f \o g).
by split; [exact: inj_comp|exists b => a; apply: fb].
Qed.

(* A listable type is finite by a bounded injection into the natural
   numbers. *)
Lemma lfin_nfin (A : eqType) : lfin A -> nfin A.
Proof.
move=> [L HL]; exists (index ^~ L); split; last by exists (size L) => a;
  apply/ltnW; rewrite index_mem.
by move=> a b E; rewrite -(nth_index a (HL a)) E nth_index.
Qed.

End Finiteness.

(* The knowability paradox of Church and Fitch. *)
Section Church.

Variables (K Diamond Box : Prop -> Prop).
Hypothesis Nec : forall P : Prop, P -> Box P.
Hypothesis knowability : forall P : Prop, P -> Diamond (K P).
Hypothesis K_fact : forall A, K A -> A.
Hypothesis k_distr : forall A B, K (A /\ B) -> K A /\ K B.
Hypothesis interdef : forall A, Box (~ A) -> ~ Diamond A.

(* Negation of an existential is a universal negation. *)
Lemma interdefTransl (X : Type) (P : X -> Prop) :
  (~ exists x, P x) <-> (forall x, ~ P x).
Proof. by split=> [H x Px|H [x /H]] //; apply: H; exists x. Qed.

(* Knowability and factivity imply that every truth is known. *)
Lemma CF : ~ exists A, A /\ ~ K A.
Proof.
move=> [A HK]; have nK : ~ K (A /\ ~ K A) by move/k_distr=> [kA /K_fact[]].
exact: interdef (Nec nK) (knowability HK).
Qed.

End Church.

(* Percival's criticism of intuitionistic reflection. *)
Section Percival.

Variable K : Prop -> Prop.

Definition factive := forall P, K P -> P.

Hypothesis irefl : forall P : Prop, P -> ~ ~ K P.

(* An unknown proposition is refuted. *)
Lemma pc1 P : ~ K P -> ~ P.
Proof. by move=> nK /irefl. Qed.

(* For a factive [K], being unknown is being refuted. *)
Lemma pc2 : factive -> forall P, ~ K P <-> ~ P.
Proof. by move=> F P; split=> [/pc1 //|nP /F]. Qed.

(* No proposition is undecided by knowledge. *)
Lemma pc3 P : ~ (~ K P /\ ~ K (~ P)).
Proof. by case=> /pc1 nP /pc1; apply. Qed.

End Percival.

(* The unboxed context is the context followed by its boxed formulas. *)
Lemma unK_decomp G : perm_eq (G ++ remNotK G) (unK G).
Proof. by []. Qed.

(* Lexicographic induction on pairs of natural numbers. *)
Lemma le_wf_ind (P : nat -> nat -> Prop) :
  (forall n m, (forall p q, p < n -> P p q) -> (forall q, q < m -> P n q) ->
     P n m) -> forall n m, P n m.
Proof.
move=> Hrec n; elim/ltn_ind: n => n IHn m; elim/ltn_ind: m => m IHm.
by apply: Hrec => [p q /IHn|q /IHm].
Qed.

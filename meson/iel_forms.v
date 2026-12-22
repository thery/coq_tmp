(* Syntax of IEL.

   Transcription in mathcomp style of the file forms.v of C. Hagemeier and
   D. Kirst, "Constructive and Mechanised Meta-Theory of IEL and Similar
   Modal Logics" (Coq development, github uds-psl/intuitionistic-epistemic-
   logic, branch extension).  Private comparison copy, not to be published.

   The formulas form a [countType] through mathcomp's generic trees: this
   gives decidable equality ([form_eq_dec]) and the enumeration [decode]
   with [decode_surj], which replace the files gentree.v and the
   countability part of forms.v. *)

From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Inductive form :=
| K of form
| Imp of form & form
| And of form & form
| Or of form & form
| Bot
| Var of nat.

(* The formulas of intuitionistic propositional logic. *)
Inductive formIPC :=
| ImpI of formIPC & formIPC
| AndI of formIPC & formIPC
| OrI of formIPC & formIPC
| BotI
| VarI of nat.

Declare Scope iel_scope.
Delimit Scope iel_scope with F.
Open Scope iel_scope.

Notation "⊥" := Bot : iel_scope.
Notation "A ⊃ B" := (Imp A B) (at level 55, right associativity) : iel_scope.
Notation "A ∧ B" := (And A B) (at level 45, left associativity) : iel_scope.
Notation "A ∨ B" := (Or A B) (at level 50, left associativity) : iel_scope.
Notation "¬ A" := (Imp A Bot) (at level 35, right associativity) : iel_scope.
Notation "A <--> B" := (And (Imp A B) (Imp B A)) (at level 57) : iel_scope.

Fixpoint enc f : GenTree.tree nat :=
  match f with
  | K a => GenTree.Node 0 [:: enc a]
  | Imp a b => GenTree.Node 1 [:: enc a; enc b]
  | And a b => GenTree.Node 2 [:: enc a; enc b]
  | Or a b => GenTree.Node 3 [:: enc a; enc b]
  | Bot => GenTree.Node 4 [::]
  | Var k => GenTree.Leaf k
  end.

Fixpoint dec t :=
  match t with
  | GenTree.Leaf k => Var k
  | GenTree.Node 0 [:: a] => K (dec a)
  | GenTree.Node 1 [:: a; b] => Imp (dec a) (dec b)
  | GenTree.Node 2 [:: a; b] => And (dec a) (dec b)
  | GenTree.Node 3 [:: a; b] => Or (dec a) (dec b)
  | _ => Bot
  end.

Lemma encK : cancel enc dec. Proof. by elim=> //= [a ->|a -> b ->|a -> b ->|a -> b ->]. Qed.

#[warnings="-redundant-canonical-projection"]
HB.instance Definition _ := Countable.copy form (can_type encK).

(* Equality of formulas is decidable. *)
Lemma form_eq_dec (x y : form) : {x = y} + {x <> y}.
Proof. by case: (eqVneq x y) => [->|/eqP]; [left|right]. Qed.

Fixpoint encI f : GenTree.tree nat :=
  match f with
  | ImpI a b => GenTree.Node 0 [:: encI a; encI b]
  | AndI a b => GenTree.Node 1 [:: encI a; encI b]
  | OrI a b => GenTree.Node 2 [:: encI a; encI b]
  | BotI => GenTree.Node 3 [::]
  | VarI k => GenTree.Leaf k
  end.

Fixpoint decI t :=
  match t with
  | GenTree.Leaf k => VarI k
  | GenTree.Node 0 [:: a; b] => ImpI (decI a) (decI b)
  | GenTree.Node 1 [:: a; b] => AndI (decI a) (decI b)
  | GenTree.Node 2 [:: a; b] => OrI (decI a) (decI b)
  | _ => BotI
  end.

Lemma encIK : cancel encI decI. Proof. by elim=> //= a -> b ->. Qed.

#[warnings="-redundant-canonical-projection"]
HB.instance Definition _ := Countable.copy formIPC (can_type encIK).

(* Equality of IPC formulas is decidable. *)
Lemma formI_eq_dec (x y : formIPC) : {x = y} + {x <> y}.
Proof. by case: (eqVneq x y) => [->|/eqP]; [left|right]. Qed.

(* The number of connectives of a formula. *)
Fixpoint fsize f :=
  match f with
  | K a => (fsize a).+1
  | Imp a b | And a b | Or a b => (fsize a + fsize b).+1
  | _ => 0
  end.

(* The enumeration of formulas. *)
Definition decode n := odflt Bot (unpickle n).

(* Every formula is enumerated. *)
Lemma decode_surj f : exists n, decode n = f.
Proof. by exists (pickle f); rewrite /decode pickleK. Qed.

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

Implicit Types (G O : seq form).

(* The formulas [s] such that [K s] is in a context. *)
Definition remNotK G := pmap (fun f => if f is K s then Some s else None) G.

(* The unboxed formulas of a context. *)
Lemma remNotK_in_iff G s : (s \in remNotK G) = (K s \in G).
Proof.
rewrite mem_pmap; apply/mapP/idP => [[[] // x Hx [->]] //|Hs].
by exists (K s).
Qed.

(* [remNotK] is monotone. *)
Lemma remNotK_subset G O : {subset G <= O} -> {subset remNotK G <= remNotK O}.
Proof. by move=> GO s; rewrite !remNotK_in_iff => /GO. Qed.

(* The context of the premise of the right rule for [K]: the context and
   its unboxed formulas. *)
Definition unK G := G ++ remNotK G.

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

(* A context splits into its unboxed part and its boxed part. *)
Lemma unK_justKNoK G : perm_eq G (notK G ++ map K (remNotK G)).
Proof.
elim: G => // -[a|a b|a b|a b||k] G IH //=; rewrite ?perm_cons //.
by rewrite perm_sym -cat1s perm_catCA /= perm_cons perm_sym.
Qed.

Definition sf_closed G := forall u, u \in G -> {subset subf u <= G}.

(* Subformula closure is preserved by concatenation. *)
Lemma sf_closed_app G O : sf_closed G -> sf_closed O -> sf_closed (G ++ O).
Proof.
move=> cG cO u; rewrite mem_cat => /orP[/cG|/cO] H v /H;
  by rewrite mem_cat => ->; rewrite ?orbT.
Qed.

(* Adding a formula whose immediate subformulas are present preserves
   subformula closure. *)
Lemma sf_closed_cons u G :
  {subset subf u <= G} -> sf_closed G -> sf_closed (u :: G).
Proof.
move=> uG cG v; rewrite inE => /predU1P[->|/cG H] w; rewrite inE.
  by move=> /uG ->; rewrite orbT.
by move=> /H ->; rewrite orbT.
Qed.

Fixpoint scl1 s : seq form :=
  s :: match s with
       | Imp a b | And a b | Or a b => scl1 a ++ scl1 b
       | K a => scl1 a
       | _ => [::]
       end.

(* A formula is among its subformulas. *)
Lemma scl1_in s : s \in scl1 s.
Proof. by case: s => *; apply: mem_head. Qed.

(* The subformulas of a formula are closed under subformulas. *)
Lemma scl1_closed s : sf_closed (scl1 s).
Proof.
elim: s => [a IHa|a IHa b IHb|a IHa b IHb|a IHa b IHb||k] /=.
- apply: sf_closed_cons IHa => v; rewrite inE => /eqP->.
  by rewrite scl1_in.
- apply: sf_closed_cons (sf_closed_app IHa IHb) => v.
  by rewrite !inE mem_cat => /orP[] /eqP->; rewrite scl1_in ?orbT.
- apply: sf_closed_cons (sf_closed_app IHa IHb) => v.
  by rewrite !inE mem_cat => /orP[] /eqP->; rewrite scl1_in ?orbT.
- apply: sf_closed_cons (sf_closed_app IHa IHb) => v.
  by rewrite !inE mem_cat => /orP[] /eqP->; rewrite scl1_in ?orbT.
- by move=> u; rewrite inE => /eqP->.
- by move=> u; rewrite inE => /eqP->.
Qed.

Definition scl G := flatten (map scl1 G).

(* A context is among its subformulas. *)
Lemma scl_incl' G : {subset G <= scl G}.
Proof.
elim: G => // a G IH v; rewrite inE /scl /= mem_cat.
by case/predU1P=> [->|/IH ->]; rewrite ?scl1_in ?orbT.
Qed.

(* A context included in another is among the subformulas of the other. *)
Lemma scl_incl G O : {subset G <= O} -> {subset G <= scl O}.
Proof. by move=> GO v /GO/scl_incl'. Qed.

(* The subformulas of a context are closed under subformulas. *)
Lemma scl_closed G : sf_closed (scl G).
Proof.
elim: G => [u //|a G IH]; rewrite /scl /=.
by apply: sf_closed_app; [apply: scl1_closed|apply: IH].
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

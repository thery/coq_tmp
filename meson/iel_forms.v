(* Syntax of IEL: formulas, contexts and subformulas.

   Formulas [form] (with the modality [K], "known") and the formulas
   [formIPC] of intuitionistic propositional logic are [countType]s
   through mathcomp's generic trees, which gives decidable equality
   ([form_eq_dec]) and an enumeration [decode] ([decode_surj]).  The file
   also defines the unboxing of a context ([remNotK], [unK]), the
   subformula closure ([scl]) and the properties of an entailment relation
   ([Properties] section).  Relies on mathcomp only.

   Follows forms.v (and part of toolbox.v) of Hagemeier and Kirst, see
   README.md (private comparison copy, not to be published).

   Definitions:
        remNotK G == the formulas s such that K s is in G
            unK G == G followed by remNotK G
           subf s == the immediate subformulas of s
      sf_closed G == G is closed under immediate subformulas
           scl1 s == the subformulas of s (with repetitions)
            scl G == the subformulas of the formulas of G *)

From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* The formulas of IEL; [K s] reads "s is known". *)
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

(* The encoding into generic trees, for the [countType] instance. *)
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

Lemma encK : cancel enc dec.
Proof. by elim=> //= [a ->|a -> b ->|a -> b ->|a -> b ->]. Qed.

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

(* Membership in [remNotK G]. *)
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

(* Membership in [unK G]. *)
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

(* The formulas of a context that are not boxes. *)
Definition notK G := [seq f <- G | if f is K _ then false else true].

(* A context is, up to permutation, its formulas that are not boxes
   followed by its boxes. *)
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
move=> uG cG v /predU1P[->|/cG H] w; [move/uG|move/H]; exact: predU1r.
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
elim: s => [a IHa|a IHa b IHb|a IHa b IHb|a IHa b IHb||k] /=;
  apply: sf_closed_cons => //; try exact: sf_closed_app.
all: move=> v /[!inE]; rewrite ?mem_cat; try by move=> /eqP->; rewrite scl1_in.
all: by case/orP=> /eqP->; rewrite scl1_in ?orbT.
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

(* Properties of an entailment relation [E] between contexts and formulas:
   the structural rules and the characterisations of the connectives. *)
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

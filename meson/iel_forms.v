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

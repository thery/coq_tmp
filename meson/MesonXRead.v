(* The formula [fform] of the first-order checkers (MesonFCheck.v,
   MesonFICheck.v) of a reified goal [xform] (MesonPrep.v): ¬A is A ⇒ ⊥,
   A ⇔ B is (A ⇒ B) ∧ (B ⇒ A), and ⊤, ⊥ are read as the given formulas
   [qt], [qb].  nano reads them as formulas over two atoms ([nanof],
   MesonNano.v: nano has no ⊤, ⊥), nanoi as [QTop], [QBot] ([fixf],
   MesonNanoIKripke.v).  No axiom. *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Meson Require Import MesonFTerm MesonFCheck MesonPrep.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Fixpoint xread (qt qb : fform) g :=
  match g with
  | XAtom k ts => QAtom k ts
  | XTop => qt
  | XBot => qb
  | XNot a => QImp (xread qt qb a) QBot
  | XAnd a b => QAnd (xread qt qb a) (xread qt qb b)
  | XOr a b => QOr (xread qt qb a) (xread qt qb b)
  | XImp a b => QImp (xread qt qb a) (xread qt qb b)
  | XIff a b =>
      QAnd (QImp (xread qt qb a) (xread qt qb b)) (QImp (xread qt qb b) (xread qt qb a))
  | XAll _ a => QAll (xread qt qb a)
  | XEx _ a => QEx (xread qt qb a)
  end.

(* When [qt] always holds and [qb] never does, the reading of [g] has the
   meaning of [g]. *)
Lemma xread_holds D d0 F P qt qb g e :
  (forall e, holds d0 F P e qt) -> (forall e, ~ holds d0 F P e qb) ->
  holds d0 F P e (xread qt qb g) <-> @xholds D d0 F P e g.
Proof.
move=> Ht Hb; elim: g e => [k ts|||a IH|a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa b IHb|i a IH|i a IH] e /=.
- by [].
- by split.
- by split=> // /Hb.
- by rewrite IH.
- by rewrite IHa IHb.
- by rewrite IHa IHb.
- by rewrite IHa IHb.
- by rewrite IHa IHb; split=> [[]|[]]; split.
- by split=> H d; apply/IH.
- by split=> -[d H]; exists d; apply/IH.
Qed.

(* Tests of the first-order checker fcheck (MesonFCheck.v). *)
From mathcomp Require Import ssreflect ssrbool seq.
From Meson Require Import MesonFTerm MesonFCheck.

(* The drinker's paradox: exists y, forall x, P y -> P x.  The γ node ∃
   gets the constant c, the δ node ∀ the Skolem term sk(c); the literal
   P x is connected to a second instance of P y, with y := sk(c). *)
Definition drinker :=
  QEx (QAll (QImp (QAtom 0 [:: TVar 1]) (QAtom 0 [:: TVar 0]))).

Definition c := TFun 0 [::].

Definition drinker_cert :=
  FGamma c (FDelta (FAlpha true
    (FConn [:: false; false; false] [:: ([::], TSk [:: false] [:: c])] FDone))).

Example drinker_ok : fcheck drinker drinker_cert.
Proof. by vm_compute. Qed.

Lemma drinker_holds (D : Type) (d0 : D) (P : D -> Prop) :
  exists y, forall x, P y -> P x.
Proof.
exact: (fcheck_sound drinker_ok d0 (fun _ _ => d0) (fun _ ds => P (head d0 ds))).
Qed.

(* The same proof with y := c in the second instance is rejected: the
   two atoms differ. *)
Example drinker_bad :
  fcheck drinker (FGamma c (FDelta (FAlpha true
    (FConn [:: false; false; false] [:: ([::], c)] FDone)))) = false.
Proof. by vm_compute. Qed.

Print Assumptions drinker_holds.

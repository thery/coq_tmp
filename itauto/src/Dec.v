(* Decidable atoms through a class (itauto, ReifClasses.v, the classes
   DecP0 .. DecP2).  An atom P with an instance [MitautoDec P] is decided by
   the boolean [mitauto_decide P]; the reader (dec.elpi, used by Tactic.v)
   takes, for each such atom met in the goal or its Prop hypotheses, the
   fact [(P -> mitauto_decide P) /\ (mitauto_decide P -> P)] ([itp_dec]);
   their conjunction becomes one premise of the goal, so that the
   solver, which sees [is_true b] as a decidable atom, may reason
   classically on P (case split, the introduction rule with a decidable
   goal).  The solver is unchanged; the facts are proved here. *)

From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* The proposition P is decided by the boolean [mitauto_decide P]. *)
Class MitautoDec (P : Prop) := MitautoDecide {
  mitauto_decide : bool;
  mitauto_decideP : reflect P mitauto_decide }.
Arguments mitauto_decide P {_}.

(* A decidable atom holds iff its boolean holds. *)
Lemma itp_dec P (D : MitautoDec P) : (P -> mitauto_decide P) /\ (mitauto_decide P -> P).
Proof. by case: D => b /= /rwP. Qed.

(* Equality on an eqType is decided by [==]. *)
#[export] Instance itp_dec_eq (T : eqType) (x y : T) : MitautoDec (x = y) := MitautoDecide eqP.

(* Comparisons on nat. *)
#[export] Instance itp_dec_nat_le (x y : nat) : MitautoDec (le x y) := MitautoDecide leP.
#[export] Instance itp_dec_nat_lt (x y : nat) : MitautoDec (lt x y) := MitautoDecide ltP.

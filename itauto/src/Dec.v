(* Decidable atoms through a class (itauto, ReifClasses.v, the classes
   DecP0 .. DecP2).  An atom P with an instance [ItpDec P] is decided by
   the boolean [itp_decide P]; the reader (dec.elpi, used by Tactic.v)
   adds, for each such atom met in the goal, the fact [(P -> itp_decide
   P) /\ (itp_decide P -> P)] as a premise of the goal, so that the
   solver, which sees [is_true b] as a decidable atom, may reason
   classically on P (case split, the introduction rule with a decidable
   goal).  The solver is unchanged; the facts are proved here. *)

From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* The proposition P is decided by the boolean [itp_decide P]. *)
Class ItpDec (P : Prop) := ItpDecide { itp_decide : bool; itp_decideP : reflect P itp_decide }.
Arguments itp_decide P {_}.

(* A decidable atom holds iff its boolean holds. *)
Lemma itp_dec P (D : ItpDec P) : (P -> itp_decide P) /\ (itp_decide P -> P).
Proof. by case: D => b /= /rwP. Qed.

(* Equality on an eqType is decided by [==]. *)
#[export] Instance itp_dec_eq (T : eqType) (x y : T) : ItpDec (x = y) := ItpDecide eqP.

(* Comparisons on nat. *)
#[export] Instance itp_dec_nat_le (x y : nat) : ItpDec (le x y) := ItpDecide leP.
#[export] Instance itp_dec_nat_lt (x y : nat) : ItpDec (lt x y) := ItpDecide ltP.

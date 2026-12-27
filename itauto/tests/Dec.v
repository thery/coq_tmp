(* Decidable atoms through the class [MitautoDec] (src/Dec.v): an atom with
   an instance may be reasoned on classically by the solver. *)
From mathcomp Require Import boot.
From Stdlib Require Import ZArith Lia.
From ItautoMC Require Import Tactic DecZ.

Open Scope Z_scope.

(* Excluded middle on a comparison of integers: not provable without
   the instance (the atom would not be decidable, and lia does not see
   p). *)
Lemma em_Z_le (p : Prop) (x y : Z) : (x <= y -> p) -> (~ x <= y -> p) -> p.
Proof. mitauto lia. Qed.

(* The same on an equality of an eqType (nat). *)
Lemma em_nat_eq (p : Prop) (x y : nat) : (x = y -> p) -> (x <> y -> p) -> p.
Proof. mitauto. Qed.

(* itauto's test-suite, arith.v l2 (stated after declaring Z.ge, Z.le and
   equality on Z decidable). *)
Lemma l2 (x : Z) : x >= 0 -> x <= 0 -> x <> 0 -> False.
Proof. mitauto lia. Qed.

(* A decidable goal is proved by contradiction. *)
Lemma dneg (x y : Z) : ~ ~ (x < y) -> x < y.
Proof. mitauto. Qed.

(* A decidable atom met only under [<->] gets its fact: the facts are
   taken from the atoms of the reader's table, through every connective
   the reader reads. *)
Lemma em_iff (p : Prop) (x y : Z) : (x <= y <-> p) -> p \/ ~ p.
Proof. mitauto. Qed.

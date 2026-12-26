(* Decidable atoms on Z (Dec.v): equality and the comparisons, each
   decided by the boolean comparison of ZArith. *)

From mathcomp Require Import boot.
From Stdlib Require Import ZArith.
From ItautoMC Require Import Dec.

(* Equality on Z. *)
#[export] Instance itp_dec_Z_eq (x y : Z) : ItpDec (x = y) := ItpDecide (Z.eqb_spec x y).

(* [x <= y] and [x < y]. *)
#[export] Instance itp_dec_Z_le (x y : Z) : ItpDec (Z.le x y) := ItpDecide (Z.leb_spec0 x y).
#[export] Instance itp_dec_Z_lt (x y : Z) : ItpDec (Z.lt x y) := ItpDecide (Z.ltb_spec0 x y).

(* [x >= y] is decided by [y <=? x]. *)
Lemma Z_ge_spec (x y : Z) : reflect (Z.ge x y) (Z.leb y x).
Proof. by apply: (iffP (Z.leb_spec0 y x)); rewrite Z.ge_le_iff. Qed.
#[export] Instance itp_dec_Z_ge (x y : Z) : ItpDec (Z.ge x y) := ItpDecide (Z_ge_spec x y).

(* [x > y] is decided by [y <? x]. *)
Lemma Z_gt_spec (x y : Z) : reflect (Z.gt x y) (Z.ltb y x).
Proof. by apply: (iffP (Z.ltb_spec0 y x)); rewrite Z.gt_lt_iff. Qed.
#[export] Instance itp_dec_Z_gt (x y : Z) : ItpDec (Z.gt x y) := ItpDecide (Z_gt_spec x y).

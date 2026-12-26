(* Decidable atoms on Z (Dec.v): equality and the comparisons, each
   decided by the boolean comparison of ZArith. *)

From mathcomp Require Import boot.
From Stdlib Require Import ZArith.
From ItautoMC Require Import Dec.

(* Equality on Z. *)
#[export] Instance itp_dec_Z_eq (x y : Z) : MitautoDec (x = y) := MitautoDecide (Z.eqb_spec x y).

(* [x <= y] and [x < y]. *)
#[export] Instance itp_dec_Z_le (x y : Z) : MitautoDec (Z.le x y) := MitautoDecide (Z.leb_spec0 x y).
#[export] Instance itp_dec_Z_lt (x y : Z) : MitautoDec (Z.lt x y) := MitautoDecide (Z.ltb_spec0 x y).

(* [x >= y] is decided by [y <=? x]. *)
Lemma itp_Z_geP (x y : Z) : reflect (Z.ge x y) (Z.leb y x).
Proof. by apply: (iffP (Z.leb_spec0 y x)); rewrite Z.ge_le_iff. Qed.
#[export] Instance itp_dec_Z_ge (x y : Z) : MitautoDec (Z.ge x y) := MitautoDecide (itp_Z_geP x y).

(* [x > y] is decided by [y <? x]. *)
Lemma itp_Z_gtP (x y : Z) : reflect (Z.gt x y) (Z.ltb y x).
Proof. by apply: (iffP (Z.ltb_spec0 y x)); rewrite Z.gt_lt_iff. Qed.
#[export] Instance itp_dec_Z_gt (x y : Z) : MitautoDec (Z.gt x y) := MitautoDecide (itp_Z_gtP x y).

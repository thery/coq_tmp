(* Regression tests for the fixes made after the boot scan
   (bench/boostfix/BOOSTFIX.md). *)
From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.

(* An atom unfolded to a connective, through a beta-redex ({on ..}). *)
Lemma t_in_on1S : ltac:(let t := type of @in_on1S in exact t).
Proof. meson []. Qed.

(* The heads shared by two statements are first kept folded. *)
Lemma t_pblock_inj : ltac:(let t := type of @finset.pblock_inj in exact t).
Proof. meson [@can_in_inj; @finset.pblockK]. Qed.

Lemma t_sub_pnat_coprime : ltac:(let t := type of @prime.sub_pnat_coprime in exact t).
Proof. meson [@prime.sub_in_pnat; @in1W; @prime.pnat_coprime]. Qed.

(* A goal b1 = b2 between booleans, read as b1 <-> b2. *)
Goal forall a b : bool, a && b = b && a.
Proof. meson []. Qed.

(* A view in the context (in Set). *)
Goal forall (T : eqType) (x y : T), reflect (x = y) (x == y) -> (x = y <-> x == y).
Proof. meson []. Qed.

(* Given lemmas whose atoms are all variables are dropped. *)
Goal forall (T : eqType) (x y : T), x == y -> y == x.
Proof. meson [@eqP; @contraNN; @isT]. Qed.

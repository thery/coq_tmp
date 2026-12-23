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

(* Equality by Brand's modification method (second search). *)
Lemma t_canLR_in : ltac:(let t := type of @canLR_in in exact t).
Proof. meson []. Qed.

Lemma t_inj (T1 T2 : Type) (f : T1 -> T2) (g : T2 -> T1) (P : T1 -> Prop) x1 x2 :
  (forall x, P x -> g (f x) = x) -> P x1 -> P x2 -> f x1 = f x2 -> x1 = x2.
Proof. meson []. Qed.

(* The tag [time N]: the searches stop after N seconds (Rocq's [timeout]
   may be lost inside Rocq's unification, bench/BOOSTFIX.md). *)
Lemma t_time (P : nat -> Prop) (a : nat) : P a -> P a.
Proof. meson time 5 []. Qed.
Goal forall (P Q : nat -> Prop) (a : nat), P a -> Q a.
Proof. intros P Q a H. Fail meson time 1 [H]. Abort.

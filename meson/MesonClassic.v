(* The classical checker of [meson]: [MesonCore.meson_sound_dec] with
   every atom decided by the axiom of excluded middle.  Kept apart so that
   the intuitionistic tactic [imeson] does not load [Classical_Prop]. *)

From mathcomp Require Import ssreflect.
From Stdlib Require Import Classical_Prop.
From Meson Require Import MesonCore.

(* A checked certificate proves the formula, with the axiom [classic]. *)
Theorem meson_sound env benv f k ts : mcheck f k ts = true -> fsem env benv f.
Proof. by apply: meson_sound_dec => i; apply: classic. Qed.

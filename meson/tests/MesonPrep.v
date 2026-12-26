(* meson [..] with the preprocessor (prep/, MESON-PREP.md): goals that
   meson does not prove on the problem as given (tag noprep) and proves
   with one of the slices of the preprocessor. *)
From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Meson Require Import MesonFO.

(* A helper fact of the booleans: [x = y <-> x == y] at nat (eqP). *)
Lemma prep_eq_sym (x y : nat) : x == y -> y == x.
Proof. Fail meson noprep []. meson []. Qed.
Print Assumptions prep_eq_sym.

(* The equation of a definition: [rot n s = drop n s ++ take n s]. *)
Lemma prep_rot0 (T : Type) (s : seq T) : rot 0 s = s.
Proof. Fail meson noprep [@drop0; @take0; @cats0]. meson [@drop0; @take0; @cats0]. Qed.
Print Assumptions prep_rot0.

(* The equations of a fixpoint ([has a (x :: s) = a x || has a s]), the
   helper fact of [||] and the explicit application of [a]. *)
Lemma prep_has_cons (T : Type) (a : pred T) (x : T) (s : seq T) : a x -> has a (x :: s).
Proof. Fail meson noprep []. meson []. Qed.
Print Assumptions prep_has_cons.

(* When the preprocessor is called (tag [prep M], default [last]): with
   [never] as with [noprep]; [early] (an early attempt) under [last] is
   [never]; [fallback] and [first] call it.  A wrong mode is an error. *)
Lemma prep_modes (x y : nat) : x == y -> y == x.
Proof.
Fail meson prep never [].
Fail meson early [].
Fail meson prep wrong [].
meson prep first [].
Qed.

Lemma prep_modes2 (x y : nat) : x == y -> y == x.
Proof. meson early prep fallback []. Qed.

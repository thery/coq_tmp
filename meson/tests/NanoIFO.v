(* The tactic nanoi on first-order goals: the proof term is rebuilt from
   nanoi's certificate (nanocheck/nanoi-rebuild.elpi), no axiom. *)
From Meson Require Import MesonNanoI.

Section FO.
Variable T : Type.
Variable t0 : T.
Variables (f g : T -> Prop) (s : T -> T -> Prop) (p : Prop) (h : T -> T).

Lemma f01 : (forall x, f x) -> exists x, f x. Proof. nanoi. Qed.
Lemma f02 : (exists x, forall y, s x y) -> forall y, exists x, s x y. Proof. nanoi. Qed.

(* A function symbol. *)
Lemma fun1 : (forall x, f x -> f (h x)) -> f t0 -> f (h (h t0)). Proof. nanoi. Qed.

(* Facts given to the tactic. *)
Lemma facts (H1 : forall x, f x -> g x) (H2 : forall x, g x -> s x x) :
  forall x, f x -> exists y, s x y.
Proof. nanoi [H1; H2]. Qed.

(* Not intuitionistically valid (the drinker): nanoi fails. *)
Lemma drinker : exists x, f x -> forall y, f y.
Proof. Fail nanoi. Abort.

End FO.

Print Assumptions f02.
Print Assumptions facts.

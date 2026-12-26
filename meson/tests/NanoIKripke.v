(* The tactic nanoi_kripke (MesonNanoIKripke.v): nanoi's first-order
   certificates checked by the Kripke checker ficheck; axiom: classic.
   The first-order problems of nano/problems-i.elpi (as in
   tests/NanoIProblems.v): f01-f10 proved, d01-d07 (not intuitionistically
   valid) refused with nanoi's error "no proof found". *)
From mathcomp Require Import ssreflect.
From Meson Require Import MesonNanoIKripke.

Section Problems.

Variable T : Type.
Variable t0 : T.

Lemma f01 (f : T -> Prop) :
  ((forall x0 : T, (f x0)) -> (exists x0 : T, (f x0))).
Proof. nanoi_kripke. Qed.

Lemma f02 (s : T -> T -> Prop) :
  ((exists x0 : T, (forall x1 : T, (s x0 x1))) -> (forall x0 : T, (exists x1 : T, (s x1 x0)))).
Proof. nanoi_kripke. Qed.

Lemma f03 (f : T -> Prop) (g : T -> Prop) :
  ((forall x0 : T, ((f x0) /\ (g x0))) <-> ((forall x0 : T, (f x0)) /\ (forall x0 : T, (g x0)))).
Proof. nanoi_kripke. Qed.

Lemma f04 (f : T -> Prop) (g : T -> Prop) :
  ((exists x0 : T, ((f x0) \/ (g x0))) <-> ((exists x0 : T, (f x0)) \/ (exists x0 : T, (g x0)))).
Proof. nanoi_kripke. Qed.

Lemma f05 (f : T -> Prop) :
  (~ (exists x0 : T, (f x0)) <-> (forall x0 : T, ~ (f x0))).
Proof. nanoi_kripke. Qed.

Lemma f06 (f : T -> Prop) :
  ((exists x0 : T, ~ (f x0)) -> ~ (forall x0 : T, (f x0))).
Proof. nanoi_kripke. Qed.

Lemma f07 (p : Prop) (f : T -> Prop) :
  ((p \/ (forall x0 : T, (f x0))) -> (forall x0 : T, (p \/ (f x0)))).
Proof. nanoi_kripke. Qed.

Lemma f08 (p : Prop) (f : T -> Prop) :
  ((forall x0 : T, (p -> (f x0))) -> (p -> (forall x0 : T, (f x0)))).
Proof. nanoi_kripke. Qed.

Lemma f09 (f : T -> Prop) :
  ~ ~ (forall x0 : T, ~ ~ ((f x0) \/ ~ (f x0))).
Proof. nanoi_kripke. Qed.

Lemma f10 (s : T -> T -> Prop) :
  ((forall x0 : T, (s x0 x0)) -> (forall x0 : T, (exists x1 : T, (s x0 x1)))).
Proof. nanoi_kripke. Qed.

Lemma d01 (f : T -> Prop) :
  (~ (forall x0 : T, (f x0)) -> (exists x0 : T, ~ (f x0))).
Proof. Fail nanoi_kripke. Abort.

Lemma d02 (f : T -> Prop) :
  (exists x0 : T, ((f x0) -> (forall x1 : T, (f x1)))).
Proof. Fail nanoi_kripke. Abort.

Lemma d03 (p : Prop) (f : T -> Prop) :
  ((forall x0 : T, (p \/ (f x0))) -> (p \/ (forall x0 : T, (f x0)))).
Proof. Fail nanoi_kripke. Abort.

Lemma d04 (f : T -> Prop) :
  ~ ~ (forall x0 : T, ((f x0) \/ ~ (f x0))).
Proof. Fail nanoi_kripke. Abort.

Lemma d05 (f : T -> Prop) :
  ((forall x0 : T, ~ ~ (f x0)) -> ~ ~ (forall x0 : T, (f x0))).
Proof. Fail nanoi_kripke. Abort.

Lemma d06 (p : Prop) (f : T -> Prop) :
  ((p -> (exists x0 : T, (f x0))) -> (exists x0 : T, (p -> (f x0)))).
Proof. Fail nanoi_kripke. Abort.

Lemma d07 (s : T -> T -> Prop) :
  ((forall x0 : T, (exists x1 : T, (s x0 x1))) -> (exists x0 : T, (forall x1 : T, (s x1 x0)))).
Proof. Fail nanoi_kripke. Abort.

(* Facts given to the tactic, a function symbol, a propositional goal. *)
Variables (f g : T -> Prop) (h : T -> T).

Lemma facts (H1 : forall x, f x -> g x) (H2 : forall x, g x -> f (h x)) :
  forall x, f x -> f (h x).
Proof. nanoi_kripke [H1; H2]. Qed.

Lemma prop (p q : Prop) : (p -> q) -> ~ q -> ~ p.
Proof. nanoi_kripke. Qed.

(* Shared terms (FO-CHECK.md, "Shared ground terms"): the witness of
   [exists y, P y (s^k z)] is x_k with x_{k+1} = m x_k x_k, k distinct
   subterms but 2^k nodes as a tree; the certificate's table keeps one
   entry per subterm.  Here k = 12. *)
Variables (P : T -> T -> Prop) (m : T -> T -> T) (s : T -> T) (c z : T).

Lemma shared :
  P c z -> (forall x n, P x n -> P (m x x) (s n)) ->
  exists y, P y (s (s (s (s (s (s (s (s (s (s (s (s z)))))))))))).
Proof. nanoi_kripke. Qed.

End Problems.

Print Assumptions f01.
Print Assumptions f02.
Print Assumptions f03.
Print Assumptions f04.
Print Assumptions f05.
Print Assumptions f06.
Print Assumptions f07.
Print Assumptions f08.
Print Assumptions f09.
Print Assumptions f10.
Print Assumptions facts.
Print Assumptions prop.
Print Assumptions shared.

(* The predicate of an existential written as an application ([@ex T (P a)],
   not [fun x => P a x]): its body is read flattened (coq.mk-app), as the
   atoms of the goal; before, these goals were not proved. *)
Section ExApp.
Variable T : Type.
Variable a : T.
Variable P : T -> T -> Prop.
Variable f : T -> T.
Lemma ex_app1 : P a a -> @ex T (P a).
Proof. nanoi_kripke. Qed.
Lemma ex_app2 : (forall x, P x (f x)) -> @ex T (P a).
Proof. nanoi_kripke. Qed.
Lemma ex_app3 : (forall x, P a x -> False) -> ~ @ex T (P a).
Proof. nanoi_kripke. Qed.
End ExApp.

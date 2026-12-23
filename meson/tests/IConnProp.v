(* Phase B2-A of SOUNDNESS-PLAN.md: can the argument of MesonIConn.v be
   run with Prop-valued forcing (Rocq's own semantics) instead of a
   finite Kripke model?

   Reading: a world is a Prop [w] (the hypotheses assumed so far), the
   world of a prefix constant at [(G ⇒ H)⁰] is [w /\ G]; a node [G] with
   polarity 1 is realised at [w] when [w -> G], with polarity 0 when
   [(w -> G) -> R], where [R] is the answer of the refutation (the goal,
   in the end).  Since the invariant only concludes [R], excluded middle
   "relative to R" is available.

   The steps below are the cases of [realised_child] and of the
   connection rule.  All go through except the disjunction with
   polarity 1 at a world that is not the actual context: that step is
   exactly Dummett's law, which no certificate proves. *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq fintype.
From Meson Require Import MesonCore MesonNC MesonIConn.
From Meson Require Import IConn.

Section Steps.

Variables (w w' G H R : Prop).

(* Excluded middle relative to the answer [R]. *)
Lemma em_R X : ((X \/ (X -> R)) -> R) -> R.
Proof. by move=> k; apply: (k); right=> x; apply: k; left. Qed.

(* (G ⇒ H)⁰: the generic world [w /\ G] realises both children. *)
Lemma imp0_step : ((w -> G -> H) -> R) -> (w /\ G -> G) /\ ((w /\ G -> H) -> R).
Proof. by move=> k; split=> [[]//|h]; apply: k => x g; apply: h. Qed.

(* (G ∧ H)⁰: a realised child, by [em_R]. *)
Lemma and0_step : ((w -> G /\ H) -> R) ->
  ((((w -> G) -> R) \/ ((w -> H) -> R)) -> R) -> R.
Proof.
move=> kGH k; apply: (@em_R (w -> G)) => -[g|]; last by move=> ng; apply: k; left.
by apply: k; right=> h; apply: kGH => x; split; [apply: g|apply: h].
Qed.

(* (G ⇒ H)¹ read at a world [w'] above [w]: a realised child, by [em_R]. *)
Lemma imp1_step : (w -> G -> H) -> (w' -> w) ->
  ((((w' -> G) -> R) \/ (w' -> H)) -> R) -> R.
Proof.
move=> hGH le k; apply: (@em_R (w' -> G)) => -[g|ng]; last by apply: k; left.
by apply: k; right=> x; apply: hGH (le x) (g x).
Qed.

(* (G ∨ H)¹ at the actual context [True]: a realised child, by case. *)
Lemma or1_root : (True -> G \/ H) -> (((True -> G) \/ (True -> H)) -> R) -> R.
Proof. by move=> /(_ I) [g|h] k; apply: k; [left|right]. Qed.

(* A connection: [A¹] and [A⁰] realised at the same world give [R]. *)
Lemma conn_step : (w -> G) -> ((w -> G) -> R) -> R.
Proof. by move=> g k; apply: k. Qed.

End Steps.

(* The (G ∨ H)¹ step at any world. *)
Definition or1_step := forall w X Y R : Prop,
  (w -> X \/ Y) -> (((w -> X) \/ (w -> Y)) -> R) -> R.

(* The (G ∨ H)¹ step is equivalent to Dummett's law. *)
Lemma or1_step_dummett : or1_step <-> forall A B : Prop, (A -> B) \/ (B -> A).
Proof.
split=> [step A B|lc w X Y R hXY k].
  apply: (step (A \/ B) B A) => [[a|b]|[hB|hA]]; [by right|by left| |].
    by left=> a; apply: hB; left.
  by right=> b; apply: hA; right.
case: (lc X Y) => [XY|YX]; apply: k.
  by right=> x; case: (hXY x) => [/XY|].
by left=> x; case: (hXY x) => [|/YX].
Qed.

(* The ⊥¹ step at any world is inconsistent: a Prop world may explode. *)
Lemma bot1_step_false : (forall w R : Prop, (w -> False) -> R) -> False.
Proof. by move=> step; apply: (step False False). Qed.

(* Dummett's law is not intuitionistic: the three-world model (a root
   below two incomparable worlds, [A] forced at one, [B] at the other)
   refutes it, so no certificate of it is accepted. *)
Lemma dummett_rejected t : ~~ icheck (FOr (FImp A B) (FImp B A)) t.
Proof.
apply/negP => /icheck_sound H.
pose le (a b : option bool) := (a == None) || (a == b).
have Hr : reflexive le by move=> a; rewrite /le eqxx orbT.
have Ht : transitive le by move=> [[]|] [[]|] [[]|].
pose val k (a : option bool) := if k == 0 then a == Some false else a == Some true.
have Hm : forall k a b, le a b -> val k a -> val k b.
  by move=> k [[]|] [[]|]; rewrite /le /val; case: (k == 0).
have := H _ le val Hr Ht Hm None; rewrite /= => /orP[] /forallP.
  by move=> /(_ (Some false)).
by move=> /(_ (Some true)).
Qed.

(* The smallest instance: [(A ∨ B) ⇒ (B ∨ A)].  Both certificates below
   are accepted; in both, the step at the hypothesis [(A ∨ B)¹] is read
   in the world [A ∨ B] of the root implication, not in the actual
   context, so it is the [or1_step] above. *)

(* Disjunction of the hypothesis first ([IBeta] on [(A ∨ B)¹]). *)
Example or_comm_hyp_first :
  icheck (FImp (FOr A B) (FOr B A))
    (IAlpha false (IBeta [::]
       (IConn [:: [:: true; true]] [:: true; true] [::] IDone)
       (IConn [:: [:: true; false]] [:: true; false] [::] IDone))).
Proof. by []. Qed.

(* Goal [B⁰] first, extension into [(A ∨ B)¹], then [A¹] closed. *)
Example or_comm_goal_first :
  icheck (FImp (FOr A B) (FOr B A))
    (IAlpha true (IAlpha false
       (IConn [::] [:: false; true] [:: ([:: false; true], [:: [:: true; false]])]
          (INext (IConn [:: [:: true; true]] [:: true; true] [::] IDone) IDone)))).
Proof. by []. Qed.

Print Assumptions or1_step_dummett.
Print Assumptions dummett_rejected.

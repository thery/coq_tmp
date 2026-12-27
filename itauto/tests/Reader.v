From mathcomp Require Import boot.
From ItautoMC Require Import Tactic.

(* [<->] is read as two implications (bench/gap: trans, idebruijn, iequiv). *)
Lemma iff_sym (p q : Prop) : (p <-> q) -> (q <-> p).
Proof. mitauto. Qed.

Lemma iff_trans (p q r : Prop) : (p <-> q) -> (q <-> r) -> (p <-> r).
Proof. mitauto. Qed.

(* de Bruijn's formula on 3 atoms (ILTP SYJ201+1), with [<->]. *)
Lemma debruijn1 (p q r : Prop) :
  ((p <-> q) -> p /\ q /\ r) -> ((q <-> r) -> p /\ q /\ r) ->
  ((r <-> p) -> p /\ q /\ r) -> p /\ q /\ r.
Proof. mitauto. Qed.

(* (q1 <-> q2) <-> q3 against q3 <-> (q2 <-> q1) (ILTP SYJ206+1). *)
Lemma equiv3 (p q r : Prop) : ((p <-> q) <-> r) <-> (r <-> (q <-> p)).
Proof. mitauto. Qed.

Lemma not_or (p q : Prop) : ~ (p \/ q) <-> ~ p /\ ~ q.
Proof. mitauto. Qed.

(* A conclusion [~ A] gives the premise A and the goal False, so the
   search may reason by cases: the double-negation shift on 3 pairs. *)
Lemma dns3 (a1 a2 a3 b1 b2 b3 : Prop) :
  (a1 -> ~ ~ b1) /\ (a2 -> ~ ~ b2) /\ (a3 -> ~ ~ b3) ->
  ~ ~ ((a1 -> b1) /\ (a2 -> b2) /\ (a3 -> b3)).
Proof. mitauto. Qed.

Lemma nn_em (p : Prop) : ~ ~ (p \/ ~ p).
Proof. mitauto. Qed.

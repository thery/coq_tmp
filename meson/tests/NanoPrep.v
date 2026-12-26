(* Tests of the whole preprocessor (prep/elpi/mono.elpi, then prep/elpi/types.elpi):
   a polymorphic fact is used at two element types in one goal, so that
   its two instances are over two sorts, read in their sum.  nanoi needs
   both steps (each branch alone fails); nano read several sorts before
   prep/elpi/types.elpi, so it needs only prep/elpi/mono.elpi here. *)
From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Meson Require Import MesonFCheck MesonNano MesonNanoI.

Lemma revK' (A : Type) (l : seq A) : rev (rev l) = l.
Proof. exact: revK. Qed.

(* revK' at [seq nat] and at [seq bool], by nano. *)
Lemma prep_revK_two (s : seq nat) (t : seq bool) :
  rev (rev s) = s /\ rev (rev t) = t.
Proof. nano [revK']. Qed.

(* The same goal, by nanoi. *)
Lemma prep_revK_two_i (s : seq nat) (t : seq bool) :
  rev (rev s) = s /\ rev (rev t) = t.
Proof. nanoi [revK']. Qed.

(* A Horn fact with a type parameter, at [nat] and at [bool], by nanoi. *)
Section Horn.
Variable R : forall T : Type, seq T -> Prop.
Hypothesis hR : forall (T : Type) (s : seq T), R T s -> R T (rev s).

Lemma prep_horn_two_i (s : seq nat) (t : seq bool) :
  R nat s -> R bool t -> R nat (rev s) /\ R bool (rev t).
Proof. nanoi [hR]. Qed.

Lemma prep_horn_two (s : seq nat) (t : seq bool) :
  R nat s -> R bool t -> R nat (rev s) /\ R bool (rev t).
Proof. nano [hR]. Qed.
End Horn.

(* The hypotheses of the context are facts of the problem (prep-ctx-facts,
   prep/elpi/ho.elpi): [Up], the premise of [next_rot], is not given. *)
From mathcomp Require Import path.
Lemma prep_ctx_next (n0 : nat) (T : eqType) (p : seq T) (Up : uniq p) :
  next (rot n0 p) =1 next p.
Proof. nano [next_rot]. Qed.

Lemma prep_ctx_next_i (n0 : nat) (T : eqType) (p : seq T) (Up : uniq p) :
  next (rot n0 p) =1 next p.
Proof. nanoi [next_rot]. Qed.

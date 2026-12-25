(* Examples of [rw_meson [lemmas]] (MesonFO.v): rewriting with the given
   equations, then meson. *)
From Meson Require Import MesonFO.
From mathcomp Require Import all_boot.

(* addn0 and muln1 rewrite; addnC is permutative, used by meson only. *)
Lemma rw1 (m n : nat) : m + 0 + n * 1 = n + m.
Proof. rw_meson [addn0; muln1; addnC]. Qed.

Lemma rw2 (s : seq nat) x : x \in rev (rev s) -> x \in s.
Proof. rw_meson [@revK]. Qed.

(* A conditional equation: the side goal 0 < n is proved by meson. *)
Lemma rw3 (m n : nat) : 0 < n -> m * n %/ n = m.
Proof. rw_meson [@mulnK]. Qed.

(* Associativity and commutativity: meson after the rewriting, or on the
   goal as it was if this fails. *)
Lemma rw4 : ltac:(let t := type of @ssrnat.addnCAC in exact t).
Proof. rw_meson [@addnA; @addnAC; @addnC]. Qed.

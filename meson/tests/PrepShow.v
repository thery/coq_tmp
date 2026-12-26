(* The hooks of the preprocessor (prep/README.md, "Hooks and profiles"):
   [Prep Show] prints the problem after each step, and a profile written
   in the file (a table of one helper fact for a toy library) is used by
   nano. *)
From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Meson Require Import MesonFCheck MesonNano.

Elpi Accumulate nano lp:{{ :before "nano-budget" nano-budget 20000 :- !. }}.

(* The problem after each step: [==] brings its helper facts, eqP at nat
   and the extensionality of the booleans (step facts, origin helper);
   the fact with a type parameter gets its instance at [nat] (step mono). *)
Section Show.
Prep Show.

Lemma show_eqP (x y : nat) : x == y -> y = x.
Proof. nano. Qed.

Lemma show_mono (s : seq nat) : rev (rev s) = s.
Proof. nano [@revK]. Qed.
End Show.

(* A toy library: the boolean test [small n] and the proposition [Small n]
   (an inductive), related by a lemma that a profile written here gives as
   a helper fact when [small] is in the problem.  Without it, nano knows
   only the equation [small n = (n < 3)], and fails. *)
Definition small (n : nat) : bool := n < 3.
Inductive Small (n : nat) : Prop := small_intro of n < 3.
Lemma small_helper (n : nat) : Small n <-> is_true (small n).
Proof. by split=> [[]|/small_intro]. Qed.

Lemma toy_no_profile (n : nat) : Small n -> small n.
Proof. Fail nano. Abort.

Elpi Accumulate prep.hooks lp:{{
  prep-helper {{ small }} {{ small_helper }}.
}}.

Lemma toy_profile (n : nat) : Small n -> small n.
Proof. nano. Qed.

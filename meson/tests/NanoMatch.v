(* Tests of the instances found by Rocq's unification (prep/elpi/ho.elpi,
   part 6, the step match): facts whose terms match those of the goal only
   up to conversion or canonical structures, as ssreflect's [exact] and
   [rewrite] find them.  Without this step nano fails on each of them
   (tests/eval/FAILURES.md, causes A and B). *)
From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From mathcomp Require Import choice fintype bigop.
From Meson Require Import MesonFCheck MesonNano MesonNanoIKripke.

Elpi Accumulate nano lp:{{ :before "nano-budget" nano-budget 20000 :- !. }}.
Elpi Accumulate nanoi_kripke lp:{{ :before "rb-budget" rb-budget 20000 :- !. }}.

(* exact: [filter predT s = s] at [s := Finite.enum T]; the goal's [enum T]
   unfolds to a filter over [mem T], convertible to [predT]. *)
Lemma match_enumT (T : finType) : enum T = Finite.enum T.
Proof. nano [(@filter_predT (Finite.sort T))]. Qed.

(* rewrite: [cardE] at [A := pred1 x] (the goal reads [pred1 x] through
   another [mem] instance), then [enum1] at the term of that instance. *)
Lemma match_card1 (T : finType) (x : T) : #|pred1 x| = 1.
Proof. nano [(@cardE T); (@enum1 T)]. Qed.

(* exact, through the canonical structures: the semigroup law of [add]. *)
Lemma match_addmA (R : Type) (idm : R) (mul : R -> R -> R)
    (add : Monoid.AddLaw.type idm mul) : associative add.
Proof. nano [(@SemiGroup.Theory.mulmA R)]. Qed.

(* A value parameter ([idm]) that only unification finds: the fact has no
   instance from the monomorphisation and is replaced by the one found
   here. *)
Lemma match_add0m (R : Type) (idm : R) (mul : R -> R -> R)
    (add : Monoid.AddLaw.type idm mul) : left_id idm add.
Proof. nano [(@Monoid.Theory.mul1m R)]. Qed.

(* The same step for nanoi_kripke. *)
Lemma match_enumT_kripke (T : finType) : enum T = Finite.enum T.
Proof. nanoi_kripke [(@filter_predT (Finite.sort T))]. Qed.

Print Assumptions match_enumT.
Print Assumptions match_add0m.

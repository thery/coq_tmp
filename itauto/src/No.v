(* Theory combination for [mitauto]: [mitauto_no t1 with t2] is a theory that
   proves a leaf clause by t1 or t2, exchanging equalities between the
   terms they share (no.elpi; itauto's Nelson-Oppen glue, no.ml), and
   [mitauto_smt] is [mitauto] with lia and congruence combined (itauto's [smt]).
   Nothing here is trusted: every equality and the clause itself are
   proved by t1 or t2. *)

From elpi Require Import elpi.
From Stdlib Require Import ZArith Lia.
From ItautoMC Require Import Tactic.
From ItautoMC Extra Dependency "util.elpi" as util_elpi.
From ItautoMC Extra Dependency "no.elpi" as no_elpi.

Elpi Tactic mitauto_no.
Elpi Accumulate File util_elpi.
Elpi Accumulate File no_elpi.

(* [mitauto_no t1 with t2]: the goal by t1 or t2, with the equalities between
   shared terms that they prove (premises introduced first). *)
Tactic Notation "mitauto_no" tactic3(t1) "with" tactic3(t2) :=
  elpi mitauto_no ltac_tactic:(intros; t1) ltac_tactic:(intros; t2).

(* [mitauto_smt]: the solver, with lia and congruence combined at the leaves. *)
Tactic Notation "mitauto_smt" := mitauto (mitauto_no lia with congruence).

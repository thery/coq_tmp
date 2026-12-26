(* The Rocq side of the core of the preprocessor (prep/): the explicit
   application, the database of the hooks prep.hooks and the command
   [Prep Show].  No axiom.  The helper facts of a library come from a
   profile (prep/profiles/PrepMathcomp.v for mathcomp). *)
From elpi Require Import elpi.
From Prep.elpi Extra Dependency "hooks.elpi" as prep_hooks.

(* [prep_app f x] is [f x]: the explicit application (Meng and Paulson's
   hAPP), a first-order function symbol of two arguments, so that a
   variable of function type can be an argument of a symbol and be
   applied (prep/elpi/ho.elpi). *)
Definition prep_app {A B : Type} (f : A -> B) (x : A) : B := f x.

(* The problem of the preprocessor and its hooks (prep/elpi/hooks.elpi):
   the tactics that use the preprocessor accumulate this database; the
   profiles add clauses to it. *)
Elpi Db prep.hooks lp:{{ }}.
Elpi Accumulate prep.hooks File prep_hooks.

(* [Prep Show.]: until the end of the current section or module, the
   tactics that use the preprocessor print the problem after each step
   (the hook "show" of prep/elpi/hooks.elpi). *)
Elpi Command Prep.
Elpi Accumulate Db prep.hooks.
Elpi Accumulate lp:{{
main [str "Show"] :- !,
  std.forall {prep-steps} (s\
    @local! => coq.elpi.accumulate _ "prep.hooks" (clause _ _ (prep-hook s "show"))).
main _ :- coq.error "usage: Prep Show.".
}}.
Elpi Export Prep.

(* The tactic [nanoi]: nanoi's search (Otten's nanoCoP-i 2.0 in λProlog,
   nano/nanoi.elpi) on an intuitionistic Rocq goal, its certificate
   turned into a Rocq proof term.

   The goal (with the facts given to the tactic as premises) is reified
   as a first-order formula (nanocheck/nanoi-reify.elpi; quantifiers over
   one type [D] with an element [d0] in the context, symbols as in the
   tactic nano; a goal without quantifier is read over [unit]).  No
   checker by reflection: the certificate gives the instances of the γ
   nodes (the values of the term variables of each clause copy) and the
   eigenvariables of the δ nodes (Skolem terms);
   nanocheck/nanoi-rebuild.elpi then searches an intuitionistic sequent
   proof that uses only those instances and only the subformulas the
   certificate connects, and builds it as a Rocq proof term.  The kernel
   checks that term against the goal: no axiom, and no lemma of this file
   is involved.  A certificate whose proof is not rebuilt (search bound
   reached) makes the tactic fail with "the proof is not rebuilt".

   Several types (or one type without an element in the context): the
   goal is read in the sum of its types, with guards and typing axioms
   (prep/types.elpi, nanocheck/nanoi-sorts.elpi); the guarded formula,
   stated over fresh symbols, is proved as above, then instantiated with
   the symbols of the goal read in the sum, and [nanois_sound] gives the
   goal (nanocheck/nanoi-sorts-rebuild.elpi).  No axiom.

   Nothing of the Elpi side is trusted: the reification, nanoi's search
   and the rebuild only propose the proof term.

   The tactic [nanoi_kripke] (MesonNanoIKripke.v) proves the same goals
   the other way: nanoi's certificate is checked by reflection with the
   Kripke checker [ficheck] (MesonFICheck.v), axiom [classic].

   [nanoi stage "S"] runs nanoi with the settings of the stage S of
   Otten's schedule (as nanobench/benchi.elpi) and without the path
   limit 12. *)

From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Meson Require Import MesonFTerm MesonPrep.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* Several types (sorts): the meaning in the sum of the sorts of the
   guarded formula [relf base g] (MesonPrep.v) gives the many-sorted
   meaning of [g]; [relf_holds], no axiom.  The tactic proves the guarded
   formula by the rebuilt proof term (nanocheck/nanoi-sorts-rebuild.elpi). *)
Theorem nanois_sound (S : nat -> Type) d0 F P0 base g :
  xholds d0 F (guardP d0 base P0) [::] (relf base g) ->
  @sholds S d0 F (guardP d0 base P0) [::] g.
Proof. by move=> H; apply/(relf_holds d0 F (guardP_spec d0 base P0)). Qed.

(* ------------------------------------------------------------------ tactic *)

(* nanoi, the reification of the goal, the rebuild and the code shared by
   the tactics, one file built by make (nanoi-core.elpi, nanoi.elpi,
   nanocheck/nanoi-reify.elpi, nanocheck/nanoi-rebuild.elpi,
   nanocheck/rocq-terms.elpi, nanocheck/rocq-xform.elpi, the preprocessor). *)
From Meson.nanocheck Extra Dependency "nanoi_rocq.elpi" as nanoi_rocq.

Elpi Tactic nanoi.
Elpi Accumulate File nanoi_rocq.
Elpi Accumulate lp:{{

% The prefix of the error messages of the reification (rocq-terms.elpi).
rq-who "nanoi:".

% nanoi calls the preprocessor (prep/) here: the facts with type
% parameters replaced by their instances (prep/mono.elpi), and, for
% several types, ts-sorted-goal and ts-nanoi-fo (nanocheck/nanoi-sorts.elpi,
% nanoi-sorts-rebuild.elpi); and in the guards of the reification (rq-rf,
% rocq-terms.elpi).
solve (goal Ctx _ Ty _ Args0 as G) GL :-
  rb-stage Args0 Args Sets, std.map Args (a\ h\ a = trm h) Hs0,
  prep-mono-facts "nanoi:" Ty Hs0 Hs As,
  rq-premises As Ty Form,
  Sets => if (ts-sorted-goal Ctx Form Ds) (ts-nanoi-fo Ctx Form Ds Hs G GL)
                                          (ni-prove Ctx Form Hs G GL).

% [ni-prove Ctx Form Hs G GL]: the goal G (Form, the facts Hs as
% premises) proved by the proof term rebuilt from nanoi's certificate.
pred ni-prove goal-ctx, term, list term, goal -> list sealed-goal.
ni-prove Ctx Form Hs G GL :-
  rb-prove Ctx Form 20 P0, coq.mk-app P0 Hs P,
  refine P G GL.

}}.

(* [nanoi] and [nanoi [h1; ..; hn]] (the facts h1 .. hn). *)
Tactic Notation "nanoi" := elpi nanoi.
Tactic Notation "nanoi" "[" ne_constr_list_sep(ls, ";") "]" :=
  elpi nanoi ltac_term_list:(ls).
(* [nanoi stage "S"]: nanoi with the settings of the stage S of Otten's
   schedule (as nanobench/benchi.elpi), no path limit. *)
Tactic Notation "nanoi" "stage" string(s) := elpi nanoi ltac_string:(s).

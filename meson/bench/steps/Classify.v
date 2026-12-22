(* meson on the steps of long proofs (bench/STEPS.md): which identifiers
   of a proof script are facts that may be given to meson.

   [Elpi steps_class "id1" .. "idn"] prints [CL id] for every identifier
   that names a fact of mathcomp boot (installed) or Corelib: a constant
   whose type is a proposition, or a view (statement ending with
   [reflect _ _]), as in bench/boot/BootCov.v, without the constants of
   [Corelib.Init] and [Corelib.ssr.ssreflect] (logic and tactic plumbing). *)

From elpi Require Import elpi.
From mathcomp Require Import all_boot.

Elpi Command steps_class.
Elpi Accumulate lp:{{

pred is-lemma i:gref.
is-lemma (const C) :- coq.env.typeof (const C) T, coq.typecheck T {{ Prop }} ok.

pred is-fact i:gref.
is-fact G :- is-lemma G, !.
is-fact (const C) :- coq.env.typeof (const C) T, view-type T.

pred view-type i:term.
view-type T :- coq.reduction.lazy.whd T T1, view-whd T1.
pred view-whd i:term.
view-whd (prod N A B) :- !, @pi-decl N A x\ view-type (B x).
view-whd (app [global (indt I) | _]) :- coq.locate "reflect" (indt I).

pred plumbing i:gref.
plumbing G :- coq.gref->path G ["Corelib", "Init" | _].
plumbing G :- coq.gref->path G ["Corelib", "ssr", "ssreflect" | _].

pred class i:argument.
class (str S) :-
  coq.locate-all S L, std.mem L (loc-gref G), not (plumbing G), is-fact G, !,
  coq.say "CL" S.
class _.

main Args :- std.forall Args class.
}}.

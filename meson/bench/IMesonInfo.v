(* [Elpi imeson_info "c"] prints [LJ c N]: N is the number of nodes of the
   sequent proof (constructors of [lj]) used in the proof of the constant
   c by imeson. *)

From elpi Require Import elpi.
From Meson Require Import IMeson TermSize.

Elpi Command imeson_info.
Elpi Accumulate Db meson.nodes.
Elpi Accumulate lp:{{
main [str S] :-
  coq.locate S (const C), coq.env.const-body C (some B),
  nodes ["Ax", "BotL", "TopR", "AndL", "AndR", "OrL", "OrR", "ImpL", "ImpR", "Cut"] B N,
  coq.say "LJ" S N.
}}.

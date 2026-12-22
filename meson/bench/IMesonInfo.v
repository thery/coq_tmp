(* [Elpi imeson_info "c"] prints [LJ c N]: N is the number of nodes of the
   sequent proof (constructors of [lj]) used in the proof of the constant
   c by imeson. *)

From elpi Require Import elpi.
From Meson Require Import IMeson.

Elpi Command imeson_info.
Elpi Accumulate lp:{{
pred lj-node i:constructor.
lj-node C :- coq.gref->id (indc C) Id,
  std.mem! ["Ax", "BotL", "TopR", "AndL", "AndR", "OrL", "OrR", "ImpL", "ImpR", "Cut"] Id.

% [size T N] : N is the number of lj constructors in T.
pred size i:term, o:int.
size (global (indc C)) 1 :- lj-node C, !.
size (app L) N :- !, std.fold L 0 (t\ a\ b\ sigma M\ size t M, b is a + M) N.
size (fun _ _ B) N :- !, pi x\ size (B x) N.
size (let _ _ V B) N :- !, size V M1, (pi x\ size (B x) M2), N is M1 + M2.
size _ 0.

main [str S] :-
  coq.locate S (const C), coq.env.const-body C (some B),
  size B N, coq.say "LJ" S N.
}}.

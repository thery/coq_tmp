(* [meson_info "c"] prints [CERT c N CLAUSES M]: N is the number of nodes
   (Red and Ext) of the certificate used in the proof of the constant c,
   M the number of clauses of the goal ([cnf false false f]). *)

From elpi Require Import elpi.
From Meson Require Import Meson.

Elpi Command meson_info.
Elpi Accumulate lp:{{
% [size T N] : N is the number of Red and Ext in T.
pred size i:term, o:int.
size (global (indc C)) 1 :- coq.gref->id (indc C) Id, (Id = "Red" ; Id = "Ext"), !.
size (app L) N :- !, std.fold L 0 (t\ a\ b\ sigma M\ size t M, b is a + M) N.
size _ 0.

% [cert B F N] : meson_sound _ _ F Ts... or meson_dec _ F Ts... is in B, N is the size of Ts.
pred cert i:term, o:term, o:int.
cert (app [{{ meson_sound }}, _, _, F | Ts]) F N :- !, size (app Ts) N.
cert (app [{{ meson_dec }}, _, _, _, F | Ts]) F N :- !, size (app Ts) N.
cert (app L) F N :- std.exists L (t\ cert t F N), !.
cert (fun _ _ B) F N :- pi x\ cert (B x) F N.
cert (let _ _ B _) F N :- cert B F N.

pred int i:term, o:int.
int {{ O }} 0.
int {{ S lp:T }} N :- int T M, N is M + 1.

main [str S] :-
  coq.locate S (const C), coq.env.const-body C (some B),
  cert B F N,
  coq.reduction.vm.norm {{ seq.size (cnf false false lp:F) }} _ M, int M K,
  coq.say "CERT" S N "CLAUSES" K.
}}.

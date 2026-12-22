(* [meson_fo_info "c"] prints [FOCERT c I N CLAUSES M] for a constant c
   proved by [meson [..]]: I is the number of instances added by the
   first-order search (the arguments of the application whose head is the
   propositional proof), N the number of nodes of the propositional
   certificate, M the number of its clauses (see MesonInfo.v). *)

From elpi Require Import elpi.
From Meson Require Import Meson.

Elpi Command meson_fo_info.
Elpi Accumulate lp:{{
% [has-sound T] : meson_sound or meson_dec occurs in T.
pred has-sound i:term.
has-sound {{ meson_sound }} :- !.
has-sound {{ meson_dec }} :- !.
has-sound (app L) :- std.exists L has-sound, !.
has-sound (fun _ _ B) :- pi x\ has-sound (B x).
has-sound (let _ _ V B) :- (has-sound V ; pi x\ has-sound (B x)), !.

% [insts T I] : I instances, the arguments of [app [P | Args]] where P is
% a [fun] (or a cast, a [let] in Elpi) proving the goal with meson_sound or meson_dec.
% With universals in premises (MesonFO.v) the head is [@id F P]; with a
% Skolem case split, the first leaf is counted.
pred insts i:term, o:int.
insts (app [P | Args]) I :- (P = fun _ _ _ ; P = let _ _ _ _), has-sound P, !,
  std.length Args I.
insts (app [{{ @id }}, _, P | Args]) I :- has-sound P, !, std.length Args I.
insts (app L) I :- std.exists L (t\ insts t I), !.
insts (fun _ _ B) I :- pi x\ insts (B x) I.
insts (let _ _ _ B) I :- pi x\ insts (B x) I.

pred size i:term, o:int.
size (global (indc C)) 1 :- coq.gref->id (indc C) Id, (Id = "Red" ; Id = "Ext"), !.
size (app L) N :- !, std.fold L 0 (t\ a\ b\ sigma M\ size t M, b is a + M) N.
size _ 0.

pred cert i:term, o:term, o:int.
cert (app [{{ meson_sound }}, _, _, F | Ts]) F N :- !, size (app Ts) N.
cert (app [{{ meson_dec }}, _, _, _, F | Ts]) F N :- !, size (app Ts) N.
cert (app L) F N :- std.exists L (t\ cert t F N), !.
cert (fun _ _ B) F N :- pi x\ cert (B x) F N.
cert (let _ _ V B) F N :- (cert V F N ; pi x\ cert (B x) F N), !.

pred int i:term, o:int.
int {{ O }} 0.
int {{ S lp:T }} N :- int T M, N is M + 1.

main [str S] :-
  coq.locate S (const C), coq.env.const-body C (some B),
  (insts B I ; I = 0), !, cert B F N,
  coq.reduction.vm.norm {{ seq.size (cnf false false lp:F) }} _ M, int M K,
  coq.say "FOCERT" S I N "CLAUSES" K.
}}.

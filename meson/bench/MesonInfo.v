(* [meson_info "c"] prints [CERT c N CLAUSES M]: N is the number of nodes
   (Red and Ext) of the certificate used in the proof of the constant c,
   M the number of clauses of the goal ([cnf false false f]). *)

From elpi Require Import elpi.
From Meson Require Import Meson TermSize.

(* [cert B F N] : [meson_sound _ _ F Ts..] or [meson_dec _ _ _ F Ts..]
   occurs in B, N is the number of nodes of Ts; [clauses F K] : K is the
   number of clauses of F. *)
Elpi Db meson.cert lp:{{
pred nodes i:list string, i:term, o:int.  % meson.nodes
pred int i:term, o:int.                    % meson.db

pred cert i:term, o:term, o:int.
cert (app [{{ meson_sound }}, _, _, F | Ts]) F N :- !, nodes ["Red", "Ext"] (app Ts) N.
cert (app [{{ meson_dec }}, _, _, _, F | Ts]) F N :- !, nodes ["Red", "Ext"] (app Ts) N.
cert (app L) F N :- std.exists L (t\ cert t F N), !.
cert (fun _ _ B) F N :- pi x\ cert (B x) F N.
cert (let _ _ V B) F N :- (cert V F N ; pi x\ cert (B x) F N), !.
cert (match _ _ Bs) F N :- std.exists Bs (b\ cert b F N), !.

pred clauses i:term, o:int.
clauses F K :- coq.reduction.vm.norm {{ seq.size (cnf false false lp:F) }} _ M, int M K.
}}.

Elpi Command meson_info.
Elpi Accumulate Db meson.db.
Elpi Accumulate Db meson.nodes.
Elpi Accumulate Db meson.cert.
Elpi Accumulate lp:{{
main [str S] :-
  coq.locate S (const C), coq.env.const-body C (some B),
  cert B F N, clauses F K, coq.say "CERT" S N "CLAUSES" K.
}}.

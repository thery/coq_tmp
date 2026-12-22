(* Second pass of the coverage of mathcomp boot (bench/boot/BOOT-COVERAGE.md):
   two changes of what meson is given, made outside meson, to measure what
   the corresponding improvements of meson would gain.

   [Elpi boot_pass2 "path" "c1" .. "cn"] (path: a lemma that meson
   [c1; ..; cn] does not prove) prints [P2 line] lines, attempts as in
   bench/boot/BootCov.v:
   - [noschema]: meson [..] without the cited lemmas that are
     propositional schemas: every atom of their statement (read as meson
     reads it: /\, \/, ->, ~, <->, True, False, and &&, ||, ==>, ~~ under
     [is_true]) is a variable of the statement ([contraNN : (c -> b) ->
     ~~ b -> ~~ c], [isT], [is_true_true]). meson proves them itself
     (level 1), and their variable atoms match every atom of the problem;
     printed only when some cited lemma is a schema;
   - [idP]: when the statement ends with an equation between booleans,
     [apply/idP/idP] first (the equation read as an equivalence, as HOL
     Light reads it), then meson with the cited lemmas that are not
     schemas.
   [SCHEMA path] is printed for each cited lemma that is a schema. *)

From elpi Require Import elpi.
From mathcomp Require Import all_boot.

Elpi Command boot_pass2.
Elpi Accumulate lp:{{

% [schematic T] : every atom of T is a variable (a [pi] constant).
pred schematic i:term.
schematic {{ True }} :- !.
schematic {{ False }} :- !.
schematic {{ is_true true }} :- !.
schematic {{ is_true false }} :- !.
schematic {{ lp:A /\ lp:B }} :- !, schematic A, schematic B.
schematic {{ lp:A \/ lp:B }} :- !, schematic A, schematic B.
schematic {{ lp:A <-> lp:B }} :- !, schematic A, schematic B.
schematic {{ ~ lp:A }} :- !, schematic A.
schematic {{ is_true (lp:A && lp:B) }} :- !, schematic {{ is_true lp:A }}, schematic {{ is_true lp:B }}.
schematic {{ is_true (lp:A || lp:B) }} :- !, schematic {{ is_true lp:A }}, schematic {{ is_true lp:B }}.
schematic {{ is_true (lp:A ==> lp:B) }} :- !, schematic {{ is_true lp:A }}, schematic {{ is_true lp:B }}.
schematic {{ is_true (~~ lp:A) }} :- !, schematic {{ is_true lp:A }}.
schematic {{ is_true lp:X }} :- name X, !.
schematic (prod _ A (_\ B)) :- coq.typecheck A {{ Prop }} ok, !, schematic A, schematic B.
schematic X :- name X.

% [schema T] : after its universals, T is schematic and has an atom.
pred schema i:term.
schema (prod N A B) :- not (coq.typecheck A {{ Prop }} ok), !, @pi-decl N A x\ schema (B x).
schema T :- schematic T.

pred is-schema i:string.
is-schema C :- coq.locate C GR, coq.env.typeof GR T, schema T.

pred beq-goal i:term.
beq-goal (prod N A B) :- !, @pi-decl N A x\ beq-goal (B x).
beq-goal {{ @eq bool _ _ }}.

main [str P | Cs0] :-
  std.map Cs0 (c\ s\ c = str s) Cs,
  std.partition Cs is-schema Sch Rest,
  std.forall Sch (s\ coq.say {calc ("SCHEMA " ^ s)}),
  std.map Rest (c\ r\ r is "@" ^ c) RestA,
  L is "meson [" ^ {std.string.concat "; " RestA} ^ "]",
  Goal is "Goal ltac:(let t := type of @" ^ P ^ " in exact t). Proof.",
  (Sch = [], ! ; attempt Goal P "noschema" L),
  coq.locate P GR, coq.env.typeof GR T,
  (beq-goal T, !, attempt Goal P "idP" {calc ("intros; apply/idP/idP; " ^ L)} ; true).

pred attempt i:string, i:string, i:string, i:string.
attempt Goal P Name Tac :-
  coq.say {calc ("P2 " ^ Goal ^ " Fail (cut True; [intros _; once (time \"" ^ P ^ " " ^ Name ^ "\" (timeout 5 (solve [" ^ Tac ^ "]))) | ]; fail). Abort.")}.
}}.

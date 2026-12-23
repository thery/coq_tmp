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
   - [hypview]: when the statement has a premise [reflect P b], that
     hypothesis turned into [P <-> b] by [meson_view] first (meson reads
     the views of the lemmas it is given, not of the hypotheses: their
     type [reflect P b] is not a proposition), then meson with the cited
     lemmas that are not schemas.
   - [beqiff]: when some cited lemma (not a schema) ends with an equation
     between booleans, also that lemma read as an equivalence
     ([meson_beq_iff], below), and [apply/idP/idP] first when the goal is
     such an equation.
   [SCHEMA path] is printed for each cited lemma that is a schema. *)

From elpi Require Import elpi.
From mathcomp Require Import all_boot.

(* An equation between booleans read as an equivalence (variant beqiff). *)
Lemma meson_beq_iff {b1 b2 : bool} : b1 = b2 -> (b1 <-> b2).
Proof. by move=> ->. Qed.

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

% [view-premise T] : T has a premise [reflect P b].
pred view-premise i:term.
view-premise (prod _ (app [global (indt I) | _]) _) :- coq.locate "reflect" (indt I), !.
view-premise (prod N A B) :- @pi-decl N A x\ view-premise (B x).

% [beq-arity T N] : T is [forall x1 .. xN, b1 = b2] with booleans b1, b2
% (premises count as binders).
pred beq-arity i:term, o:int.
beq-arity (prod N A B) K :- !, @pi-decl N A x\ beq-arity (B x) K1, K is K1 + 1.
beq-arity {{ @eq bool _ _ }} 0.

% [iff-version C S] : S is the term of the lemma C read as an equivalence.
pred iff-version i:string, o:string.
iff-version C S :- coq.locate C GR, coq.env.typeof GR T, beq-arity T N,
  std.iota N Is, std.map Is (i\ s\ s is "x" ^ {std.any->string i}) Xs,
  std.string.concat " " Xs XS,
  (N = 0, !, S is "(meson_beq_iff @" ^ C ^ ")" ;
   S is "(fun " ^ XS ^ " => meson_beq_iff (@" ^ C ^ " " ^ XS ^ "))").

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
  (beq-goal T, !, attempt Goal P "idP" {calc ("intros; apply/idP/idP; " ^ L)} ; true),
  (view-premise T, !, attempt Goal P "hypview" {calc ("intros; repeat match goal with H : reflect _ _ |- _ => move/meson_view: H => H end; " ^ L)} ; true),
  std.map Rest (c\ s\ (iff-version c s, ! ; s = "")) Iffs0, std.filter Iffs0 (s\ not (s = "")) Iffs,
  (Iffs = [], ! ;
   std.append RestA Iffs All,
   LI is "meson [" ^ {std.string.concat "; " All} ^ "]",
   (beq-goal T, !, Pre = "intros; apply/idP/idP; " ; Pre = ""),
   attempt Goal P "beqiff" {calc (Pre ^ LI)}).

pred attempt i:string, i:string, i:string, i:string.
attempt Goal P Name Tac :-
  coq.say {calc ("P2 " ^ Goal ^ " Fail (cut True; [intros _; once (time \"" ^ P ^ " " ^ Name ^ "\" (timeout 5 (solve [" ^ Tac ^ "]))) | ]; fail). Abort.")}.
}}.

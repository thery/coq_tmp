(* Scan of the lemmas of mathcomp boot for propositional tautologies.

   [Elpi boot_scan "m1" ... "mn"] looks at every constant of the modules
   m1 ... mn whose type is a proposition (a lemma).  The leading binders
   whose type is not a proposition (types, values, Prop variables) are
   parameters; what is left is read as a formula with ->, /\, \/, ~, <->,
   True and False, every other subterm being an atom (the reification of
   meson).  The lemma is
   - "prop" when this formula has a connective and is a classical
     tautology (truth table);
   - "bool" otherwise, when it becomes one by also reading the boolean
     connectives under [is_true] (&&, ||, ==>, ~~, true, false).
   It prints [COUNT module scanned prop bool], one [PROP module lemma] or
   [BOOL module lemma] line per lemma found, and the line
   [BOOTV Definition boot_module_lemma := statement.] (bool_module_lemma
   for the bool ones) that makes bench/Boot.v. *)

From elpi Require Import elpi.
From mathcomp Require Import all_boot.

Elpi Command boot_scan.
Elpi Accumulate lp:{{

kind f type.
type at int -> f.
type top, bot f.
type and, or, imp f -> f -> f.

% [reify B T F A0 A] : as meson's reify; with B = top, the boolean
% connectives under is_true are read too (B = bot: not read).
pred reify i:f, i:term, o:f, i:list term, o:list term.
reify _ {{ True }} top A A :- !.
reify _ {{ False }} bot A A :- !.
reify B {{ lp:P /\ lp:Q }} (and FP FQ) A0 A :- !, reify B P FP A0 A1, reify B Q FQ A1 A.
reify B {{ lp:P \/ lp:Q }} (or FP FQ) A0 A :- !, reify B P FP A0 A1, reify B Q FQ A1 A.
reify B {{ ~ lp:P }} (imp FP bot) A0 A :- !, reify B P FP A0 A.
reify B {{ lp:P <-> lp:Q }} (and (imp FP FQ) (imp FQ FP)) A0 A :- !,
  reify B P FP A0 A1, reify B Q FQ A1 A.
reify top {{ is_true true }} top A A :- !.
reify top {{ is_true false }} bot A A :- !.
reify top {{ is_true (lp:P && lp:Q) }} (and FP FQ) A0 A :- !,
  reify top {{ is_true lp:P }} FP A0 A1, reify top {{ is_true lp:Q }} FQ A1 A.
reify top {{ is_true (lp:P || lp:Q) }} (or FP FQ) A0 A :- !,
  reify top {{ is_true lp:P }} FP A0 A1, reify top {{ is_true lp:Q }} FQ A1 A.
reify top {{ is_true (lp:P ==> lp:Q) }} (imp FP FQ) A0 A :- !,
  reify top {{ is_true lp:P }} FP A0 A1, reify top {{ is_true lp:Q }} FQ A1 A.
reify top {{ is_true (~~ lp:P) }} (imp FP bot) A0 A :- !,
  reify top {{ is_true lp:P }} FP A0 A.
reify B (prod _ P (_\ Q)) (imp FP FQ) A0 A :-
  coq.typecheck P {{ Prop }} ok, !, reify B P FP A0 A1, reify B Q FQ A1 A.
reify _ P (at N) A0 A :- atom P A0 0 N A.

pred atom i:term, i:list term, i:int, o:int, o:list term.
atom P [] N N [P].
atom P [Q|A] N N [Q|A] :- P == Q, !.
atom P [Q|A0] K N [Q|A] :- K1 is K + 1, atom P A0 K1 N A.

pred connective i:f.
connective F :- not (F = at _).

% [taut F N] : F is true for all values of its N atoms.
pred taut i:f, i:int.
taut F N :- vals N Vs, std.forall Vs (v\ eval v F top).

pred vals i:int, o:list (list f).
vals 0 [[]] :- !.
vals N Vs :- M is N - 1, vals M Ws,
  std.map Ws (w\ r\ r = [top|w]) V1, std.map Ws (w\ r\ r = [bot|w]) V2,
  std.append V1 V2 Vs.

pred eval i:list f, i:f, o:f.
eval V (at I) B :- std.nth I V B.
eval _ top top.
eval _ bot bot.
eval V (and P Q) B :- eval V P BP, eval V Q BQ, (BP = top, BQ = top, !, B = top ; B = bot).
eval V (or P Q) B :- eval V P BP, eval V Q BQ, (BP = bot, BQ = bot, !, B = bot ; B = top).
eval V (imp P Q) B :- eval V P BP, eval V Q BQ, (BP = top, BQ = bot, !, B = bot ; B = top).

% [kind-of B T K] : the statement T, after its parameters, is a
% tautology with connectives when read with B (at most 16 atoms).
pred kind-of i:f, i:term.
kind-of B (prod N T F) :- not (coq.typecheck T {{ Prop }} ok), !,
  @pi-decl N T x\ kind-of B (F x).
kind-of B P :- reify B P F [] A, connective F, std.length A N, N =< 16, taut F N.

pred scan i:string, i:gref, o:int, o:int, o:int.
scan M (const C) 1 1 0 :-
  coq.env.typeof (const C) T, coq.typecheck T {{ Prop }} ok, kind-of bot T, !,
  found "PROP" "boot_" M C T.
scan M (const C) 1 0 1 :-
  coq.env.typeof (const C) T, coq.typecheck T {{ Prop }} ok, kind-of top T, !,
  found "BOOL" "bool_" M C T.
scan _ (const C) 1 0 0 :- coq.env.typeof (const C) T, coq.typecheck T {{ Prop }} ok, !.
scan _ _ 0 0 0.

pred found i:string, i:string, i:string, i:constant, i:term.
found K Prefix M C T :-
  coq.gref->id (const C) Id, coq.say K M Id,
  coq.term->string T S0, rex.replace "[\n ]+" " " S0 S,
  coq.say {calc ("BOOTV (* " ^ M ^ "." ^ Id ^ " *) Definition " ^ Prefix ^ M ^ "_" ^ Id ^ " := " ^ S ^ ".")}.

% The global references of a module, with those of its submodules.
pred grefs i:module-item, o:list gref.
grefs (gref G) [G] :- !.
grefs (submodule _ Is) Rs :- !, std.flatten {std.map Is grefs} Rs.
grefs _ [].

pred scan-module i:string.
scan-module Path :-
  coq.locate-module Path MP, rex.split "[.]" Path Parts, std.last Parts M,
  std.flatten {std.map {coq.env.module MP} grefs} Rs,
  std.fold Rs (triple 0 0 0) (r\ t\ t1\ sigma A B C X Y Z A1 B1 C1\
    t = triple A B C, scan M r X Y Z,
    A1 is A + X, B1 is B + Y, C1 is C + Z, t1 = triple A1 B1 C1) (triple S P B),
  coq.say "COUNT" M S P B.

main L :- std.forall L (a\ sigma M\ a = str M, scan-module M).
}}.

Elpi boot_scan "Corelib.ssr.ssrbool" "Corelib.ssr.ssrfun"
  "mathcomp.boot.ssrbool" "mathcomp.boot.ssrfun" "mathcomp.boot.eqtype"
  "mathcomp.boot.ssrnat" "mathcomp.boot.seq" "mathcomp.boot.choice"
  "mathcomp.boot.path" "mathcomp.boot.div" "mathcomp.boot.fintype"
  "mathcomp.boot.fingraph" "mathcomp.boot.tuple" "mathcomp.boot.finfun"
  "mathcomp.boot.bigop" "mathcomp.boot.monoid" "mathcomp.boot.nmodule"
  "mathcomp.boot.finset" "mathcomp.boot.prime" "mathcomp.boot.binomial"
  "mathcomp.boot.generic_quotient" "mathcomp.boot.ssrAC".

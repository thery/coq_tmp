(* The options of meson and imeson, and the reification of a goal into
   [MesonCore.form] (Elpi databases [meson.options], [meson.reify]).  No
   axiom is loaded here (see MesonCore.v). *)

From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrbool seq.
From Meson Require Export MesonCore MesonDec.

(* The options of meson, ordinary Rocq options (they can be [Local],
   and set inside a proof):
   - [Meson Unfold] (string, default "all"): the constants that may be
     unfolded when their δβ-head-normal form is a product: "all" (every
     transparent constant), "none", or names separated by spaces;
   - [Meson Conversion] (string, default "unification"): how two atoms are
     compared: "syntactic" (up to α), or "unification" (Rocq's
     unification: conversion and canonical structures);
   - [Meson Views] (bool, default on): a statement whose conclusion is
     [reflect P b] is also read as [P <-> b];
   - [Meson Budget] (int, default 5000): the number of inference steps
     (attempts to close a literal, calls to Rocq's unification) of one
     search; past it the search stops and meson fails.  Rocq's [timeout]
     is not enough: its interrupt can be lost in Rocq's unification
     (evarconv.ml catches every exception in its canonical structure
     lookup), and the search then goes on;
   - [Meson Term Size] (int, default 2000): in [meson [..]], an atom with
     more nodes, made by unification, is not used (terms can grow
     exponentially; the budget alone bounds the number of steps, not the
     time of one step);
   - [Meson Equality] (bool, default on): in [meson [..]], when the
     search fails and [=] occurs, a second search with the equality axioms
     (reflexivity, symmetry and transitivity, congruence for the symbols
     that occur) added as lemmas (MesonFO.v). *)
Elpi Db meson.options lp:{{

pred conv-unify.
conv-unify :- coq.option.get ["Meson", "Conversion"] (coq.option.string (some "unification")).

pred views-on.
views-on :- coq.option.get ["Meson", "Views"] (coq.option.bool tt).

pred eq-on.
eq-on :- coq.option.get ["Meson", "Equality"] (coq.option.bool tt).

pred term-size-limit o:int.
term-size-limit S :- coq.option.get ["Meson", "Term", "Size"] (coq.option.int (some S)).

% The budget of inference steps (option Meson Budget): [budget-init Lim]
% gives the clause [budget-limit L] to assume during a search; [step]
% counts one step and fails past the limit (new_int is increasing and is
% not undone on backtracking).
pred budget-limit o:int.

pred budget-init o:prop.
budget-init (budget-limit L) :-
  coq.option.get ["Meson", "Budget"] (coq.option.int (some B)), new_int N, L is N + B.

pred step.
step :- new_int N, budget-limit L, N =< L.

% [budget-fail Msg Depth]: the failure message of a search.
pred budget-fail i:string, i:int.
budget-fail _ _ :- new_int N, budget-limit L, N > L, !,
  coq.option.get ["Meson", "Budget"] (coq.option.int (some B)),
  coq.ltac.fail _ "meson: search budget exhausted (Meson Budget =" B ")".
budget-fail Msg D :- coq.ltac.fail _ Msg D.

% [unfold-ok C]: the constant C may be unfolded.
pred unfold-ok i:constant.
unfold-ok C :-
  coq.option.get ["Meson", "Unfold"] (coq.option.string (some S)),
  unfold-allowed S C.

pred unfold-allowed i:string, i:constant.
unfold-allowed "all" _ :- !.
unfold-allowed "none" _ :- !, fail.
unfold-allowed S C :-
  std.exists {rex.split " +" S} (n\ not (n = ""), coq.locate n (const C)).

}}.
Elpi Command meson_options.
Elpi Query lp:{{
  coq.option.add ["Meson", "Unfold"] (coq.option.string (some "all")) ff,
  coq.option.add ["Meson", "Conversion"] (coq.option.string (some "unification")) ff,
  coq.option.add ["Meson", "Views"] (coq.option.bool tt) ff,
  coq.option.add ["Meson", "Equality"] (coq.option.bool tt) ff,
  coq.option.add ["Meson", "Budget"] (coq.option.int (some 5000)) ff,
  coq.option.add ["Meson", "Term", "Size"] (coq.option.int (some 2000)) ff.
}}.

(* Reification, shared by [meson] and [imeson] (IMeson.v). *)
Elpi Db meson.reify lp:{{

pred conv-unify.

% [reify P F A0 A] : F is the formula of the proposition P; A0 is the pair
% of the lists of atoms met so far (propositions, booleans), A extends it
% with the atoms of P.  Inside [is_true], the boolean connectives are read.
pred reify i:term, o:term, i:pair (list term) (list term), o:pair (list term) (list term).
reify {{ True }} {{ FTop }} A A :- !.
reify {{ False }} {{ FBot }} A A :- !.
reify {{ lp:P /\ lp:Q }} {{ FAnd lp:FP lp:FQ }} A0 A :- !,
  reify P FP A0 A1, reify Q FQ A1 A.
reify {{ lp:P \/ lp:Q }} {{ FOr lp:FP lp:FQ }} A0 A :- !,
  reify P FP A0 A1, reify Q FQ A1 A.
reify {{ ~ lp:P }} {{ FImp lp:FP FBot }} A0 A :- !, reify P FP A0 A.
reify {{ lp:P <-> lp:Q }} {{ FAnd (FImp lp:FP lp:FQ) (FImp lp:FQ lp:FP) }} A0 A :- !,
  reify P FP A0 A1, reify Q FQ A1 A.
reify (prod _ P (_\ Q)) {{ FImp lp:FP lp:FQ }} A0 A :-
  coq.typecheck P {{ Prop }} ok, !,
  reify P FP A0 A1, reify Q FQ A1 A.
reify {{ is_true lp:E }} {{ FBool lp:G }} (pr Ps B0) (pr Ps B) :- !, breify E G B0 B.
reify P {{ FAtom lp:I }} (pr P0 Bs) (pr P1 Bs) :- atom P P0 0 N P1, nat N I.

pred breify i:term, o:term, i:list term, o:list term.
breify {{ true }} {{ FTop }} A A :- !.
breify {{ false }} {{ FBot }} A A :- !.
breify {{ lp:P && lp:Q }} {{ FAnd lp:FP lp:FQ }} A0 A :- !,
  breify P FP A0 A1, breify Q FQ A1 A.
breify {{ lp:P || lp:Q }} {{ FOr lp:FP lp:FQ }} A0 A :- !,
  breify P FP A0 A1, breify Q FQ A1 A.
breify {{ lp:P ==> lp:Q }} {{ FImp lp:FP lp:FQ }} A0 A :- !,
  breify P FP A0 A1, breify Q FQ A1 A.
breify {{ ~~ lp:P }} {{ FImp lp:FP FBot }} A0 A :- !, breify P FP A0 A.
breify P {{ FAtom lp:I }} A0 A :- atom P A0 0 N A, nat N I.

% [atom P A0 K N A] : N is K plus the position of P in A0, A is A0 with P
% added at the end if it is not there (syntactic equality or, with
% Meson Conversion "unification", convertibility: the conversion is
% checked by Rocq when the proof is type-checked).
pred atom i:term, i:list term, i:int, o:int, o:list term.
atom P [] N N [P].
atom P [Q|A] N N [Q|A] :- same-atom P Q, !.
atom P [Q|A0] K N [Q|A] :- K1 is K + 1, atom P A0 K1 N A.

pred same-atom i:term, i:term.
same-atom P Q :- P == Q, !.
same-atom P Q :- conv-unify, coq.unify-eq P Q ok.

pred nat i:int, o:term.
nat 0 {{ O }} :- !.
nat N {{ S lp:T }} :- M is N - 1, nat M T.

pred int i:term, o:int.
int {{ O }} 0.
int {{ S lp:T }} N :- int T M, N is M + 1.

pred rocq-seq i:term, i:list term, o:term.
rocq-seq T L S :- std.fold-right L {{ @nil lp:T }} (a\ l\ r\ r = {{ @cons lp:T lp:a lp:l }}) S.

% [reify-goal Ctx G F Env Benv Ps Bs Xs] : F is the formula of the goal G
% with the hypotheses Xs of Ctx in Prop as premises, Ps and Bs its atoms
% (propositions, booleans), Env and Benv their Rocq lists.
pred reify-goal i:list prop, i:term, o:term, o:term, o:term, o:list term, o:list term, o:list term.
reify-goal Ctx G F Env Benv Ps Bs Xs :-
  std.rev Ctx RCtx, close-hyps RCtx G P Xs,
  reify P F (pr [] []) (pr Ps Bs),
  rocq-seq {{ Prop }} Ps Env, rocq-seq {{ bool }} Bs Benv.

pred close-hyps i:list prop, i:term, o:term, o:list term.
close-hyps [] G G [].
close-hyps [decl X _ T|Ctx] G (prod `_` T (_\ G1)) [X|Xs] :-
  coq.typecheck T {{ Prop }} ok, !, close-hyps Ctx G G1 Xs.
close-hyps [_|Ctx] G G1 Xs :- close-hyps Ctx G G1 Xs.

% [dec-witness P W] : W is a proof of [P \/ ~ P] given by an instance of
% [MesonDec P] (type class resolution); fails when there is none.
pred dec-witness i:term, o:term.
dec-witness P W :-
  coq.elaborate-skeleton {{ @mdec lp:P _ }} _ W ok, ground_term W.

% [dec-atoms K Ts Ks Ws] : Ks are the codes of the decidable terms of Ts
% (codes K, K + 2, .., as in [MesonCore.atom]), Ws their witnesses.
pred dec-atoms i:int, i:list term, o:list int, o:list term.
dec-atoms _ [] [] [].
dec-atoms K [T|Ts] Ks Ws :-
  K2 is K + 2, dec-atoms K2 Ts Ks1 Ws1,
  if (dec-witness T W) (Ks = [K|Ks1], Ws = [W|Ws1]) (Ks = Ks1, Ws = Ws1).

% [all-dec Ws W] : W proves [MesonCore.all_dec] from the witnesses Ws.
pred all-dec i:list term, o:term.
all-dec [] {{ I }}.
all-dec [W|Ws] {{ conj lp:W lp:C }} :- all-dec Ws C.

}}.

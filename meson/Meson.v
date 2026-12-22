(* The [meson] tactic: reification and proof search in Elpi, checking in
   Rocq by [MesonCore.meson_dec] or [MesonCore.meson_sound].  Nothing in
   this file is trusted. *)

From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrbool seq.
From Stdlib Require Import Classical_Prop.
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

% [dec-witness P W] : W is a proof of [P \/ ~ P] given by an instance of
% [MesonDec P] (type class resolution); fails when there is none.
pred dec-witness i:term, o:term.
dec-witness P W :-
  coq.elaborate-skeleton {{ @mdec lp:P _ }} _ W ok, ground_term W.

% [all-dec Ps W] : W proves [all_dec Ps].
pred all-dec i:list term, o:term.
all-dec [] {{ I }}.
all-dec [P|Ps] {{ conj lp:W lp:Ws }} :- dec-witness P W, all-dec Ps Ws.

pred rocq-seq i:term, i:list term, o:term.
rocq-seq T L S :- std.fold-right L {{ @nil lp:T }} (a\ l\ r\ r = {{ @cons lp:T lp:a lp:l }}) S.

% The goal with its hypotheses in Prop as premises.
pred close-hyps i:list prop, i:term, o:term, o:list term.
close-hyps [] G G [].
close-hyps [decl X _ T|Ctx] G (prod `_` T (_\ G1)) [X|Xs] :-
  coq.typecheck T {{ Prop }} ok, !, close-hyps Ctx G G1 Xs.
close-hyps [_|Ctx] G G1 Xs :- close-hyps Ctx G G1 Xs.

}}.

Elpi Tactic meson.
Elpi Accumulate Db meson.options.
Elpi Accumulate Db meson.reify.
Elpi Accumulate lp:{{

% Literals and clauses, read back from the clauses computed in Rocq.
kind lit type.
type pos, neg int -> lit.

pred compl i:lit, o:lit.
compl (pos I) (neg I).
compl (neg I) (pos I).

pred read-lit i:term, o:lit.
read-lit {{ (true, lp:N) }} (pos I) :- int N I.
read-lit {{ (false, lp:N) }} (neg I) :- int N I.

% [clauses Cs K L] : L numbers the clauses Cs from K on.
pred clauses i:term, i:int, o:list (pair int (list lit)).
clauses {{ [::] }} _ [].
clauses {{ lp:C :: lp:Cs }} K [pr K L|R] :-
  std.map {list C} read-lit L, K1 is K + 1, clauses Cs K1 R.

pred list i:term, o:list term.
list {{ [::] }} [].
list {{ lp:X :: lp:Xs }} [X|L] :- list Xs L.

pred subset i:list lit, i:list lit.
subset D C :- std.forall D (std.mem! C).

% Clauses not used in the search (Harrison's simpcnf): tautologies, then,
% among the others, clauses subsumed by another one and repeated clauses
% (the first is kept).
pred tautology i:pair int (list lit).
tautology (pr _ C) :- std.mem C L, compl L M, std.mem! C M.

pred useless i:list (pair int (list lit)), i:pair int (list lit).
useless Cs (pr K C) :- std.mem Cs (pr J D), not (J = K), subset D C,
  (J < K ; not (subset C D)).

% The clauses as rules (Harrison's contrapositives), asserted during the
% search: [contra M K R] when clause number K is M and the literals R;
% [start-rule K C] when clause number K is C, with negative literals only.
:index(2)
pred contra o:lit, o:term, o:list lit.
pred start-rule o:term, o:list lit.

pred rules i:pair int (list lit), o:list prop.
rules (pr K C) Rs :-
  nat K KT,
  std.map C (m\ r\ sigma R\ std.filter C (x\ not (x = m)) R,
                            r = contra m KT R) Ext,
  if (std.forall C (l\ sigma I\ l = neg I)) (Rs = [start-rule KT C|Ext]) (Rs = Ext).

% Model elimination, after Harrison, Handbook of Practical Logic and
% Automated Reasoning, section 3.15 (mexpand, mexpands, puremeson) and HOL Light's
% meson.ml, written as a connection tableau.  [refute L P Q N0 N T] refutes
% the literal L under the path P (the ancestors); Q is the path of the
% checker: P and the complements of the lemmas, the literals refuted
% before L at its left in the tableau (lemmas as in leanCoP); T is the
% certificate; N0 is the number of subgoals that may still be created, N
% what is left.  Reduction (with an ancestor or a lemma) is tried first;
% a contrapositive is not used when one of its new subgoals is already
% on the path P (repetition check, done when the rule is chosen as
% checkan in HOL Light's meson.ml).
pred refute i:lit, i:list lit, i:list lit, i:int, o:int, o:term.
refute L _ Q N N {{ Red }} :- step, compl L C, std.mem! Q C, !.
refute L P Q N0 N {{ Ext lp:K lp:Ts }} :-
  compl L C, contra C K R, step,
  N1 is N0 - {std.length R}, N1 >= 0, not (std.exists R (std.mem! [L|P])),
  refute-all R [L|P] [L|Q] N1 N Cs, certs Cs Ts.

% [refute-all Ls P Q N0 N Ts] refutes the literals Ls.  With two literals or
% more the budget is split between the two halves of Ls (Harrison's
% divide and conquer, mexpands); the second try skips the cases already
% covered by the first one.  On backtracking, a new solution is only kept if
% it leaves more budget than all the previous ones: the rest of the search
% depends only on the budget, and it failed with as much (HOL Light's
% cacheconts, with no instantiations to compare).  In the second try, the
% half refuted last (Ls1) is not filtered so: its test asks for solutions
% that leave less budget (they use more than N1).
pred refute-all i:list lit, i:list lit, i:list lit, i:int, o:int, o:list term.
refute-all Ls P Q N0 N Ts :- new_safe S, refute-list Ls P Q N0 N Ts, better S N.

pred better i:safe, i:int.
better S N :- open_safe S Ns, std.forall Ns (m\ m < N), stash_in_safe S N.

pred refute-list i:list lit, i:list lit, i:list lit, i:int, o:int, o:list term.
refute-list [] _ _ N N [] :- !.
refute-list [L] P Q N0 N [T] :- !, refute L P Q N0 N T.
refute-list Ls P Q N0 N Ts :-
  M is {std.length Ls} div 2, std.split-at M Ls Ls1 Ls2,
  N1 is N0 div 2, N2 is N0 - N1,
  ((refute-all Ls1 P Q N1 R T1, B is N2 + R,
    refute-all Ls2 P {std.append {std.map Ls1 compl} Q} B N T2);
   (refute-all Ls2 P Q N1 R T2, B is N2 + R, refute-list Ls1 P Q B N T1, B - N > N1)),
  std.append T1 T2 Ts.

pred certs i:list term, o:term.
certs [] {{ Done }}.
certs [T|Ts] {{ Next lp:T lp:R }} :- certs Ts R.

% Start from a clause with negative literals only (Harrison's goal False).
pred start i:int, o:term, o:term.
start N K Ts :-
  start-rule K C, N1 is N - {std.length C}, N1 >= 0,
  refute-all C [] [] N1 _ Cs, certs Cs Ts.

% Iterative deepening on the number of subgoals, up to [max-depth].
pred max-depth o:int.
max-depth 100.

pred deepen i:int, o:term, o:term.
deepen N K Ts :- start N K Ts, !.
deepen N K Ts :- max-depth M, N < M, N1 is N + 1, deepen N1 K Ts.

% [reify-goal P F Thm] : F is the formula of P, Thm the soundness theorem
% applied to the environments: [meson_dec] with the witnesses (no axiom)
% when every atom of P is decidable ([all-dec]), [meson_sound] otherwise.
pred reify-goal i:term, o:term, o:term.
reify-goal P F Thm :-
  reify P F (pr [] []) (pr Ps Bs), rocq-seq {{ bool }} Bs Benv,
  rocq-seq {{ Prop }} Ps Env,
  if (all-dec Ps W) (Thm = {{ meson_dec lp:Env lp:Benv lp:W }})
     (Thm = {{ meson_sound lp:Env lp:Benv }}).


solve (goal Ctx _ G _ _ as Goal) GL :-
  std.rev Ctx RCtx, close-hyps RCtx G P Xs,
  reify-goal P F Thm,
  coq.reduction.vm.norm {{ cnf false false lp:F }} _ Cls,
  clauses Cls 0 Cs0, std.filter Cs0 (c\ not (tautology c)) Cs,
  std.filter Cs (c\ not (useless Cs c)) Kept,
  std.flatten {std.map Kept rules} Facts,
  budget-init Lim,
  if ([Lim|Facts] => deepen 0 K Ts) true
     (max-depth M, Lim => budget-fail "meson: no proof found up to depth" M),
  coq.mk-app {{ lp:Thm lp:F lp:K lp:Ts _ }} Xs Proof,
  refine Proof Goal GL.

}}.

Tactic Notation "meson" := intros; elpi meson; vm_compute; reflexivity.

(* [meson_split n]: HOL Light's SPLIT_TAC before MESON, by ordinary case
   analysis.  The goal is refuted ([NNPP]), the hypotheses are put in
   negation normal form at the top (conjunctions split, the others turned
   into disjunctions with the lemmas of Classical_Prop), then the first
   disjunction is split, at most n times on a branch (HOL Light's
   meson_split_limit is 8; our default is 2), and [meson] proves each case. *)
Ltac meson_nnf :=
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : _ <-> _ |- _ => destruct H
  | H : ~ (_ \/ _) |- _ => apply not_or_and in H
  | H : ~ (_ -> _) |- _ => apply imply_to_and in H
  | H : ~ ~ _ |- _ => apply NNPP in H
  | H : ~ (_ <-> _) |- _ => unfold iff in H
  | H : ~ (_ /\ _) |- _ => apply not_and_or in H
  | H : ?A -> ?B |- _ =>
      lazymatch type of A with Prop =>
      lazymatch type of B with Prop =>
      lazymatch B with False => fail | _ => apply imply_to_or in H end end end
  end.

Ltac meson_cases n :=
  meson_nnf;
  lazymatch n with
  | S ?m => lazymatch goal with
            | H : _ \/ _ |- _ => destruct H as [H|H]; meson_cases m
            | _ => meson
            end
  | _ => meson
  end.

Tactic Notation "meson_split" constr(n) :=
  intros; apply NNPP; intro; meson_cases n.
Tactic Notation "meson_split" := meson_split 2.

(* Gen.v: prints the goals and facts of the evaluation set (README.md).
   [Elpi evalgen "NAME" "f1" .. "fn"] prints, for the library lemma NAME
   (fully qualified) and the identifiers f1 .. fn of its proof script
   (select.awk), the lines
     EVAL Lemma NAME BINDERS : CONCL.
     EVAL Proof. dev [FACTS]. Qed.
   or "EVALSKIP NAME reason" when the statement has a binder whose type is
   a function into Prop (rule 3).  Run by gen.sh. *)
From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path div.
From mathcomp Require Import choice fintype tuple finfun bigop.
Set Printing Width 4000.

Elpi Command evalgen.
Elpi Accumulate lp:{{

% [prop-fun T]: T is A1 -> .. -> An -> Prop, n > 0.
pred prop-fun i:term.
prop-fun T :- coq.reduction.lazy.whd T (prod N A F), !, pi x\ decl x N A => prop-fun-end (F x).
pred prop-fun-end i:term.
prop-fun-end T :- coq.reduction.lazy.whd T (prod N A F), !, pi x\ decl x N A => prop-fun-end (F x).
prop-fun-end T :- coq.reduction.lazy.whd T (sort prop).

% [no-prop-fun T]: no product of T (in its leading products) binds a
% function into Prop.
pred no-prop-fun i:term.
no-prop-fun (prod N A F) :- !, not (prop-fun A), @pi-decl N A x\ no-prop-fun (F x).
no-prop-fun _.

% [bname N I S]: the binder name, named xI when anonymous.
pred bname i:name, i:int, o:string.
bname N I S :- coq.name->id N S0, if (S0 = "_") (S is "x" ^ {std.any->string I}) (S = S0).

% [split Ty Bo I Bs Concl Body]: the leading products of Ty matched by the
% leading fun of Bo; Bs the printed binders.  Continues under the binders
% with [k].
pred split i:term, i:term, i:int, i:list string, i:list term, o:list string.
pred finish i:term, i:term, i:list string, i:list term.

split (prod N A F) (fun _ _ G) I Acc Vs Out :- !,
  bname N I S, coq.term->string A SA,
  B is "(" ^ S ^ " : " ^ SA ^ ")", I1 is I + 1,
  @pi-decl N A x\
    split (F x) (G x) I1 [B|Acc] [x|Vs] Out.
split Ty Bo _ Acc Vs Out :- std.rev Acc Out, finish Ty Bo Out Vs.

pred facts o:list string.

finish Ty Bo Bs Vs :-
  coq.term->string Ty STy0, rex.replace "[\n ]+" " " STy0 STy,
  std.string.concat " " Bs SBs,
  lemma-name LN,
  S1 is "EVAL Lemma " ^ LN ^ " " ^ SBs ^ " : " ^ STy ^ ".",
  coq.say S1,
  facts Fs,
  std.map Fs (f\ s\ fact-strings Bo Vs f s) Ss0, std.flatten Ss0 Ss,
  std.string.concat "; " Ss SFs,
  S2 is "EVAL Proof. dev [" ^ SFs ^ "]. Qed.",
  coq.say S2.

pred lemma-name o:string.

% [subterm T S]: S is a subterm of T (not under a binder it mentions).
pred subterm i:term, o:term.
subterm T T.
subterm (app L) S :- std.mem L T, subterm T S.
subterm (fun _ A F) S :- subterm A S ; (pi x\ subterm (F x) S).
subterm (prod _ A F) S :- subterm A S ; (pi x\ subterm (F x) S).
subterm (let _ A V F) S :- subterm A S ; subterm V S ; (pi x\ subterm (F x) S).
subterm (match T R Bs) S :- std.mem [T,R|Bs] U, subterm U S.
subterm (fix _ _ A F) S :- subterm A S ; (pi x\ subterm (F x) S).

% [fact-gref Bo F GR]: the global F of the script: the constant named F
% in the library proof term Bo, else F in the context of this file.
pred fact-gref i:term, i:string, o:gref.
fact-gref Bo F GR :- subterm Bo (global GR), coq.gref->id GR F, !.
fact-gref _ F GR :- coq.locate F GR, (GR = const _ ; GR = indc _ ; GR = indt _), !.

% [fact-strings Bo Vs F Ss]: the printed instances of the fact F.
pred fact-strings i:term, i:list term, i:string, o:list string.
fact-strings Bo _ F Ss :- fact-gref Bo F GR, !,
  coq.term->string (global GR) SF0,
  if (rex.match "^@" SF0) (rex.replace "^@" "" SF0 SF) (SF = SF0),
  coq.arguments.implicit GR Imps, coq.env.typeof GR TyF,
  (Imps = [L|_], !, lead-tparams L TyF K ; K = 0),
  if (K = 0) (Ss = [SF])
   (instances Bo GR K [] Is0, std.rev Is0 Is,
    if (Is = []) (Ss = [SF])
       (std.map Is (args\ s\ print-instance SF args s) Ss)).
fact-strings _ _ _ [].   % not a global: a local hypothesis

% [lead-tparams Imps Ty K]: the first K arguments are implicit type
% parameters (of type a sort, or a structure with a coercion to a sort).
pred lead-tparams i:list implicit_kind, i:term, o:int.
lead-tparams [I|L] (prod N A F) K :- not (I = explicit), tparam A, !,
  @pi-decl N A x\ lead-tparams L (F x) K0, K is K0 + 1.
lead-tparams _ _ 0.

pred tparam i:term.
tparam A :- coq.reduction.lazy.whd A (sort _), !.
tparam A :- (A = global (indt I) ; A = app [global (indt I)|_]), !,
  coq.coercion.db-for (grefclass (indt I)) sortclass [_|_].

pred print-instance i:string, i:list term, o:string.
print-instance F Args S :-
  std.map Args (a\ s\ sigma S0 S1\ coq.term->string a S0, rex.replace "[\n ]+" " " S0 S1, s is "(" ^ S1 ^ ")") SAs,
  std.string.concat " " SAs SA, S is "(@" ^ F ^ " " ^ SA ^ ")".

% [instances T GR K Acc Out]: the distinct first K arguments of the
% occurrences of GR in T that mention no variable bound inside T.
pred instances i:term, i:gref, i:int, i:list (list term), o:list (list term).
pred inner o:term.
instances (app [global GR|Args] as T) GR K Acc Out :-
  std.length Args N, N >= K, std.take K Args Is,
  not (std.exists Is (a\ sigma V\ inner V, occurs V a)),
  not (std.mem Acc Is), !,
  inst-sub T GR K [Is|Acc] Out.
instances T GR K Acc Out :- inst-sub T GR K Acc Out.

pred inst-sub i:term, i:gref, i:int, i:list (list term), o:list (list term).
inst-sub (app L) GR K Acc Out :- !, inst-list L GR K Acc Out.
inst-sub (fun N A F) GR K Acc Out :- !, instances A GR K Acc A1,
  pi x\ inner x => instances (F x) GR K A1 Out.
inst-sub (prod N A F) GR K Acc Out :- !, instances A GR K Acc A1,
  pi x\ inner x => instances (F x) GR K A1 Out.
inst-sub (let N A V F) GR K Acc Out :- !, instances A GR K Acc A1,
  instances V GR K A1 A2, pi x\ inner x => instances (F x) GR K A2 Out.
inst-sub (match T R Bs) GR K Acc Out :- !,
  inst-list [T,R|Bs] GR K Acc Out.
inst-sub (fix _ _ A F) GR K Acc Out :- !, instances A GR K Acc A1,
  pi x\ inner x => instances (F x) GR K A1 Out.
inst-sub _ _ _ Acc Acc.

pred inst-list i:list term, i:gref, i:int, i:list (list term), o:list (list term).
inst-list [] _ _ Acc Acc.
inst-list [T|Ts] GR K Acc Out :- instances T GR K Acc A1, inst-list Ts GR K A1 Out.

main [str Name | Fs0] :-
  coq.locate-all Name Ls, std.mem Ls (loc-gref (const C)), !, coq.env.typeof (const C) Ty,
  coq.env.const-body C (some Bo),
  std.map Fs0 (a\ s\ a = str s) Fs,
  std.rev {rex.split "[.]" Name} [Short|_],
  if (no-prop-fun Ty)
     (S0 is "EVAL (* " ^ Name ^ " *)", coq.say S0,
      facts Fs => lemma-name Short => split Ty Bo 1 [] [] _)
     (coq.say "EVALSKIP" Short "prop-function binder").
main [str Name | _] :- coq.say "EVALSKIP" Name "not found".
}}.

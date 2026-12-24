% Random propositional formulas, conj form Axioms => Goal; reports the
% nanoCoP-i prove_ec quirk (qav: case a with a prefix variable, QS: it
% succeeded, QM/QL: a junk MI entry read).
:- use_module(library(random)).
atomr(A) :- random_member(A,[p,q,r,s]).
fm(0,A) :- !, atomr(A).
fm(D,F) :- random_between(1,10,K), D1 is D-1,
  ( K =< 2 -> atomr(F)
  ; K =< 4 -> fm(D1,A), fm(D1,B), F = (A=>B)
  ; K =< 6 -> fm(D1,A), fm(D1,B), F = (A,B)
  ; K =< 8 -> fm(D1,A), fm(D1,B), F = (A;B)
  ; fm(D1,A), F = (~A) ).
conjl([F],F) :- !.
conjl([F|L],(F,G)) :- conjl(L,G).
formula(F) :- random_between(2,4,N), length(L,N), maplist(fm(3),L), conjl(L,A), fm(2,G), F=(A=>G).
sets([[conj,cut],[conj],[reo(20),conj,cut],[reo(22),conj,cut],[reo(33),conj,scut,cut],[scut],[cut,comp(6)]]).
trial(Seed) :- set_random(seed(Seed)), formula(F), sets(Ss), forall(member(S,Ss), (
  with_output_to(string(O), catch((prove2(F,S,_)->true;true),_,true)),
  split_string(O,"\n","",Ls),
  ( member(L,Ls), member(L,["QM","QL"]) -> format("~w ~w ~w~n~q.~n",[L,Seed,S,F]) ; true ),
  ( member("QS qav",Ls) -> format("QSAV ~w ~w~n",[Seed,S]) ; true ),
  ( member("Q qav",Ls) -> format("QAV ~w ~w~n",[Seed,S]) ; true ))).
run(A,B) :- forall(between(A,B,S), trial(S)).
tp((A=>B)) :- !, write('( '), tp(A), write(' => '), tp(B), write(' )').
tp((A,B)) :- !, write('( '), tp(A), write(' & '), tp(B), write(' )').
tp((A;B)) :- !, write('( '), tp(A), write(' | '), tp(B), write(' )').
tp((~A)) :- !, write('~ '), tp(A).
tp(A) :- write(A).
tptp(Seed) :- set_random(seed(Seed)), formula(F),
  format("% Random formula, seed ~w of genp.pl: ~q~nfof(jnk~w,conjecture,~n    ",[Seed,F,Seed]), tp(F), write(').'), nl.

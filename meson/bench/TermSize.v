(* [term_size "c"] prints [SIZE c N]: N is the number of nodes of the body
   of the constant c, as Elpi sees it, without unfolding constants.  Each
   of these counts 1: an application (plus its head and its arguments),
   a [fun], a [forall], a [let], a [fix], a [match] (plus its scrutinee,
   return type and branches), a constant, an inductive type, a
   constructor, a sort, a bound variable, a primitive value.  Casts are
   not represented in Elpi's terms, so they are not counted. *)

From elpi Require Import elpi.

Elpi Command term_size.
Elpi Accumulate lp:{{
pred size i:term, o:int.
size (app L) N :- !, sizes L 1 N.
size (fun _ T F) N :- !, size T A, (pi x\ size (F x) B), N is A + B + 1.
size (prod _ T F) N :- !, size T A, (pi x\ size (F x) B), N is A + B + 1.
size (let _ T V F) N :- !, size T A, size V B,
  (pi x\ size (F x) C), N is A + B + C + 1.
size (fix _ _ T F) N :- !, size T A, (pi x\ size (F x) B), N is A + B + 1.
size (match T R Bs) N :- !, sizes [T, R | Bs] 1 N.
size _ 1.

pred sizes i:list term, i:int, o:int.
sizes [] N N.
sizes [T|Ts] N0 N :- size T A, N1 is N0 + A, sizes Ts N1 N.

main [str S] :-
  coq.locate S (const C), coq.env.const-body C (some B),
  size B N, coq.say "SIZE" S N.
}}.

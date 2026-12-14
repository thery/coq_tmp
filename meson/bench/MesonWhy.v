(* [meson_why "key" lem1 .. lemn] (a tactic, after [intros]) prints
   [WHY key class] : a coarse reason why meson [lem1; ..; lemn] may fail
   on the goal, from its atoms only (bench/run2.sh, failures of meson).

   The atoms that must be used are those of the conclusion of the goal
   and those of the lemmas (they are cited by the proof); each one should
   unify with another atom (of the goal, of its hypotheses or of the
   lemmas; the variables of the lemmas are unification variables):
   - connected: each one unifies syntactically with another one (as in
     the search): the failure comes from the search (depth, timeout) or
     from the reasoning needed (equality, ...);
   - conversion: each one unifies with another one, but some only modulo
     conversion (Rocq's unification: unfolding of definitions, canonical
     structures);
   - not Prop: the goal is not a proposition (meson proves propositions);
   - otherwise, for the atoms A with no partner, the first class of: view
     if A unfolds to [reflect _ _] (maybe under foralls: the proof uses a
     lemma as a view), hidden forall if A is a definition whose body is a [forall]
     ([cancel], [injective], ...), bool if A is a boolean connective
     under [is_true] or an equation between booleans, equation if A is
     another equation (the proof rewrites), other (with the head of A)
     else. *)

From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrbool.

Elpi Tactic meson_why.
Elpi Accumulate lp:{{

pred is-prop i:term.
is-prop A :- coq.typecheck A {{ Prop }} ok.

% The atoms of a proposition.
pred atoms i:term, o:list term.
atoms {{ True }} [] :- !.
atoms {{ False }} [] :- !.
atoms {{ ~ lp:A }} L :- !, atoms A L.
atoms {{ lp:A /\ lp:B }} L :- !, std.append {atoms A} {atoms B} L.
atoms {{ lp:A \/ lp:B }} L :- !, std.append {atoms A} {atoms B} L.
atoms {{ lp:A <-> lp:B }} L :- !, std.append {atoms A} {atoms B} L.
atoms (prod _ A (_\ B)) L :- is-prop A, !, std.append {atoms A} {atoms B} L.
atoms A [A].

% The atoms of a statement, its variables replaced by unification
% variables; [concl] for the atoms of its conclusion only.
pred spine-atoms i:term, o:list term.
spine-atoms {{ ex lp:F }} L :- !, spine-atoms {coq.mk-app F [_]} L.
spine-atoms (prod _ A (_\ B)) L :- is-prop A, !, std.append {atoms A} {spine-atoms B} L.
spine-atoms (prod _ _ B) L :- !, spine-atoms (B _) L.
spine-atoms A L :- atoms A L.

pred concl i:term, o:list term.
concl {{ ex lp:F }} L :- !, concl {coq.mk-app F [_]} L.
concl (prod _ A (_\ B)) L :- is-prop A, !, concl B L.
concl (prod _ _ B) L :- !, concl (B _) L.
concl A L :- atoms A L.

% [partner Rel Pool I A]: the atom A, number I, is in relation Rel with
% another atom of Pool (a list of numbered atoms); an atom whose head is
% a variable of a lemma (a predicate variable) is a partner of any atom.
pred partner i:(pred i:term, i:term), i:list (pair int term), i:pair int term.
partner Rel Pool (pr I A) :-
  std.exists Pool (p\ sigma J B\ p = pr J B, not (J = I), (var B ; not (not (Rel A B)))), !.

% Syntactic unification, approximated: a unification variable matches any
% term (Elpi's unification may stop on non-pattern unification problems).
pred syn i:term, i:term.
syn A _ :- var A, !.
syn _ B :- var B, !.
syn (app As) (app Bs) :- !, syns As Bs.
syn (fun _ T F) (fun _ U G) :- !, syn T U, pi x\ syn (F x) (G x).
syn (prod _ T F) (prod _ U G) :- !, syn T U, pi x\ syn (F x) (G x).
syn A B :- A == B.

pred syns i:list term, i:list term.
syns [] [].
syns [A|As] [B|Bs] :- syn A B, syns As Bs.

pred conv i:term, i:term.
conv A B :- coq.unify-eq A B ok.

% [unfold A B]: B is the weak head normal form of A, under products.
pred unfold i:term, o:term.
unfold A B :- coq.reduction.lazy.whd A A1, (A1 = prod N T F, !, B = prod N T F1,
  @pi-decl N T x\ unfold (F x) (F1 x) ; B = A1).

pred shape i:term, o:string.
shape (app [global R|_]) "view" :- coq.gref->id R "reflect", !.
shape A "view" :- unfold A B, concl B [app [global R|_]], coq.gref->id R "reflect", !.
shape A "hidden forall" :- unfold A (prod _ _ _), !.
shape {{ is_true (negb _) }} "bool" :- !.
shape {{ is_true (andb _ _) }} "bool" :- !.
shape {{ is_true (orb _ _) }} "bool" :- !.
shape {{ is_true (implb _ _) }} "bool" :- !.
shape {{ is_true (addb _ _) }} "bool" :- !.
shape {{ @eq bool _ _ }} "bool" :- !.
shape {{ @eq _ _ _ }} "equation" :- !.
shape (app [global G|_]) S :- !, coq.gref->id G Id, S is "other(" ^ Id ^ ")".
shape _ "other".

pred class i:list (pair int term), i:list (pair int term), o:string.
class Pool Need "connected" :- std.forall Need (partner syn Pool), !.
class Pool Need "conversion" :- std.forall Need (partner conv Pool), !.
class Pool Need S :-
  std.filter Need (a\ not (partner conv Pool a)) Bad,
  std.map Bad (a\ s\ sigma I A\ a = pr I A, shape A s) Ss,
  ((priority S, std.mem Ss S) ; std.mem Ss S), !.

% The classes of the atoms with no partner, in this order.
pred priority o:string.
priority "view".
priority "hidden forall".
priority "bool".
priority "equation".

pred hyp-atoms i:list prop, o:list term.
hyp-atoms [] [].
hyp-atoms [decl _ _ T|Ctx] L :- is-prop T, !, std.append {spine-atoms T} {hyp-atoms Ctx} L.
hyp-atoms [_|Ctx] L :- hyp-atoms Ctx L.

pred number i:int, i:list term, o:list (pair int term).
number _ [] [].
number I [A|As] [pr I A|Ns] :- J is I + 1, number J As Ns.

solve (goal _ _ G _ [str K|_]) _ :- not (is-prop G), !, coq.say "WHY" K "not Prop".
solve (goal Ctx _ G _ [str K|Args]) _ :-
  std.map Args (a\ l\ sigma P S\ a = trm P, coq.typecheck P S ok, spine-atoms S l) Ls,
  concl G Gs, std.flatten [Gs|Ls] Need0, number 0 Need0 Need1,
  std.filter Need1 (a\ sigma I A\ a = pr I A, not (var A)) Need,
  std.length Need0 N, number N {hyp-atoms Ctx} Hyps, std.append Need Hyps Pool,
  class Pool Need C, coq.say "WHY" K C.
}}.

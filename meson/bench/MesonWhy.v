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
% variables; [concl] for the atoms of its conclusion only.  The atoms are
% first computed under the variables, as names declared with their types
% ([abs-all], so that Rocq types the atoms), and the unification
% variables put in at the end ([open]): Rocq's typing of a term with
% unification variables may give back a unification variable applied to
% a term (the type of [f 0] when the type of [f] is unknown), outside the
% pattern fragment of Elpi, which then stops with an error.
kind abs type.
type abs-all (term -> abs) -> abs.
type abs-body list term -> abs.

pred spine-atoms i:term, o:list term.
spine-atoms S L :- spine-abs S A, open A L.

pred spine-abs i:term, o:abs.
spine-abs {{ ex lp:F }} R :- F = fun N T B, !, under N T B spine-abs R.
spine-abs (prod _ A (_\ B)) R :- is-prop A, !, spine-abs B RB, prepend {atoms A} RB R.
spine-abs (prod N T B) R :- !, under N T B spine-abs R.
spine-abs A (abs-body L) :- atoms A L.

pred concl i:term, o:list term.
concl S L :- concl-abs S A, open A L.

pred concl-abs i:term, o:abs.
concl-abs {{ ex lp:F }} R :- F = fun N T B, !, under N T B concl-abs R.
concl-abs (prod _ A (_\ B)) R :- is-prop A, !, concl-abs B R.
concl-abs (prod N T B) R :- !, under N T B concl-abs R.
concl-abs A (abs-body L) :- atoms A L.

pred under i:name, i:term, i:(term -> term), i:(pred i:term, o:abs), o:abs.
under N T B P (abs-all R) :- @pi-decl N T x\ P (B x) (R x).

pred prepend i:list term, i:abs, o:abs.
prepend L (abs-body L1) (abs-body L2) :- std.append L L1 L2.
prepend L (abs-all R) (abs-all R1) :- pi x\ prepend L (R x) (R1 x).

pred open i:abs, o:list term.
open (abs-all R) L :- open (R _) L.
open (abs-body L) L.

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
conv A B :- not (open-binder A), not (open-binder B), coq.unify-eq A B ok.

% [open-binder A]: the type of a λ-binder of A is a unification variable;
% Rocq's unification then stopped with an anomaly ("in retyping: Not a
% sort", path.cycle_all2rel_in of the boot scan), as in MesonFO.v.
pred open-binder i:term.
open-binder (app L) :- !, std.exists L open-binder.
open-binder (fun _ T F) :- !, (var T ; pi x\ open-binder (F x)).
open-binder (prod _ T F) :- !, (open-binder T ; pi x\ open-binder (F x)).
open-binder (let _ T V F) :- !, (open-binder V ; pi x\ open-binder (F x)).

% [unfold A B]: B is the weak head normal form of A, under products.
pred unfold i:term, o:term.
unfold A B :- coq.reduction.lazy.whd A A1, (A1 = prod N T F, !, B = prod N T F1,
  @pi-decl N T x\ unfold (F x) (F1 x) ; B = A1).

% [rigid-head A H]: the head of the atom A is H, not a unification variable.
pred rigid-head i:term, o:term.
rigid-head (app [H|_]) G :- not (var H), G = H.

pred shape i:term, o:string.
shape (app [global R|_]) "view" :- coq.gref->id R "reflect", !.
shape A "view" :- unfold A B, concl B [C], rigid-head C (global R), coq.gref->id R "reflect", !.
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

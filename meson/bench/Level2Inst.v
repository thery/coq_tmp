(* Head variables of the cited lemmas, for the level-2 bench generator
   (bench/level2bench.ml, phase [insts]).

   A universally quantified variable of a lemma is a head variable when it
   is the head of an atom of the statement (a predicate or relation
   variable): [leT] in [path.sorted_uniq : forall (T : eqType) (leT : rel
   T), transitive leT -> irreflexive leT -> forall s, sorted leT s -> uniq
   s], since [transitive leT] unfolds to [forall y x z, leT x y -> leT y z
   -> leT x z].  Atoms are searched through the connectives, the products
   and the constants whose head normal form is a product; [is_true (X ..)]
   (a boolean read as a proposition) counts as an atom of head X.  A
   variable that is only an argument ([f] in [f x = f y]) is not a head
   variable.  HOL Light's MESON refuses such variables ("fol_of_atom: higher
   order" in meson.ml); meson searches them as first-order terms, where
   [leT x y] and [x < y] meet only by Rocq's unification of two open
   atoms, which meson does not try.  So the bench gives such a lemma as
   the mathcomp proof uses it: with the values of its head variables read
   in the proof term of the problem.

   [Elpi level2_inst "key" "goal" "c1" .. "cn"]: for each cited lemma ci
   (full names) with head variables, the values of these variables at each
   use of ci in the body of goal (a use whose values do not mention a
   variable bound in the proof).  It prints
   - [HEADV key ci] when ci has head variables;
   - [INST key ci (@ci _ .. v ..)] for each distinct tuple of values (the
     arguments up to the last head variable, [_] for the others);
   - [NOINST key ci why] when there are head variables but no value is
     read; why: nouse (ci does not occur applied in the proof), goalvar
     (the values mention a variable of the goal, a leading [fun] of the
     proof), bound (another variable bound in the proof), partial (too
     few arguments), premise (a premise before a head variable, which [_]
     could not fill). *)

From elpi Require Import elpi.
From Corelib Require Import ssreflect ssrbool.

Elpi Command level2_inst.
Elpi Accumulate lp:{{

pred is-prop i:term.
is-prop A :- coq.typecheck A {{ Prop }} ok.

% [binders S I Vs Ps]: Vs the variables of the statement S with their
% positions (the arguments of the lemma) [pr I x], Ps the positions of the
% premises; K called under the binders with the variables and the
% conclusion.
pred binders i:term, i:int, i:list (pair int term), i:list int,
  i:(list (pair int term) -> list int -> term -> prop).
binders (prod N T F) I Vs Ps K :- is-prop T, !, I1 is I + 1,
  @pi-decl N T x\ binders (F x) I1 Vs [I|Ps] (vs\ ps\ c\ K vs ps (prod N T (_\ c))).
binders (prod N T F) I Vs Ps K :- !, I1 is I + 1,
  @pi-decl N T x\ binders (F x) I1 [pr I x|Vs] Ps K.
binders C _ Vs Ps K :- K Vs Ps C.

% [heads T Vs H0 H]: H is H0 with the variables of Vs that are heads of
% atoms of T.
pred heads i:term, i:list (pair int term), i:list int, o:list int.
heads {{ True }} _ H H :- !.
heads {{ False }} _ H H :- !.
heads {{ lp:A /\ lp:B }} Vs H0 H :- !, heads A Vs H0 H1, heads B Vs H1 H.
heads {{ lp:A \/ lp:B }} Vs H0 H :- !, heads A Vs H0 H1, heads B Vs H1 H.
heads {{ lp:A <-> lp:B }} Vs H0 H :- !, heads A Vs H0 H1, heads B Vs H1 H.
heads {{ ~ lp:A }} Vs H0 H :- !, heads A Vs H0 H.
heads {{ @ex _ (fun x => lp:(F x)) }} Vs H0 H :- !, pi x\ heads (F x) Vs H0 H.
heads (prod N T F) Vs H0 H :- !,
  if (is-prop T) (heads T Vs H0 H1) (H1 = H0),
  @pi-decl N T x\ heads (F x) Vs H1 H.
heads A Vs H0 H :- atom-head A X, std.mem Vs (pr I Y), X == Y, !,
  if (std.mem! H0 I) (H = H0) (H = [I|H0]).
heads A Vs H0 H :- coq.reduction.lazy.whd A B, unfolded A B, !, heads B Vs H0 H.
heads _ _ H H.

% [unfolded A B]: B, the head normal form of the atom A, is a product or
% a connective.
pred unfolded i:term, i:term.
unfolded _ (prod _ _ _) :- !.
unfolded _ B :- std.mem! [{{ and }}, {{ or }}, {{ iff }}, {{ not }}, {{ ex }}] H,
  (B = app [H|_] ; B = H), !.

% [atom-head A X]: X is the head of the atom A, under [is_true] and after
% β-reduction of the head.
pred atom-head i:term, o:term.
atom-head {{ is_true lp:B }} X :- !, atom-head B X.
atom-head (app [fun _ _ F, A|As]) X :- !, coq.mk-app (F A) As B, atom-head B X.
atom-head (app [X|_]) X.

% [uses C Ps Gs Bs T R0 R]: R is R0 with the values at the positions Ps
% of the uses of the constant C in T: [val Vs], [gvar] when they mention
% a variable of the goal (Gs, the leading [fun] of the proof), [bound]
% when they mention another variable bound in the proof (Bs, the variables
% bound in T at this point), [part] for a use with too few arguments.
kind use type.
type val list term -> use.
type gvar, bound, part use.

pred uses i:constant, i:list int, i:list term, i:list term, i:term, i:list use, o:list use.
uses C Ps Gs Bs (app [global (const C)|As]) R0 R :- !,
  if (std.map Ps (p\ v\ std.nth p As v) Vs)
     (if (std.exists Vs (v\ std.exists Bs (b\ occurs b v))) (add bound R0 R1)
      (if (std.exists Vs (v\ std.exists Gs (b\ occurs b v))) (add gvar R0 R1)
          (add (val Vs) R0 R1)))
     (add part R0 R1),
  std.fold As R1 (uses C Ps Gs Bs) R.
uses C _ _ _ (global (const C)) R0 R :- !, add part R0 R.
uses C Ps Gs Bs (app L) R0 R :- !, std.fold L R0 (uses C Ps Gs Bs) R.
uses C Ps Gs Bs (fun _ T F) R0 R :- !, uses C Ps Gs Bs T R0 R1, pi x\ uses C Ps Gs [x|Bs] (F x) R1 R.
uses C Ps Gs Bs (prod _ T F) R0 R :- !, uses C Ps Gs Bs T R0 R1, pi x\ uses C Ps Gs [x|Bs] (F x) R1 R.
uses C Ps Gs Bs (let _ T V F) R0 R :- !, uses C Ps Gs Bs T R0 R1, uses C Ps Gs Bs V R1 R2,
  pi x\ uses C Ps Gs [x|Bs] (F x) R2 R.
uses C Ps Gs Bs (match A Ty Br) R0 R :- !, std.fold [A, Ty|Br] R0 (uses C Ps Gs Bs) R.
uses C Ps Gs Bs (fix _ _ T F) R0 R :- !, uses C Ps Gs Bs T R0 R1, pi x\ uses C Ps Gs [x|Bs] (F x) R1 R.
uses _ _ _ _ _ R R.

% [goal-uses C Ps Gs Bo R]: the uses in the proof Bo, Gs: its leading [fun].
pred goal-uses i:constant, i:list int, i:list term, i:term, o:list use.
goal-uses C Ps Gs (fun _ _ F) R :- !, pi x\ goal-uses C Ps [x|Gs] (F x) R.
goal-uses C Ps Gs Bo R :- uses C Ps Gs [] Bo [] R0, std.rev R0 R.

pred add i:use, i:list use, o:list use.
add V R R :- std.exists R (w\ same-use V w), !.
add V R [V|R].

pred same-use i:use, i:use.
same-use (val Vs) (val Ws) :- std.forall2 Vs Ws (x\ y\ x == y).
same-use gvar gvar.
same-use bound bound.
same-use part part.

% [inst-text N Ps Ds Vs S]: S is the instance of the lemma N for the
% values Vs of its head variables at the positions Ps: [(@N a0 .. ak)], ak
% the last head variable, ai the value for a head variable, [_] for a
% variable of Ds (it occurs in the type of a head variable: its value
% follows from the value of the head variable), else a variable xi
% abstracted in front, [(fun x2 => @N _ _ x2 v)], so that no argument is
% left to guess.
pred inst-text i:string, i:list int, i:list int, i:list term, o:string.
inst-text N Ps Ds Vs S :-
  max-list Ps M, M1 is M + 1, std.iota M1 Is,
  std.map Is (i\ a\ sigma J V T\
    if (nth-pos Ps i J)
       (std.nth J Vs V, (@ppwidth! 100000 => coq.term->string V T), a is "(" ^ T ^ ")")
       (if (std.mem! Ds i) (a = "_") (a is "meson_x" ^ {std.any->string i}))) As,
  std.filter Is (i\ not (std.mem! Ps i), not (std.mem! Ds i)) Fs,
  std.map Fs (i\ x\ x is "meson_x" ^ {std.any->string i}) Xs,
  P is "@" ^ N, std.string.concat " " [P|As] S0,
  if (Xs = []) (S is "(" ^ S0 ^ ")")
     (std.string.concat " " Xs X, S is "(fun " ^ X ^ " => " ^ S0 ^ ")").

% [deps Vs H D]: D, the positions of the variables Vs that occur in the
% type of a variable of H or of D.
pred deps i:list (pair int term), i:list int, o:list int.
deps Vs H D :-
  std.filter Vs (v\ sigma I X J Y T\ v = pr I X, std.mem Vs (pr J Y), std.mem! H J,
                    decl Y _ T, occurs X T) D1,
  std.map D1 (v\ i\ sigma X\ v = pr i X) D2,
  std.filter D2 (i\ not (std.mem! H i)) D3,
  if (D3 = []) (D = []) (std.append H D3 H1, deps Vs H1 D4, std.append D3 D4 D5, undup D5 D).

pred undup i:list int, o:list int.
undup [] [].
undup [X|L] R :- std.mem! L X, !, undup L R.
undup [X|L] [X|R] :- undup L R.

pred nth-pos i:list int, i:int, o:int.
nth-pos L X J :- nth-pos-aux L X 0 J.
pred nth-pos-aux i:list int, i:int, i:int, o:int.
nth-pos-aux [X|_] X J J :- !.
nth-pos-aux [_|L] X J0 J :- J1 is J0 + 1, nth-pos-aux L X J1 J.

pred max-list i:list int, o:int.
max-list [X] X :- !.
max-list [X|L] M :- max-list L M1, M is max X M1.

main [str K, str G|Cs] :- coq.locate G (const GC), coq.env.const-body GC (some Bo), !,
  std.forall Cs (c\ sigma N\ c = str N, cited-in K Bo N).
main _.

pred cited-in i:string, i:term, i:string.
cited-in K Bo N :-
  coq.locate N (const C), coq.env.typeof (const C) S,
  binders S 0 [] [] (vs\ ps\ c\ sigma H\ heads c vs [] H, deps vs H D, out K N C ps H D Bo), !.
cited-in _ _ _.

% [why R W]: the reason W why no value is read from the uses R.
pred why i:list use, o:string.
why [] "nouse" :- !.
why R "goalvar" :- std.mem! R gvar, !.
why R "bound" :- std.mem! R bound, !.
why _ "partial".

% [out K N C Ps H D Bo]: prints the lines for the lemma N (constant C)
% with head variables at the positions H, premises at Ps, D the variables
% in the types of the head variables, used in Bo.
pred out i:string, i:string, i:constant, i:list int, i:list int, i:list int, i:term.
out _ _ _ _ [] _ _ :- !.
out K N C Ps H D Bo :-
  S0 is "HEADV " ^ K ^ " " ^ N, coq.say S0,
  std.rev H H1, goal-uses C H1 [] Bo R,
  max-list H1 M,
  if (std.exists Ps (p\ p < M)) (Vss = [], Why = "premise")
     (std.map-filter R (o\ vs\ o = val vs) Vss, why R Why),
  if (Vss = []) (S1 is "NOINST " ^ K ^ " " ^ N ^ " " ^ Why, coq.say S1)
     (std.forall Vss (vs\ sigma S S2\ inst-text N H1 D vs S, S2 is "INST " ^ K ^ " " ^ N ^ " " ^ S, coq.say S2)).
}}.

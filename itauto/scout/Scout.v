(* The Elpi scout: the search of [Solver.solve], written again in Elpi
   (itauto runs its extracted OCaml solver first for the same purpose,
   cdcl.ml).  It runs on a goal [itp_goal E BE T N F] made by [elpi mitauto
   read] and answers valid, stuck or out of fuel, without proof; it is
   only measured here, next to the [vm_compute] run of [solve]. *)

From elpi Require Import elpi.
From mathcomp Require Import boot.
From ItautoMC Require Import Form Lit Solver Tactic.

Elpi Tactic mitauto_scout.
Elpi Accumulate lp:{{

kind nd type.
type nff nd.
type nat nd.
type nb nd.
type nand list int -> nd.
type nor list int -> nd.
type nimp list int -> int -> nd.

kind lit type.
type pos int -> lit.
type neg int -> lit.

kind res type.
type valid list lit -> res.
type stuck res.
type oof res.

pred term->nat i:term, o:int.
term->nat {{ 0 }} 0 :- !.
term->nat {{ S lp:T }} N :- term->nat T M, N is M + 1.

pred elems i:term, o:list term.
elems {{ @nil _ }} [] :- !.
elems {{ @cons _ lp:X lp:Xs }} [X|R] :- elems Xs R.

pred nats i:term, o:list int.
nats T L :- elems T Ts, std.map Ts term->nat L.

pred node i:term, o:nd.
node {{ NFF }} nff :- !.
node {{ NAt _ }} nat :- !.
node {{ NB _ }} nb :- !.
node {{ NAnd lp:L }} (nand Is) :- !, nats L Is.
node {{ NOr lp:L }} (nor Is) :- !, nats L Is.
node {{ NImp lp:L lp:R }} (nimp Is J) :- nats L Is, term->nat R J.

% The table: node i and its decidability flag, in maps.
pred nodeof i:int, o:nd.
pred dfl i:int.

pred dec-node i:nd.
dec-node nff.
dec-node nb.
dec-node (nand L) :- std.forall L dfl.
dec-node (nor L) :- std.forall L dfl.
dec-node (nimp L R) :- std.forall L dfl, dfl R.

% [table I Ns Acc Out]: the facts of the nodes Ns (numbered from I) added
% to Acc, each flag computed with the facts before it.
pred table i:int, i:list nd, i:list prop, o:list prop.
table _ [] Acc Acc.
table I [N|Ns] Acc Out :- I1 is I + 1,
  if (Acc => dec-node N) (Acc1 = [dfl I, nodeof I N|Acc]) (Acc1 = [nodeof I N|Acc]),
  table I1 Ns Acc1 Out.

pred negl i:lit, o:lit.
negl (pos I) (neg I).
negl (neg I) (pos I).

pred lvar i:lit, o:int.
lvar (pos I) I.
lvar (neg I) I.

% [expand Classic L Cs Kids IsArr] (Solver.expand)
pred expand i:bool, i:lit, o:list (list lit), o:list lit, o:bool.
expand _ (pos I) Cs Ks ff :- nodeof I N, expand-pos I N Cs Ks, !.
expand C (neg I) Cs Ks A :- nodeof I N, expand-neg C I N Cs Ks A, !.

pred expand-pos i:int, i:nd, o:list (list lit), o:list lit.
expand-pos I nff [[neg I]] [].
expand-pos I (nand L) Cs Ks :- std.map L (j\c\ c = [neg I, pos j]) Cs, std.map L (j\k\ k = pos j) Ks.
expand-pos I (nor L) [[neg I|Ks]] Ks :- std.map L (j\k\ k = pos j) Ks.
expand-pos I (nimp L R) [C] Ks :- std.map [I|L] (j\k\ k = neg j) Ns, std.append Ns [pos R] C,
  std.map L (j\k\ k = neg j) Ls, std.append Ls [pos R] Ks.
expand-pos _ _ [] [].

pred flat i:bool, i:int.
flat tt _ :- !.
flat ff J :- dfl J.

pred expand-neg i:bool, i:int, i:nd, o:list (list lit), o:list lit, o:bool.
expand-neg _ I (nand L) [C] Ns ff :- std.map L (j\k\ k = neg j) Ns, std.append Ns [pos I] C.
expand-neg _ I (nor L) Cs Ns ff :- std.map L (j\c\ c = [neg j, pos I]) Cs, std.map L (j\k\ k = neg j) Ns.
expand-neg C I (nimp L R) [[neg R, pos I]|Cs] Ks A :-
  std.filter L (flat C) F, std.map F (j\c\ c = [pos j, pos I]) Cs,
  std.map L (j\k\ k = pos j) Ps, std.append Ps [neg R] Ks,
  if (std.forall L (flat C)) (A = ff) (A = tt).
expand-neg _ _ _ [] [] ff.

% [clausify Classic N Seen Todo Cs Arr Cs' Arr'] (Solver.clausify); Seen
% is a set (std.set would do as well, the order does not matter here).
pred clausify i:bool, i:int, i:list lit, i:list lit, i:list (list lit), i:list int,
  o:list (list lit), o:list int.
clausify _ 0 _ _ Cs A Cs A :- !.
clausify _ _ _ [] Cs A Cs A :- !.
clausify C N S [L|T] Cs A Cs1 A1 :- std.mem! S L, !, N1 is N - 1, clausify C N1 S T Cs A Cs1 A1.
clausify C N S [L|T] Cs A Cs1 A1 :- expand C L Cs0 Ks IsA, N1 is N - 1,
  std.append Ks T T1, std.append Cs0 Cs Cs2,
  (IsA = tt, lvar L V, A2 = [V|A] ; A2 = A), !,
  clausify C N1 [L|S] T1 Cs2 A2 Cs1 A1.

% Units: a list of pairs (literal, dependencies), last first.
pred assigned i:list (pair lit (list lit)), i:lit.
assigned U L :- std.lookup U L _, !.

pred dep i:list (pair lit (list lit)), i:lit, o:list lit.
dep U L D :- std.lookup U L D0, !, D = D0.
dep _ _ [].

pred undecided i:list (pair lit (list lit)), i:list lit, o:list lit.
undecided U C R :- std.filter C (l\ sigma K\ negl l K, not (assigned U K)) R.

pred cdeps i:list (pair lit (list lit)), i:list lit, o:list lit.
cdeps U C D :- std.fold C [] (l\a\b\ sigma K Dk\ negl l K,
    if (assigned U K) (dep U K Dk, std.append a Dk b) (b = a)) D0,
  undup D0 D.

pred undup i:list lit, o:list lit.
undup [] [].
undup [X|L] R :- std.mem! L X, !, undup L R.
undup [X|L] [X|R] :- undup L R.

pred satisfied i:list (pair lit (list lit)), i:list lit.
satisfied U C :- std.exists C (assigned U).

% find_unit: some (some L) D, some none D or none.
pred find-unit i:list (pair lit (list lit)), i:list (list lit), o:option (pair (option lit) (list lit)).
find-unit _ [] none.
find-unit U [C|Cs] R :- satisfied U C, !, find-unit U Cs R.
find-unit U [C|Cs] R :- undecided U C Und,
  if (Und = []) (cdeps U C D, R = some (pr none D))
  (if (Und = [L]) (cdeps U C D, R = some (pr (some L) D)) (find-unit U Cs R)).

pred splittable i:bool, i:list (pair lit (list lit)), i:list lit, o:list lit.
splittable Cl U C Und :- not (satisfied U C), undecided U C Und, std.length Und K, K > 1,
  (Cl = tt ; std.forall Und neg-dec).

pred neg-dec i:lit.
neg-dec (neg I) :- dfl I.
neg-dec (pos _).

pred find-split i:bool, i:list (pair lit (list lit)), i:list (list lit), o:option (pair (list lit) (list lit)).
find-split _ _ [] none.
find-split Cl U [C|_] (some (pr Und D)) :- splittable Cl U C Und, !, cdeps U C D.
find-split Cl U [_|Cs] R :- find-split Cl U Cs R.

pred conflict i:list (pair lit (list lit)), i:list (pair lit (list lit)), o:list lit.
conflict U [pr L _|_] D :- negl L K, assigned U K, !, dep U L DL, dep U K DK, std.append DL DK D.
conflict U [_|Us] D :- conflict U Us D.

pred closed-goal i:list (pair lit (list lit)), i:option int, o:list lit.
closed-goal U (some I) D :- assigned U (pos I), !, dep U (pos I) D.
closed-goal U _ D :- conflict U U D.

pred intro-lits i:int, o:list lit, o:option int.
intro-lits I Hs G :- (nodeof I (nimp L R), ! ; L = [], R = I),
  std.map L (j\k\ k = pos j) Ps,
  if (dfl R) (std.append Ps [neg R] Hs, G = none) (Hs = Ps, G = some R).

pred rem1 i:int, i:list int, o:list int.
rem1 _ [] [].
rem1 I [I|L] L :- !.
rem1 I [J|L] [J|R] :- rem1 I L R.

pred prove i:list (list lit), i:int, i:list int, i:list (pair lit (list lit)), i:option int, o:res.
prove _ 0 _ _ _ oof :- !.
prove _ _ _ U G (valid D) :- closed-goal U G D, !.
prove Cs N Arr U G R :- N1 is N - 1, find-unit U Cs FU, !,
  if (FU = some (pr none D)) (R = valid D)
  (if (FU = some (pr (some L) D)) (prove Cs N1 Arr [pr L D|U] G R)
  (if (G = none) (Cl = tt) (Cl = ff),
   find-split Cl U Cs FS,
   if (FS = some (pr C D)) (try-branches Cs N1 Arr U G C D R)
   (try-arrows Cs N1 Arr U G Arr R))).

pred try-branches i:list (list lit), i:int, i:list int, i:list (pair lit (list lit)), i:option int,
  i:list lit, i:list lit, o:res.
try-branches _ _ _ _ _ [] Acc (valid Acc).
try-branches Cs N Arr U G [L|C] Acc R :- prove Cs N Arr [pr L [L]|U] G R0, !,
  if (R0 = valid D)
     (if (std.mem! D L) (std.filter D (k\ not (k = L)) D1, std.append D1 Acc Acc1,
                         try-branches Cs N Arr U G C Acc1 R)
                        (R = R0))
     (R = R0).

pred try-arrows i:list (list lit), i:int, i:list int, i:list (pair lit (list lit)), i:option int,
  i:list int, o:res.
try-arrows _ _ _ _ _ [] stuck.
try-arrows Cs N Arr U G [I|A] R :- assigned U (pos I), !, try-arrows Cs N Arr U G A R.
try-arrows Cs N Arr U G [I|A] R :-
  intro-lits I Hs G1, rem1 I Arr Arr1,
  std.map Hs (h\u\ u = pr h [h]) HU, std.append HU U U1,
  prove Cs N Arr1 U1 G1 R1, R1 = valid D, !,
  std.filter D (k\ not (std.mem! Hs k)) D1,
  prove Cs N Arr [pr (pos I) D1|U] G R.
try-arrows Cs N Arr U G [_|A] R :- try-arrows Cs N Arr U G A R.

pred csize i:list nd, o:int.
csize Ns S :- std.fold Ns 0 (n\a\b\ sigma K\ children-size n K, b is a + K + 1) S.

pred children-size i:nd, o:int.
children-size (nand L) K :- !, std.length L K.
children-size (nor L) K :- !, std.length L K.
children-size (nimp L _) K :- !, std.length L K0, K is K0 + 1.
children-size _ 0.

pred scout i:list nd, i:int, o:res.
scout Ns G R :-
  table 0 Ns [] Tab, Tab => (
    intro-lits G Hs G1,
    if (G1 = some Rg) (std.append Hs [neg Rg] Todo) (Todo = Hs),
    if (G1 = none) (Cl = tt) (Cl = ff),
    std.length Todo LT, csize Ns CS, F1 is LT + 2 * CS,
    clausify Cl F1 [] Todo [] [] Cs Arr,
    std.length Ns NN, F2 is 2 * NN + 1,
    std.map Hs (h\u\ u = pr h []) U,
    prove Cs F2 Arr U G1 R).

solve (goal _ _ {{ itp_goal _ _ lp:T lp:NT _ }} _ _ as Gl) [seal Gl] :-
  elems T Ts, std.map Ts node Ns, term->nat NT G,
  scout Ns G R,
  if (R = valid []) (coq.say "scout: valid")
  (if (R = valid D) (coq.say "scout: valid with" D) (coq.say "scout:" R)).

}}.

(* [mitauto_scout]: reads the goal and prints the answer of the scout; the
   goal is left as it is. *)
Tactic Notation "mitauto_scout" := elpi mitauto read; elpi mitauto_scout.

(* The tiny example: the scout says valid. *)
Goal forall a b c : Prop, (a -> b /\ c) -> b \/ (a -> c).
Proof. intros. mitauto_scout. Abort.

(* Peirce's law: the scout is stuck. *)
Goal forall a b : Prop, ((a -> b) -> a) -> a.
Proof. intros. mitauto_scout. Abort.

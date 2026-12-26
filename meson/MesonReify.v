(* The Elpi database [meson.db] of [meson], [meson [..]] (MesonFO.v),
   [imeson] (IMeson.v) and [imeson_conn] (IMesonConn.v): tags,
   reification, clausal form, model elimination, decidable atoms.  Nothing
   in this file is trusted.  No axiom is loaded here (see MesonCore.v):
   [imeson] must not load [Classical_Prop].

   Interface, the main predicates the tactics use:
   - the tags: [with-tags], and the settings it gives: [views-on],
     [conv-unify], [eq-on], [term-size-limit], [unfold-ok];
   - the goal: [goal-premises], [reify-goal], [atom-lists], [reify],
     [connective], [clausal-form], [unfold-head], [unfold-connective],
     [beta], [with-shared], [shared-modes];
   - the search: [clause-rules], [search], [cache-by-budget]; [refute]
     and [extension] are extended by MesonFO.v (unification);
   - the budget: [step], [with-budget], [search-failed], [quiet-failure];
   - the decidable atoms: [dec-witness], [all-dec], [decidable-atoms];
   - Rocq terms: [nat], [int], [list], [rocq-seq], and [read-fm] (the
     formula of [MesonLJ.flat]);
   - the Ltac [meson_close]. *)

From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrbool seq.
From Meson Require Export MesonCore MesonDec.

(* Tags, written before the lemma list, change one call (README, "Tags"):
   [nounfold] (no constant unfolded to expose a product; [unfold c1 .. cn]:
   only these), [noviews] ([reflect P b] not read as [P <-> b]), [noconv]
   (atoms compared up to α, not by Rocq's unification), [noeq] (in
   [meson [..]], no second search with the equality axioms), [prep M]
   (in [meson [..]], when the preprocessor prep/ is called: [never],
   [fallback], [last] (default), [first]; [noprep] is [prep never]), [budget N]
   (the inference steps of a search, default 5000; Rocq's [timeout] can be
   lost inside Rocq's unification), [size N] (in [meson [..]], an atom
   with more than N nodes is not refuted, default 2000), [time N] (the
   searches fail after N seconds; unlike Rocq's [timeout], it is not lost). *)
Elpi Db meson.db lp:{{

% The settings of a call: the constants that may be unfolded, views,
% conversion, equality, budget, term size.  [the-settings S] is assumed by
% [with-tags].
data unfolding.
symb unfold-all : unfolding.
symb unfold-none : unfolding.
symb unfold-only : list constant -> unfolding.

data settings.
symb settings : unfolding -> bool -> bool -> bool -> int -> int -> settings.

pred the-settings -> settings.

% [read-tags Args S0 S Rest]: S is S0 changed by the tags at the start of
% the arguments Args (strings, and the integer after "budget" or "size"),
% Rest the other arguments.
pred read-tags list argument, settings -> settings, list argument.
read-tags [str "nounfold"|As] (settings _ V C E B Z) S R :- !,
  read-tags As (settings unfold-none V C E B Z) S R.
read-tags [str "unfold"|As] (settings _ V C E B Z) S R :- !,
  unfold-names As Cs As1, read-tags As1 (settings (unfold-only Cs) V C E B Z) S R.
read-tags [str "noviews"|As] (settings U _ C E B Z) S R :- !,
  read-tags As (settings U ff C E B Z) S R.
read-tags [str "noconv"|As] (settings U V _ E B Z) S R :- !,
  read-tags As (settings U V ff E B Z) S R.
read-tags [str "noeq"|As] (settings U V C _ B Z) S R :- !,
  read-tags As (settings U V C ff B Z) S R.
read-tags [str "budget", int B|As] (settings U V C E _ Z) S R :- !,
  read-tags As (settings U V C E B Z) S R.
read-tags [str "size", int Z|As] (settings U V C E B _) S R :- !,
  read-tags As (settings U V C E B Z) S R.
read-tags [str T|_] _ _ _ :- !, coq.ltac.fail _ "meson: unknown tag" T.
read-tags As S S As.

% [unfold-names Args Cs Rest]: the constants named after the tag [unfold].
pred unfold-names list argument -> list constant, list argument.
unfold-names [str N|As] [C|Cs] R :-
  not (std.mem! ["nounfold", "unfold", "noviews", "noconv", "noeq", "noprep", "prep", "early", "budget", "size", "time"] N), !,
  if (coq.locate N (const C)) true (coq.ltac.fail _ "meson: unfold:" N "is not a constant"),
  unfold-names As Cs R.
unfold-names As [] As.

% [with-tags Args P Rest]: P with the settings given by the tags of Args
% (by default, everything on, a budget of 5000 and a term size of 2000),
% Rest the other arguments.
pred with-tags list argument, (pred) -> list argument.
with-tags Args P Rest :- fact-tags Args Args1 Ds,
  read-tags Args1 (settings unfold-all tt tt tt 5000 2000) S Rest, [the-settings S|Ds] ==> P.

% [fact-tags Args Args1 Ds]: Args1 is Args without the tags read as facts
% Ds: [time N] ([deadline D], D the time N seconds from now), [prep M]
% and [noprep], that is [prep never] ([prep-mode M]), [early]
% ([early-attempt]).
pred fact-tags list argument -> list argument, list (pred).
fact-tags [str "time", int N|As] Bs [deadline D|Ds] :- !,
  gettimeofday T, D is T + int_to_real N, fact-tags As Bs Ds.
fact-tags [str "prep", str M|As] Bs [prep-mode M|Ds] :-
  std.mem! ["never", "fallback", "last", "first"] M, !, fact-tags As Bs Ds.
fact-tags [str "prep"|_] _ _ :- !,
  coq.ltac.fail _ "meson: prep: give one of never, fallback, last, first".
fact-tags [str "noprep"|As] Bs [prep-mode "never"|Ds] :- !, fact-tags As Bs Ds.
fact-tags [str "early"|As] Bs [early-attempt|Ds] :- !, fact-tags As Bs Ds.
fact-tags [A|As] [A|Bs] Ds :- !, fact-tags As Bs Ds.
fact-tags [] [] [].

% [prep-mode M]: when [meson [..]] calls the preprocessor (prep/, read
% in MesonFO.v; tag [prep M]): [never]; [fallback], at each call, only
% after the problem as given fails; [first], at each call, before the
% first search; [last] (the default), as [fallback] in the last attempt
% of a tactic, as [never] in an earlier attempt (tag [early]: the first
% attempt of [rw_meson], on the goal not rewritten).
pred prep-mode o:string.
prep-mode "last".

% [early-attempt]: the call is not the last attempt of the tactic (tag
% [early]).
pred early-attempt.

% [deadline D]: the searches fail after the time D (tag [time N]): Rocq's
% [timeout] is lost when it fires inside Rocq's unification (a catch-all
% [with _] of pretyping/evarconv.ml, bench/BOOSTFIX.md), and the
% searches then go on.
pred deadline -> float.

pred conv-unify.
conv-unify :- the-settings (settings _ _ tt _ _ _).

pred views-on.
views-on :- the-settings (settings _ tt _ _ _ _).

pred eq-on.
eq-on :- the-settings (settings _ _ _ tt _ _).

pred term-size-limit -> int.
term-size-limit Z :- the-settings (settings _ _ _ _ _ Z).

pred unfold-ok constant.
unfold-ok C :- the-settings (settings U _ _ _ _ _), unfold-allowed U C.

pred unfold-allowed unfolding, constant.
unfold-allowed unfold-all _.
unfold-allowed (unfold-only Cs) C :- std.mem! Cs C.

% The budget: [budget-limit L], assumed during a search, is the last step
% allowed; [step] counts one step and fails past it (new_int is not undone
% on backtracking).
pred budget-limit -> int.

% [number K Xs Ps]: the elements of Xs paired with their rank, from K.
pred number int, list A -> list (pair int A).
number _ [] [].
number K [X|Xs] [pr K X|R] :- K1 is K + 1, number K1 Xs R.

pred budget-init -> int.
budget-init L :- the-settings (settings _ _ _ _ B _), new_int N, L is N + B.

pred step.
step :- new_int N, budget-limit L, N =< L, in-time N.

% [in-time N]: every 256 steps, the deadline, if any, is not passed.
pred in-time int.
in-time N :- not (N mod 256 = 0), !.
in-time _ :- not (deadline _), !.
in-time _ :- deadline D, gettimeofday T, T =< D.

pred is-prop term.
is-prop A :- coq.typecheck A {{ Prop }} ok.

% [unfold-head T T1]: T1 is the head normal form of T, whose head is a
% β-redex or a constant that may be unfolded (tags nounfold, unfold),
% then β-normalized ([beta]): δ for the constants allowed, β, ι for
% [match], ζ, no fixpoint, and the connectives of [reify] kept folded.
% It is conversion: the proofs do not change, Rocq checks it.
pred unfold-head term -> term.
unfold-head T T1 :-
  unfoldable-head T, the-settings (settings U _ _ _ _ _), unfold-red U T T0,
  not (T0 == T), beta T0 T1.

pred unfoldable-head term.
unfoldable-head (app [fun _ _ _|_]) :- !.
unfoldable-head T :- head-const T C, unfold-ok C, not (connective-const C).

pred head-args term -> list term.
head-args (app [_|As]) As :- !.
head-args _ [].

pred head-const term -> constant.
head-const (global (const C)) C.
head-const (app [global (const C)|_]) C.

% The constants of the connectives (never unfolded).
pred connective-consts -> list constant.
connective-consts Cs :-
  std.map [{{ is_true }}, {{ not }}, {{ iff }}, {{ negb }}, {{ andb }}, {{ orb }}, {{ implb }}]
    (t\ c\ t = global (const c)) Cs.

pred connective-const constant.
connective-const C :- connective-consts Cs, std.mem! Cs C.

% [unfold-red U T T1]: the head reduction of [unfold-head] for the
% unfolding U.  Without [unfold-all], the head constant, while it is
% allowed, is unfolded and the result reduced by β, ι and ζ (Rocq's
% reduction flags cannot unfold a finite set of constants only).
pred unfold-red unfolding, term -> term.
unfold-red unfold-all T T1 :- !,
  std.map {connective-consts} (c\ f\ f = coq.redflags.const c) Off,
  coq.redflags.sub coq.redflags.all [coq.redflags.fix, coq.redflags.cofix|Off] Fl,
  @redflags! Fl ==> coq.reduction.lazy.whd T T1.
unfold-red U T T1 :-
  if (head-const T C) (unfold-allowed U C, coq.env.const C (some Bo) _,
                       coq.mk-app Bo {head-args T} T0)
     (T0 = T),
  coq.redflags.sub coq.redflags.betaiotazeta [coq.redflags.fix, coq.redflags.cofix] Fl,
  (@redflags! Fl ==> coq.reduction.lazy.whd T0 T2),
  if (not (T2 == T), unfold-red U T2 T3) (T1 = T3) (T1 = T2).

% [beta T R]: R is T with its applications flattened and β-reduced (by
% [coq.mk-app]); Rocq's reductions would also change other parts of T.
pred beta term -> term.
beta T R :-
  (pi H As B H1 As1 B1\ copy (app [H|As]) B :- !,
     copy H H1, std.map As copy As1, coq.mk-app H1 As1 B1,
     if (H1 = fun _ _ _) (copy B1 B) (B = B1)) ==> copy T R.

% [unfold-connective B T T1]: T (a proposition when B = ff, a boolean when
% B = tt) unfolds by [unfold-head] to T1, whose head is a connective of
% [reify] at level B: [relU r1 r2 x y] is [r1 x y || r2 x y].  A constant
% that heads atoms of two statements of the problem ([shared-head], set by
% [with-shared]) is not unfolded in a first search.  Its atoms may connect
% as they are, and unfolding them then only adds literals that use up the
% budget (pnat, is_transversal in the bench).
pred unfold-connective bool, term -> term.
unfold-connective B T T1 :-
  not (head-const T C, shared-head C), unfold-head T T1, connective B T1 _ _, !.

pred shared-head -> constant.

% [shared-modes Ss Ms]: [[shared-head C, ..], []] for the constants C that
% head atoms unfolding to a connective in at least two of the statements
% Ss, [[]] if there is none.
pred shared-modes list term -> list (list (pred)).
shared-modes Ss Ms :-
  std.map Ss (s\ hs\ heads-of ff s [] hs) Hss,
  std.fold Hss (pr [] []) (hs\ p0\ p\ std.fold hs p0 seen p) (pr _ Shared),
  std.map Shared (c\ h\ h = shared-head c) Hs,
  if (Shared = []) (Ms = [[]]) (Ms = [Hs, []]).

% [seen C (pr Once Twice) P]: P adds C to the constants met once (Once) or
% at least twice (Twice).
pred seen constant, pair (list constant) (list constant) -> pair (list constant) (list constant).
seen C (pr O T) (pr O T) :- std.mem! T C, !.
seen C (pr O T) (pr O [C|T]) :- std.mem! O C, !.
seen C (pr O T) (pr [C|O] T).

% [with-shared Ss P]: P in the first mode of [shared-modes Ss]; if this
% fails, P.
pred with-shared list term, (pred).
with-shared Ss P :- shared-modes Ss Ms,
  if (Ms = [Hs, _]) (if ([quiet-failure|Hs] ==> P) true P) P.

% [heads-of B T Cs0 Cs]: Cs is Cs0 with the head constants of the atoms of
% T (level B, as in [reify]) that unfold to a connective, each once (the
% other atoms are the same in both modes of [shared-modes]).
pred heads-of bool, term, list constant -> list constant.
heads-of B T C0 C :- connective B T _ Ss, !,
  std.fold Ss C0 (s\ c0\ c\ sigma B1 T1\ s = sub B1 T1 _, heads-of B1 T1 c0 c) C.
heads-of _ (prod N T F) C0 C :- !, @pi-decl N T x\ heads-of ff (F x) C0 C.
heads-of B T C0 C :- head-const T H, not (std.mem! C0 H), unfold-connective B T _, !, C = [H|C0].
heads-of _ _ C C.

% [goal-premises Ctx G P Xs Ts]: P is the goal G with the hypotheses of
% Ctx in Prop as premises, Xs their proofs and Ts their statements.
pred goal-premises list (pred), term -> term, list term, list term.
goal-premises Ctx G P Xs Ts :-
  std.map-filter {std.rev Ctx} (d\ h\ sigma X T\ d = decl X _ T, is-prop T, h = pr X T) Hs,
  std.unzip Hs Xs Ts, std.fold-right Ts G (t\ g\ p\ p = prod `_` t (_\ g)) P.

pred nat int -> term.
nat 0 {{ O }} :- !.
nat N {{ S lp:T }} :- M is N - 1, nat M T.

pred int term -> int.
int {{ O }} 0.
int {{ S lp:T }} N :- int T M, N is M + 1.

pred list term -> list term.
list {{ [::] }} [].
list {{ lp:X :: lp:Xs }} [X|L] :- list Xs L.

% Reification into [form] (MesonCore.v).  [connective B T F Ss]: T is a
% connective of Prop (B = ff) or of bool (B = tt, inside [is_true]), read
% as F; the holes of F are the readings of the subterms Ss.  [~ A] and
% [A <-> B] are read through their definitions.
data sub.
symb sub : bool -> term -> term -> sub.

pred connective bool, term -> term, list sub.
connective ff {{ True }} {{ FTop }} [].
connective ff {{ False }} {{ FBot }} [].
connective ff {{ lp:P /\ lp:Q }} {{ FAnd lp:FP lp:FQ }} [sub ff P FP, sub ff Q FQ].
connective ff {{ lp:P \/ lp:Q }} {{ FOr lp:FP lp:FQ }} [sub ff P FP, sub ff Q FQ].
connective ff {{ ~ lp:P }} {{ FImp lp:FP FBot }} [sub ff P FP].
connective ff {{ lp:P <-> lp:Q }} {{ FAnd (FImp lp:FP lp:FQ) (FImp lp:FQ lp:FP) }}
  [sub ff P FP, sub ff Q FQ].
connective ff (prod _ P (_\ Q)) {{ FImp lp:FP lp:FQ }} [sub ff P FP, sub ff Q FQ] :- is-prop P.
connective ff {{ is_true lp:E }} {{ FBool lp:F }} [sub tt E F].
connective tt {{ true }} {{ FTop }} [].
connective tt {{ false }} {{ FBot }} [].
connective tt {{ lp:P && lp:Q }} {{ FAnd lp:FP lp:FQ }} [sub tt P FP, sub tt Q FQ].
connective tt {{ lp:P || lp:Q }} {{ FOr lp:FP lp:FQ }} [sub tt P FP, sub tt Q FQ].
connective tt {{ lp:P ==> lp:Q }} {{ FImp lp:FP lp:FQ }} [sub tt P FP, sub tt Q FQ].
connective tt {{ ~~ lp:P }} {{ FImp lp:FP FBot }} [sub tt P FP].

% [reify B T A0 F A]: F is the formula of T at level B; A0 holds the atoms
% met so far (propositions, booleans), A adds those of T.  An atom that
% unfolds to a connective is read through its unfolding ([unfold-connective]).
pred reify bool, term, pair (list term) (list term) -> term, pair (list term) (list term).
reify B T A0 F A :- connective B T F Ss, !, std.fold Ss A0 reify-sub A.
reify B T A0 F A :- unfold-connective B T T1, !, reify B T1 A0 F A.
reify ff P (pr Ps Bs) {{ FAtom lp:I }} (pr Ps1 Bs) :- atom P Ps 0 N Ps1, nat N I.
reify tt E (pr Ps Bs) {{ FAtom lp:I }} (pr Ps Bs1) :- atom E Bs 0 N Bs1, nat N I.

pred reify-sub sub, pair (list term) (list term) -> pair (list term) (list term).
reify-sub (sub B T F) A0 A :- reify B T A0 F A.

% [atom P A0 K N A]: N is K plus the position of P in A0, A is A0 with P
% added at the end if it is not there (Rocq checks the conversion).
pred atom term, list term, int -> int, list term.
atom P [] N N [P].
atom P [Q|A] N N [Q|A] :- same-atom P Q, !.
atom P [Q|A0] K N [Q|A] :- K1 is K + 1, atom P A0 K1 N A.

pred same-atom term, term.
same-atom P Q :- P == Q, !.
same-atom P Q :- conv-unify, coq.unify-eq P Q ok.

% Literals of the search: a sign and an atom (a term).
data lit.
symb pos, neg : term -> lit.

pred compl lit -> lit.
compl (pos A) (neg A).
compl (neg A) (pos A).

pred same lit, lit.
same (pos A) (pos B) :- A == B.
same (neg A) (neg B) :- A == B.

% [clausal-form P Pol F Atoms Cs]: F is the formula of P, Cs the clauses
% [cnf false Pol F] (of P when Pol is true, of ~ P else), computed by Rocq,
% so that the search uses the clauses of the checker.
pred clausal-form term, term -> term, pair (list term) (list term), list (list lit).
clausal-form P Pol F (pr Ps Bs) Cs :-
  reify ff P (pr [] []) F (pr Ps Bs),
  coq.reduction.vm.norm {{ cnf false lp:Pol lp:F }} _ Cls,
  std.map {list Cls} (c\ r\ std.map {list c} (read-lit Ps Bs) r) Cs.

% The literal [(s, k)] of MesonCore.v: atom k./2 of Ps (k even) or Bs (k odd).
pred read-lit list term, list term, term -> lit.
read-lit Ps Bs {{ (lp:S, lp:N) }} L :-
  int N K, I is K div 2,
  if (0 is K mod 2) (std.nth I Ps A) (std.nth I Bs A),
  if (S = {{ true }}) (L = pos A) (L = neg A).

% Model elimination, after Harrison, Handbook of Practical Logic and
% Automated Reasoning, section 3.15 (mexpand, mexpands, puremeson) and HOL
% Light's meson.ml, as a connection tableau.  The clauses are rules
% (contrapositives): [contra M I R] for a clause with the literal M and
% the other literals R, [start-rule I C] for a clause C with negative
% literals only; I says where the clause comes from (each level has its
% own [inst]).
data inst.
data tab.
symb red : tab.
symb ext : inst -> list tab -> tab.

:index(2)
pred contra -> lit, inst, list lit.
pred start-rule -> inst, list lit.

pred clause-rules inst, list lit -> list (pred).
clause-rules I C Rs :-
  contras I [] C Ext,
  if (std.forall C (l\ sigma A\ l = neg A)) (Rs = [start-rule I C|Ext]) (Rs = Ext).

% [contras I Before After Rs]: the rules for the literals of After.
pred contras inst, list lit, list lit -> list (pred).
contras _ _ [] [].
contras I B [M|A] [contra M I R|Rs] :- std.append {std.rev B} A R, contras I [M|B] A Rs.

% [refute L P Q N0 N T]: T refutes the literal L under the path P (the
% ancestors); Q is P with the complements of the lemmas, the literals
% refuted at the left of L (as in leanCoP); N0 is the number of subgoals
% that may still be created, N what is left.  Reduction is tried first;
% a rule is not used when one of its new subgoals is on the path
% (repetition check, checkan in meson.ml).
pred refute lit, list lit, list lit, int -> int, tab.
:name "refute:reduction"
refute L _ Q N N red :- step, compl L C, std.exists Q (same C), !.
:name "refute:extension"
refute L P Q N0 N (ext I Ts) :-
  compl L C, extension C I R, step,
  N1 is N0 - {std.length R}, N1 >= 0,
  not (std.exists R (r\ std.exists [L|P] (same r))),
  refute-all R [L|P] [L|Q] N1 N Ts.

pred extension lit -> inst, list lit.
extension C I R :- contra C I R.

% [refute-all Ls P Q N0 N Ts]: Ts refute the literals Ls.  With
% [cache-by-budget] (ground clauses), on backtracking a new solution is
% kept only if it leaves more budget than the previous ones: the rest of
% the search depends only on the budget (cacheconts in meson.ml, which
% also compares the instantiations).
pred cache-by-budget.

pred refute-all list lit, list lit, list lit, int -> int, list tab.
refute-all Ls P Q N0 N Ts :- cache-by-budget, !,
  new_safe S, refute-list Ls P Q N0 N Ts, better S N.
refute-all Ls P Q N0 N Ts :- refute-list Ls P Q N0 N Ts.

pred better safe, int.
better S N :- open_safe S Ns, std.forall Ns (m\ m < N), stash_in_safe S N.

% [refute-list]: the budget is split between the two halves of Ls
% (Harrison's divide and conquer, mexpands); the second try skips the
% cases covered by the first one.
pred refute-list list lit, list lit, list lit, int -> int, list tab.
refute-list [] _ _ N N [] :- !.
refute-list [L] P Q N0 N [T] :- !, refute L P Q N0 N T.
refute-list Ls P Q N0 N Ts :-
  M is {std.length Ls} div 2, std.split-at M Ls Ls1 Ls2,
  N1 is N0 div 2, N2 is N0 - N1,
  ((refute-all Ls1 P Q N1 R T1, B is N2 + R,
    refute-all Ls2 P {std.append {std.map Ls1 compl} Q} B N T2);
   (refute-all Ls2 P Q N1 R T2, B is N2 + R, refute-list Ls1 P Q B N T1, B - N > N1)),
  std.append T1 T2 Ts.

% Start from a clause with negative literals only (Harrison's goal False).
pred start int -> tab.
start N (ext I Ts) :-
  start-rule I C, N1 is N - {std.length C}, N1 >= 0,
  refute-all C [] [] N1 _ Ts.

% Iterative deepening on the number of subgoals; [Ok T] accepts the
% tableau T (else the search goes on).  It stops when the budget is used
% up: the deeper levels would only enumerate the first extensions, each
% failing at [step] (with Rocq's unification, this took seconds).
pred max-depth -> int.
max-depth 100.

pred deepen int, (pred tab) -> tab.
deepen N Ok T :- start N T, Ok T, !.
deepen N Ok T :- max-depth M, N < M, step, N1 is N + 1, deepen N1 Ok T.

% [search Rules Ok T]: T is a tableau accepted by Ok, with the clauses
% given as Rules.  On failure the tactic fails with a message, or the
% predicate fails under [quiet-failure].
pred quiet-failure.

pred search list (pred), (pred tab) -> tab.
search Rules Ok T :-
  with-budget (Rules ==> deepen 0 Ok T)
    (search-failed "meson" (max-depth M, coq.ltac.fail _ "meson: no proof found up to depth" M)).

% [with-budget P Fail]: P with the budget of the tags ([budget-limit]); if
% P fails, Fail, with the same budget (so that [search-failed] can tell
% whether it is used up).
pred with-budget (pred), (pred).
with-budget P Fail :- budget-init L, if (budget-limit L ==> P) true (budget-limit L ==> Fail).

% [search-failed Who NoProof]: the tactic Who fails, because of the time
% limit, of the budget, or else with NoProof (its message); under
% [quiet-failure] the predicate fails, with no message.
pred search-failed string, (pred).
search-failed _ _ :- quiet-failure, !, fail.
search-failed Who _ :- deadline D, gettimeofday T, T > D, !,
  Msg is Who ^ ": time limit reached", coq.ltac.fail _ Msg.
search-failed Who _ :- new_int N, budget-limit L, N > L, !,
  the-settings (settings _ _ _ _ B _),
  Msg is Who ^ ": search budget exhausted, budget", coq.ltac.fail _ Msg B.
search-failed _ NoProof :- NoProof.


pred rocq-seq term, list term -> term.
rocq-seq T L S :- std.fold-right L {{ @nil lp:T }} (a\ l\ r\ r = {{ @cons lp:T lp:a lp:l }}) S.

% [reify-goal Ctx G F Env Benv Ps Bs Xs]: F is the formula of the goal G
% with the hypotheses Xs of Ctx in Prop as premises, Ps and Bs its atoms
% (propositions, booleans), Env and Benv their Rocq lists.
pred reify-goal list (pred), term -> term, term, term, list term, list term, list term.
reify-goal Ctx G F Env Benv Ps Bs Xs :-
  goal-premises Ctx G P Xs _, reify ff P (pr [] []) F (pr Ps Bs), atom-lists Ps Bs Env Benv.

% [atom-lists Ps Bs Env Benv]: Env and Benv are the Rocq lists of the atoms
% Ps (propositions) and Bs (booleans), the environments of [MesonCore.fsem].
pred atom-lists list term, list term -> term, term.
atom-lists Ps Bs Env Benv :- rocq-seq {{ Prop }} Ps Env, rocq-seq {{ bool }} Bs Benv.

% [dec-witness P W]: W is a proof of [P \/ ~ P] given by an instance of
% [MesonDec P] (type class resolution); fails when there is none.
pred dec-witness term -> term.
dec-witness P W :-
  coq.elaborate-skeleton {{ @mdec lp:P _ }} _ W ok, ground_term W.

% [dec-atoms K Ts Ks Ws]: Ks are the codes of the decidable terms of Ts
% (codes K, K + 2, .., as in [MesonCore.atom]), Ws their witnesses.
pred dec-atoms int, list term -> list int, list term.
dec-atoms _ [] [] [].
dec-atoms K [T|Ts] Ks Ws :-
  K2 is K + 2, dec-atoms K2 Ts Ks1 Ws1,
  if (dec-witness T W) (Ks = [K|Ks1], Ws = [W|Ws1]) (Ks = Ks1, Ws = Ws1).

% [all-dec Ws W]: W proves [MesonCore.all_dec] from the witnesses Ws.
pred all-dec list term -> term.
all-dec [] {{ I }}.
all-dec [W|Ws] {{ conj lp:W lp:C }} :- all-dec Ws C.

% [decidable-atoms Ps Bs Ks DsT W]: Ks are the codes of the decidable atoms
% among Ps (propositions) and Bs (booleans, read as [is_true b]), DsT
% their Rocq list and W the proof of [all_dec] for them.
pred decidable-atoms list term, list term -> list int, term, term.
decidable-atoms Ps Bs Ks DsT W :-
  dec-atoms 0 Ps PKs PWs,
  dec-atoms 1 {std.map Bs (b\ t\ t = {{ is_true lp:b }})} BKs BWs,
  std.append PKs BKs Ks, std.append PWs BWs Ws, all-dec Ws W,
  std.map Ks nat KTs, rocq-seq {{ nat }} KTs DsT.

% Formulas read back from [MesonLJ.flat false f] by imeson and imeson_conn:
% atoms as their codes ([MesonCore.atom]), no [FBool].
data fm.
symb at : int -> fm.
symb top, bot : fm.
symb and, or, imp : fm -> fm -> fm.

pred read-fm term -> fm.
read-fm {{ FAtom lp:N }} (at K) :- int N K.
read-fm {{ FTop }} top.
read-fm {{ FBot }} bot.
read-fm {{ FAnd lp:A lp:B }} (and FA FB) :- read-fm A FA, read-fm B FB.
read-fm {{ FOr lp:A lp:B }} (or FA FB) :- read-fm A FA, read-fm B FB.
read-fm {{ FImp lp:A lp:B }} (imp FA FB) :- read-fm A FA, read-fm B FB.

}}.

(* [meson_close m]: the end of the tactics meson, imeson, imeson_conn:
   the Elpi tactic [m] applies a soundness theorem to the goal, whose
   premise, a boolean check equal to [true], is then computed. *)
Ltac meson_close m := intros; m; vm_compute; reflexivity.

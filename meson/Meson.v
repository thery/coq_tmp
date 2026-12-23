(* The [meson] tactic: reification and proof search in Elpi, checking in
   Rocq by [MesonCore.meson_bool] or [MesonCore.meson_sound].  Nothing in
   this file is trusted.  The database [meson.db] (tags, reification,
   clausal form, model elimination) is shared with [meson [..]] (MesonFO.v). *)

From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrbool seq.
From Stdlib Require Import Classical_Prop.
From Meson Require Export MesonCore.

(* Tags, written before the lemma list, change one call (README, "Tags"):
   [nounfold] (no constant unfolded to expose a product; [unfold c1 .. cn]:
   only these), [noviews] ([reflect P b] not read as [P <-> b]), [noconv]
   (atoms compared up to α, not by Rocq's unification), [noeq] (in
   [meson [..]], no second search with the equality axioms), [budget N]
   (the inference steps of a search, default 5000; Rocq's [timeout] can be
   lost inside Rocq's unification), [size N] (in [meson [..]], an atom
   with more than N nodes is not refuted, default 2000), [time N] (the
   searches fail after N seconds; unlike Rocq's [timeout], it is not lost). *)
Elpi Db meson.db lp:{{

% The settings of a call: the constants that may be unfolded, views,
% conversion, equality, budget, term size.  [the-settings S] is assumed by
% [with-tags].
kind unfolding type.
type unfold-all unfolding.
type unfold-none unfolding.
type unfold-only list constant -> unfolding.

kind settings type.
type settings unfolding -> bool -> bool -> bool -> int -> int -> settings.

pred the-settings o:settings.

% [read-tags Args S0 S Rest]: S is S0 changed by the tags at the start of
% the arguments Args (strings, and the integer after "budget" or "size"),
% Rest the other arguments.
pred read-tags i:list argument, i:settings, o:settings, o:list argument.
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
pred unfold-names i:list argument, o:list constant, o:list argument.
unfold-names [str N|As] [C|Cs] R :-
  not (std.mem! ["nounfold", "unfold", "noviews", "noconv", "noeq", "budget", "size", "time"] N), !,
  if (coq.locate N (const C)) true (coq.ltac.fail _ "meson: unfold:" N "is not a constant"),
  unfold-names As Cs R.
unfold-names As [] As.

% [with-tags Args Rest P]: P with the settings given by the tags of Args
% (by default, everything on, a budget of 5000 and a term size of 2000),
% Rest the other arguments.
pred with-tags i:list argument, o:list argument, i:prop.
with-tags Args Rest P :- time-tag Args Args1 Ds,
  read-tags Args1 (settings unfold-all tt tt tt 5000 2000) S Rest, [the-settings S|Ds] => P.

% [time-tag Args Args1 Ds]: Args1 is Args without the tag [time N], and Ds
% is [deadline D] for the time D, N seconds from now, when it is given.
pred time-tag i:list argument, o:list argument, o:list prop.
time-tag [str "time", int N|As] As [deadline D] :- !, gettimeofday T, D is T + int_to_real N.
time-tag [A|As] [A|Bs] Ds :- !, time-tag As Bs Ds.
time-tag [] [] [].

% [deadline D]: the searches fail after the time D (tag [time N]): Rocq's
% [timeout] is lost when it fires inside Rocq's unification (a catch-all
% [with _] of pretyping/evarconv.ml, bench/BOOSTFIX.md), and the
% searches then go on.
pred deadline o:float.

pred conv-unify.
conv-unify :- the-settings (settings _ _ tt _ _ _).

pred views-on.
views-on :- the-settings (settings _ tt _ _ _ _).

pred eq-on.
eq-on :- the-settings (settings _ _ _ tt _ _).

pred term-size-limit o:int.
term-size-limit Z :- the-settings (settings _ _ _ _ _ Z).

pred unfold-ok i:constant.
unfold-ok C :- the-settings (settings U _ _ _ _ _), unfold-allowed U C.

pred unfold-allowed i:unfolding, i:constant.
unfold-allowed unfold-all _.
unfold-allowed (unfold-only Cs) C :- std.mem! Cs C.

% The budget: [budget-limit L], assumed during a search, is the last step
% allowed; [step] counts one step and fails past it (new_int is not undone
% on backtracking).
pred budget-limit o:int.

% [number K Xs Ps]: the elements of Xs paired with their rank, from K.
pred number i:int, i:list A, o:list (pair int A).
number _ [] [].
number K [X|Xs] [pr K X|R] :- K1 is K + 1, number K1 Xs R.

pred budget-init o:int.
budget-init L :- the-settings (settings _ _ _ _ B _), new_int N, L is N + B.

pred step.
step :- new_int N, budget-limit L, N =< L, in-time N.

% [in-time N]: every 256 steps, the deadline, if any, is not passed.
pred in-time i:int.
in-time N :- not (N mod 256 = 0), !.
in-time _ :- not (deadline _), !.
in-time _ :- deadline D, gettimeofday T, T =< D.

pred is-prop i:term.
is-prop A :- coq.typecheck A {{ Prop }} ok.

% [unfold-head T T1]: T1 is the head normal form of T, whose head is a
% β-redex or a constant that may be unfolded (tags nounfold, unfold),
% then β-normalized ([beta]): δ for the constants allowed, β, ι for
% [match], ζ, no fixpoint, and the connectives of [reify] kept folded.
% It is conversion: the proofs do not change, Rocq checks it.
pred unfold-head i:term, o:term.
unfold-head T T1 :-
  unfoldable-head T, the-settings (settings U _ _ _ _ _), unfold-red U T T0,
  not (T0 == T), beta T0 T1.

pred unfoldable-head i:term.
unfoldable-head (app [fun _ _ _|_]) :- !.
unfoldable-head T :- head-const T C, unfold-ok C, not (connective-const C).

pred head-args i:term, o:list term.
head-args (app [_|As]) As :- !.
head-args _ [].

pred head-const i:term, o:constant.
head-const (global (const C)) C.
head-const (app [global (const C)|_]) C.

% The constants of the connectives (never unfolded).
pred connective-consts o:list constant.
connective-consts Cs :-
  std.map [{{ is_true }}, {{ not }}, {{ iff }}, {{ negb }}, {{ andb }}, {{ orb }}, {{ implb }}]
    (t\ c\ t = global (const c)) Cs.

pred connective-const i:constant.
connective-const C :- connective-consts Cs, std.mem! Cs C.

% [unfold-red U T T1]: the head reduction of [unfold-head] for the
% unfolding U.  Without [unfold-all], the head constant, while it is
% allowed, is unfolded and the result reduced by β, ι and ζ (Rocq's
% reduction flags cannot unfold a finite set of constants only).
pred unfold-red i:unfolding, i:term, o:term.
unfold-red unfold-all T T1 :- !,
  std.map {connective-consts} (c\ f\ f = coq.redflags.const c) Off,
  coq.redflags.sub coq.redflags.all [coq.redflags.fix, coq.redflags.cofix|Off] Fl,
  @redflags! Fl => coq.reduction.lazy.whd T T1.
unfold-red U T T1 :-
  if (head-const T C) (unfold-allowed U C, coq.env.const C (some Bo) _,
                       coq.mk-app Bo {head-args T} T0)
     (T0 = T),
  coq.redflags.sub coq.redflags.betaiotazeta [coq.redflags.fix, coq.redflags.cofix] Fl,
  (@redflags! Fl => coq.reduction.lazy.whd T0 T2),
  if (not (T2 == T), unfold-red U T2 T3) (T1 = T3) (T1 = T2).

% [beta T R]: R is T with its applications flattened and β-reduced (by
% [coq.mk-app]); Rocq's reductions would also change other parts of T.
pred beta i:term, o:term.
beta T R :-
  (pi H As B H1 As1 B1\ copy (app [H|As]) B :- !,
     copy H H1, std.map As copy As1, coq.mk-app H1 As1 B1,
     if (H1 = fun _ _ _) (copy B1 B) (B = B1)) => copy T R.

% [unfold-connective B T T1]: T (a proposition when B = ff, a boolean when
% B = tt) unfolds by [unfold-head] to T1, whose head is a connective of
% [reify] at level B: [relU r1 r2 x y] is [r1 x y || r2 x y].  A constant
% that heads atoms of two statements of the problem ([shared-head], set by
% [with-shared]) is not unfolded in a first search.  Its atoms may connect
% as they are, and unfolding them then only adds literals that use up the
% budget (pnat, is_transversal in the bench).
pred unfold-connective i:bool, i:term, o:term.
unfold-connective B T T1 :-
  not (head-const T C, shared-head C), unfold-head T T1, connective B T1 _ _, !.

pred shared-head o:constant.

% [shared-modes Ss Ms]: [[shared-head C, ..], []] for the constants C that
% head atoms unfolding to a connective in at least two of the statements
% Ss, [[]] if there is none.
pred shared-modes i:list term, o:list (list prop).
shared-modes Ss Ms :-
  std.map Ss (s\ hs\ heads-of ff s [] hs) Hss,
  std.fold Hss (pr [] []) (hs\ p0\ p\ std.fold hs p0 seen p) (pr _ Shared),
  std.map Shared (c\ h\ h = shared-head c) Hs,
  if (Shared = []) (Ms = [[]]) (Ms = [Hs, []]).

% [seen C (pr Once Twice) P]: P adds C to the constants met once (Once) or
% at least twice (Twice).
pred seen i:constant, i:pair (list constant) (list constant), o:pair (list constant) (list constant).
seen C (pr O T) (pr O T) :- std.mem! T C, !.
seen C (pr O T) (pr O [C|T]) :- std.mem! O C, !.
seen C (pr O T) (pr [C|O] T).

% [with-shared Ss P]: P in the first mode of [shared-modes Ss]; if this
% fails, P.
pred with-shared i:list term, i:prop.
with-shared Ss P :- shared-modes Ss Ms,
  if (Ms = [Hs, _]) (if ([quiet-failure|Hs] => P) true P) P.

% [heads-of B T Cs0 Cs]: Cs is Cs0 with the head constants of the atoms of
% T (level B, as in [reify]) that unfold to a connective, each once (the
% other atoms are the same in both modes of [shared-modes]).
pred heads-of i:bool, i:term, i:list constant, o:list constant.
heads-of B T C0 C :- connective B T _ Ss, !,
  std.fold Ss C0 (s\ c0\ c\ sigma B1 T1\ s = sub B1 T1 _, heads-of B1 T1 c0 c) C.
heads-of _ (prod N T F) C0 C :- !, @pi-decl N T x\ heads-of ff (F x) C0 C.
heads-of B T C0 C :- head-const T H, not (std.mem! C0 H), unfold-connective B T _, !, C = [H|C0].
heads-of _ _ C C.

% [prop-hyps Ctx Hs]: the hypotheses of Ctx in Prop (proofs and statements).
pred prop-hyps i:list prop, o:list (pair term term).
prop-hyps Ctx Hs :- std.map-filter Ctx (d\ h\ sigma X T\ d = decl X _ T, is-prop T, h = pr X T) Hs.

pred nat i:int, o:term.
nat 0 {{ O }} :- !.
nat N {{ S lp:T }} :- M is N - 1, nat M T.

pred int i:term, o:int.
int {{ O }} 0.
int {{ S lp:T }} N :- int T M, N is M + 1.

pred list i:term, o:list term.
list {{ [::] }} [].
list {{ lp:X :: lp:Xs }} [X|L] :- list Xs L.

% Reification into [form] (MesonCore.v).  [connective B T F Ss]: T is a
% connective of Prop (B = ff) or of bool (B = tt, inside [is_true]), read
% as F; the holes of F are the readings of the subterms Ss.  [~ A] and
% [A <-> B] are read through their definitions.
kind sub type.
type sub bool -> term -> term -> sub.

pred connective i:bool, i:term, o:term, o:list sub.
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

% [reify B T F A0 A]: F is the formula of T at level B; A0 holds the atoms
% met so far (propositions, booleans), A adds those of T.  An atom that
% unfolds to a connective is read through its unfolding ([unfold-connective]).
pred reify i:bool, i:term, o:term, i:pair (list term) (list term), o:pair (list term) (list term).
reify B T F A0 A :- connective B T F Ss, !, std.fold Ss A0 reify-sub A.
reify B T F A0 A :- unfold-connective B T T1, !, reify B T1 F A0 A.
reify ff P {{ FAtom lp:I }} (pr Ps Bs) (pr Ps1 Bs) :- atom P Ps 0 N Ps1, nat N I.
reify tt E {{ FAtom lp:I }} (pr Ps Bs) (pr Ps Bs1) :- atom E Bs 0 N Bs1, nat N I.

pred reify-sub i:sub, i:pair (list term) (list term), o:pair (list term) (list term).
reify-sub (sub B T F) A0 A :- reify B T F A0 A.

% [atom P A0 K N A]: N is K plus the position of P in A0, A is A0 with P
% added at the end if it is not there (Rocq checks the conversion).
pred atom i:term, i:list term, i:int, o:int, o:list term.
atom P [] N N [P].
atom P [Q|A] N N [Q|A] :- same-atom P Q, !.
atom P [Q|A0] K N [Q|A] :- K1 is K + 1, atom P A0 K1 N A.

pred same-atom i:term, i:term.
same-atom P Q :- P == Q, !.
same-atom P Q :- conv-unify, coq.unify-eq P Q ok.

% Literals of the search: a sign and an atom (a term).
kind lit type.
type pos, neg term -> lit.

pred compl i:lit, o:lit.
compl (pos A) (neg A).
compl (neg A) (pos A).

pred same i:lit, i:lit.
same (pos A) (pos B) :- A == B.
same (neg A) (neg B) :- A == B.

% [clausal-form P Pol F Atoms Cs]: F is the formula of P, Cs the clauses
% [cnf false Pol F] (of P when Pol is true, of ~ P else), computed by Rocq,
% so that the search uses the clauses of the checker.
pred clausal-form i:term, i:term, o:term, o:pair (list term) (list term), o:list (list lit).
clausal-form P Pol F (pr Ps Bs) Cs :-
  reify ff P F (pr [] []) (pr Ps Bs),
  coq.reduction.vm.norm {{ cnf false lp:Pol lp:F }} _ Cls,
  std.map {list Cls} (c\ r\ std.map {list c} (read-lit Ps Bs) r) Cs.

% The literal [(s, k)] of MesonCore.v: atom k./2 of Ps (k even) or Bs (k odd).
pred read-lit i:list term, i:list term, i:term, o:lit.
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
kind inst type.
kind tab type.
type red tab.
type ext inst -> list tab -> tab.

:index(2)
pred contra o:lit, o:inst, o:list lit.
pred start-rule o:inst, o:list lit.

pred clause-rules i:inst, i:list lit, o:list prop.
clause-rules I C Rs :-
  contras I [] C Ext,
  if (std.forall C (l\ sigma A\ l = neg A)) (Rs = [start-rule I C|Ext]) (Rs = Ext).

% [contras I Before After Rs]: the rules for the literals of After.
pred contras i:inst, i:list lit, i:list lit, o:list prop.
contras _ _ [] [].
contras I B [M|A] [contra M I R|Rs] :- std.append {std.rev B} A R, contras I [M|B] A Rs.

% [refute L P Q N0 N T]: T refutes the literal L under the path P (the
% ancestors); Q is P with the complements of the lemmas, the literals
% refuted at the left of L (as in leanCoP); N0 is the number of subgoals
% that may still be created, N what is left.  Reduction is tried first;
% a rule is not used when one of its new subgoals is on the path
% (repetition check, checkan in meson.ml).
pred refute i:lit, i:list lit, i:list lit, i:int, o:int, o:tab.
:name "refute:reduction"
refute L _ Q N N red :- step, compl L C, std.exists Q (same C), !.
:name "refute:extension"
refute L P Q N0 N (ext I Ts) :-
  compl L C, extension C I R, step,
  N1 is N0 - {std.length R}, N1 >= 0,
  not (std.exists R (r\ std.exists [L|P] (same r))),
  refute-all R [L|P] [L|Q] N1 N Ts.

pred extension i:lit, o:inst, o:list lit.
extension C I R :- contra C I R.

% [refute-all Ls P Q N0 N Ts]: Ts refute the literals Ls.  With
% [cache-by-budget] (ground clauses), on backtracking a new solution is
% kept only if it leaves more budget than the previous ones: the rest of
% the search depends only on the budget (cacheconts in meson.ml, which
% also compares the instantiations).
pred cache-by-budget.

pred refute-all i:list lit, i:list lit, i:list lit, i:int, o:int, o:list tab.
refute-all Ls P Q N0 N Ts :- cache-by-budget, !,
  new_safe S, refute-list Ls P Q N0 N Ts, better S N.
refute-all Ls P Q N0 N Ts :- refute-list Ls P Q N0 N Ts.

pred better i:safe, i:int.
better S N :- open_safe S Ns, std.forall Ns (m\ m < N), stash_in_safe S N.

% [refute-list]: the budget is split between the two halves of Ls
% (Harrison's divide and conquer, mexpands); the second try skips the
% cases covered by the first one.
pred refute-list i:list lit, i:list lit, i:list lit, i:int, o:int, o:list tab.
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
pred start i:int, o:tab.
start N (ext I Ts) :-
  start-rule I C, N1 is N - {std.length C}, N1 >= 0,
  refute-all C [] [] N1 _ Ts.

% Iterative deepening on the number of subgoals; [Ok T] accepts the
% tableau T (else the search goes on).  It stops when the budget is used
% up: the deeper levels would only enumerate the first extensions, each
% failing at [step] (with Rocq's unification, this took seconds).
pred max-depth o:int.
max-depth 100.

pred deepen i:int, i:(tab -> prop), o:tab.
deepen N Ok T :- start N T, Ok T, !.
deepen N Ok T :- max-depth M, N < M, step, N1 is N + 1, deepen N1 Ok T.

% [search Rules Ok T]: T is a tableau accepted by Ok, with the clauses
% given as Rules.  On failure the tactic fails with a message, or the
% predicate fails under [quiet-failure].
pred quiet-failure.

pred search i:list prop, i:(tab -> prop), o:tab.
search Rules Ok T :-
  budget-init L,
  if ([budget-limit L|Rules] => deepen 0 Ok T) true (budget-limit L => search-failed).

pred search-failed.
search-failed :- quiet-failure, !, fail.
search-failed :- deadline D, gettimeofday T, T > D, !, coq.ltac.fail _ "meson: time limit reached".
search-failed :- new_int N, budget-limit L, N > L, !,
  the-settings (settings _ _ _ _ B _),
  coq.ltac.fail _ "meson: search budget exhausted, budget" B.
search-failed :- max-depth M, coq.ltac.fail _ "meson: no proof found up to depth" M.

}}.

Elpi Tactic meson.
Elpi Accumulate Db meson.db.
Elpi Accumulate lp:{{

% A clause is known by its number K (a nat) in [cnf false false f].
type clause term -> inst.

% The clauses are ground: comparing budgets is enough to cache solutions.
cache-by-budget.

% Clauses not used in the search (Harrison's simpcnf): tautologies, then
% clauses subsumed by another one, and repeated clauses (the first is kept).
pred tautology i:pair int (list lit).
tautology (pr _ C) :- std.mem C L, compl L M, std.mem! C M.

pred useless i:list (pair int (list lit)), i:pair int (list lit).
useless Cs (pr K C) :- std.mem Cs (pr J D), not (J = K), subset D C,
  (J < K ; not (subset C D)).

% [simp-rules Cls Rules]: the rules of the clauses Cls, numbered from 0,
% that are kept.
pred simp-rules i:list (list lit), o:list prop.
simp-rules Cls Rules :-
  number 0 Cls Cs0, std.filter Cs0 (c\ not (tautology c)) Cs,
  std.filter Cs (c\ not (useless Cs c)) Kept,
  std.flatten {std.map Kept rules} Rules.

pred subset i:list lit, i:list lit.
subset D C :- std.forall D (std.mem! C).

pred rules i:pair int (list lit), o:list prop.
rules (pr K C) Rs :- nat K KT, clause-rules (clause KT) C Rs.

% The certificate of MesonCore.v for a tableau.
pred cert i:tab, o:term.
cert red {{ Red }}.
cert (ext (clause K) Ts) {{ Ext lp:K lp:Cs }} :- certs Ts Cs.

pred certs i:list tab, o:term.
certs [] {{ Done }}.
certs [T|Ts] {{ Next lp:C lp:Cs }} :- cert T C, certs Ts Cs.

% [sound-theorem Atoms Thm]: [meson_bool] (no axiom) when all the atoms
% are booleans, [meson_sound] otherwise, applied to the environments.
pred sound-theorem i:pair (list term) (list term), o:term.
sound-theorem (pr Ps Bs) Thm :-
  rocq-seq {{ bool }} Bs Benv,
  if (Ps = []) (Thm = {{ meson_bool lp:Benv }})
     (rocq-seq {{ Prop }} Ps Env, Thm = {{ meson_sound lp:Env lp:Benv }}).

pred rocq-seq i:term, i:list term, o:term.
rocq-seq T L S :- std.fold-right L {{ @nil lp:T }} (a\ l\ r\ r = {{ @cons lp:T lp:a lp:l }}) S.

% The goal P, with the hypotheses in Prop as premises, is proved by the
% soundness theorem applied to its formula F and the certificate.
solve (goal _ _ _ _ Args as Goal) GL :- with-tags Args [] (solve-goal Goal GL).

pred solve-goal i:goal, o:list sealed-goal.
solve-goal (goal Ctx _ G _ _ as Goal) GL :-
  prop-hyps {std.rev Ctx} Hs, std.unzip Hs Xs Ts,
  std.fold-right Ts G (t\ g\ p\ p = prod `_` t (_\ g)) P,
  with-shared [G|Ts] (clausal-form P {{ false }} F Atoms Cls, simp-rules Cls Rules,
    search Rules (_\ true) (ext (clause K) Tabs)),
  sound-theorem Atoms Thm, certs Tabs Cert,
  coq.mk-app {{ lp:Thm lp:F lp:K lp:Cert _ }} Xs Proof,
  refine Proof Goal GL.

}}.

(* [meson tags]: the tags (README, "Tags") are passed to the Elpi tactic as
   strings and, after [budget] or [size], integers (a notation per number
   of integers: [ident_list] cannot hold one). *)
Ltac meson_close m := intros; m; vm_compute; reflexivity.
Tactic Notation "meson" ident_list(t) := meson_close ltac:(elpi meson ltac_string_list:(t)).
Tactic Notation "meson" ident_list(t) integer(n) ident_list(t2) :=
  meson_close ltac:(elpi meson ltac_string_list:(t) ltac_int:(n) ltac_string_list:(t2)).
Tactic Notation "meson" ident_list(t) integer(n) ident_list(t2) integer(n2) ident_list(t3) :=
  meson_close ltac:(elpi meson ltac_string_list:(t) ltac_int:(n) ltac_string_list:(t2)
    ltac_int:(n2) ltac_string_list:(t3)).

(* [meson_split n]: HOL Light's SPLIT_TAC before MESON, by case analysis.
   The goal is refuted ([NNPP]), the hypotheses are put in negation normal
   form at the top, then the first disjunction is split, at most n times on
   a branch (HOL Light's meson_split_limit is 8; ours is 2), and [meson]
   proves each case. *)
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

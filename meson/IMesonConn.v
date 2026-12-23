(* The [imeson_conn] tactic: [imeson] (IMeson.v) with the intuitionistic
   connection checker [icheck] of MesonIConn.v instead of the sequent
   checker [ljcheck].  Soundness of [icheck] comes from the finite Kripke
   models (MesonIConn.icheck_sound) and the constructive completeness of
   IPC for them (IPCFmp.fmp_complete): no axiom.

   The decidable atoms (an instance of [MesonDec]) give one hypothesis,
   the conjunction of the [p \/ ~ p], in front of the goal ([dec_goal]).

   The certificate search is in Elpi below, not trusted: nanoCoP-i
   (Otten, ARQNL 2016) on the formula tree of MesonNC.v, iterative
   deepening on the number of connections along a branch, the prefix
   variables as Elpi variables bound by prefix unification, then set to
   the empty string when still free; regularity, and restricted
   backtracking up to depth 8 before the complete search.  Any search
   producing an [icert] (MesonIConn.v) can replace it: the tactic only
   needs a closed term [t] with [icheck (dec_goal ds f) t = true].  In short, an [icert] is:
   [ITrue] at a true node; [IAlpha d t] at an alpha node (prove child
   [d]); [IBeta v t0 t1] at a beta node ([v]: the value, a string of
   prefix constants, of its prefix variable if it is an implication with
   polarity 1, ignored otherwise); [IConn v y sy ts] at a literal ([v]:
   the value of its own variable if polarity 1, [(y, sy)] the instance
   connected to, [ts] the proofs of the extension clause computed by
   [isibs]).  Positions are paths of booleans from the root, prefix
   constants are named by their position. *)

From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq fintype.
From Meson Require Export MesonReify.
From Meson Require Import MesonCore MesonLJ MesonNC MesonIConn IPCFmp.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* The excluded middle on the atoms [k :: ds], as one conjunction. *)
Fixpoint dec_hyps k ds :=
  if ds is k' :: ds then FAnd (dec_form k) (dec_hyps k' ds) else dec_form k.

(* The goal [f] with the excluded middle on the atoms [ds] as one
   hypothesis: one implication, so one prefix constant for all of them
   (a chain of implications would need longer prefix values). *)
Definition dec_goal ds f :=
  if ds is k :: ds then FImp (dec_hyps k ds) (flat false f) else flat false f.

(* A connection proof of [dec_goal ds f] proves [f] when the atoms [ds]
   are decided. *)
Theorem iconn_sound env benv ds (W : all_dec [seq atom env benv k | k <- ds]) f t :
  icheck (dec_goal ds f) t = true -> fsem env benv f.
Proof.
move=> /icheck_sound /(fmp_complete env benv) H; apply/fsem_sem/(asem_flat env benv).
case: ds W H => [|k ds] //= W; apply.
by elim: ds k W => [|k' ds IH] k /= [Hk W] //; split; [exact: Hk|exact: IH].
Qed.

Elpi Tactic imeson_conn.
Elpi Accumulate Db meson.db.
Elpi Accumulate lp:{{

% Formulas: [flat false f] read back, atoms as their codes.
kind fm type.
type at int -> fm.
type tt, ff fm.
type and, or, imp fm -> fm -> fm.

pred read-fm i:term, o:fm.
read-fm {{ FAtom lp:N }} (at K) :- int N K.
read-fm {{ FTop }} tt.
read-fm {{ FBot }} ff.
read-fm {{ FAnd lp:A lp:B }} (and FA FB) :- read-fm A FA, read-fm B FB.
read-fm {{ FOr lp:A lp:B }} (or FA FB) :- read-fm A FA, read-fm B FB.
read-fm {{ FImp lp:A lp:B }} (imp FA FB) :- read-fm A FA, read-fm B FB.

% The formula tree of MesonNC.v: a node is a polarity (0 or 1) and a
% formula, a position a list of directions (0 or 1) from the root.
kind kd type.
type klit int -> int -> kd.
type ktrue, knone, kalpha, kbeta kd.

pred kind-of i:int, i:fm, o:kd.
kind-of P (at K) (klit P K) :- !.
kind-of 0 tt ktrue :- !.
kind-of 1 ff ktrue :- !.
kind-of 0 (and _ _) kbeta :- !.
kind-of 1 (and _ _) kalpha :- !.
kind-of 0 (or _ _) kalpha :- !.
kind-of 1 (or _ _) kbeta :- !.
kind-of 0 (imp _ _) kalpha :- !.
kind-of 1 (imp _ _) kbeta :- !.
kind-of _ _ knone.

pred child i:int, i:fm, i:int, o:int, o:fm.
child P (and A _) 0 P A.
child P (and _ B) 1 P B.
child P (or A _) 0 P A.
child P (or _ B) 1 P B.
child P (imp A _) 0 Q A :- Q is 1 - P.
child P (imp _ B) 1 P B.

% [isub F X P G]: the node at X in the tree of F (polarity 0 at the root).
pred isub i:fm, i:list int, o:int, o:fm.
isub _ X P G :- nd X P G _.

% The table of the nodes, assumed during the search: [nd X P G K], the
% node at X has polarity P, formula G, kind K.
:index(50)
pred nd i:list int, o:int, o:fm, o:kd.

pred node-table i:fm, i:list (list int), o:list prop.
node-table F Xs Ns :-
  std.map Xs (x\ n\ sigma P G K\ isub.aux 0 F x P G, kind-of P G K, n = nd x P G K) Ns.
pred isub.aux i:int, i:fm, i:list int, o:int, o:fm.
isub.aux P F [] P F.
isub.aux P F [D|X] Q G :- child P F D P1 F1, isub.aux P1 F1 X Q G.

pred kind-at i:fm, i:list int, o:kd.
kind-at _ X K :- nd X _ _ K.

% [all-pos F Xs]: the positions of the tree of F.
pred all-pos i:int, i:fm, o:list (list int).
all-pos P F [[]|Xs] :-
  if (child P F 0 P0 F0, child P F 1 P1 F1)
     (all-pos P0 F0 X0s, all-pos P1 F1 X1s,
      std.map X0s (x\ y\ y = [0|x]) Y0s, std.map X1s (x\ y\ y = [1|x]) Y1s,
      std.append Y0s Y1s Xs)
     (Xs = []).

% Prefixes: strings of items, [pc Q] the constant of the position Q,
% [pv V] a variable whose value V is a string (an Elpi variable until
% prefix unification binds it).  A substitution maps positions to values.
kind it type.
type pc list int -> it.
type pv list it -> it.

pred norm i:list it, o:list it.
norm [] [].
norm [pc Q|L] [pc Q|R] :- norm L R.
norm [pv V|L] R :- var V, !, R = [pv V|R1], norm L R1.
norm [pv []|L] R :- !, norm L R.
norm [pv [I|V]|L] R :- norm [I, pv V|L] R.

pred look i:list (pair (list int) (list it)), i:list int, o:list it.
look [] _ [].
look [pr Q V|_] Q V :- !.
look [_|S] Q V :- look S Q V.

% The prefix symbol given by the node at Q to its children, and the one
% of the literal at X (MesonIConn.seg and own).
pred seg i:fm, i:list (pair (list int) (list it)), i:list int, o:list it.
seg F S Q L :- isub F Q P G,
  if (G = imp _ _) (if (P = 0) (L = [pc Q]) (look S Q V, L = [pv V])) (L = []).

pred own i:fm, i:list (pair (list int) (list it)), i:list int, o:list it.
own F S X L :- isub F X P G,
  if (G = at _) (if (P = 0) (L = [pc X]) (look S X V, L = [pv V])) (L = []).

% [gpre F S X L]: the prefix of the node at X; [lpre]: of the literal.
pred gpre i:fm, i:list (pair (list int) (list it)), i:list int, o:list it.
gpre F S X L :- gpre.aux F S [] X L.
pred gpre.aux i:fm, i:list (pair (list int) (list it)), i:list int, i:list int, o:list it.
gpre.aux _ _ _ [] [].
gpre.aux F S Pre [D|X] L :-
  seg F S Pre L1, std.append Pre [D] Pre1, gpre.aux F S Pre1 X L2, std.append L1 L2 L.

pred lpre i:fm, i:list (pair (list int) (list it)), i:list int, o:list it.
lpre F S X L :- gpre F S X L1, own F S X L2, std.append L1 L2 L.

% Prefix unification of two strings.  Only the variable at the head of
% the first string is split (empty, or takes the head of the other
% string); a variable facing a constant is moved to the first string.
pred unif i:list it, i:list it.
unif A0 B0 :- norm A0 A, norm B0 B, unif.aux A B.

pred unif.aux i:list it, i:list it.
unif.aux [] [].
unif.aux [I|A] [J|B] :- same-item I J, !, unif A B.
unif.aux [pc _|_] [pc _|_] :- !, fail.
unif.aux [pc C|A] [pv Y|B] :- !, unif.aux [pv Y|B] [pc C|A].
unif.aux [pv X|A] B :- X = [], unif A B.
unif.aux [pv X|A] [I|B] :- X = [I|X1], unif [pv X1|A] B.
unif.aux [pv X|A] [pv Y|B] :- A = [J|A1], not (occurs-in Y J), Y = [pv X, J|Y1], unif A1 [pv Y1|B].

pred occurs-in i:list it, i:it.
occurs-in X (pv Y) :- same_var X Y.

pred same-item i:it, i:it.
same-item (pc Q) (pc Q).
same-item (pv X) (pv Y) :- same_var X Y.

pred ident i:list it, i:list it.
ident [] [].
ident [pc Q|A] [pc Q|B] :- ident A B.
ident [pv X|A] [pv Y|B] :- same_var X Y, ident A B.

% Instances (position, substitution), certificates, disequalities left
% to check once the prefixes are ground.
kind iinst type.
type iinst list int -> list (pair (list int) (list it)) -> iinst.
kind cert type.
type ctrue cert.
type calpha int -> cert -> cert.
type cbeta list it -> cert -> cert -> cert.
type cconn list it -> list int -> list (pair (list int) (list it)) -> list cert -> cert.
kind dq type.
type dq list it -> list it -> dq.

pred member o:A, i:list A.
member X [X|_].
member X [_|L] :- member X L.

pred prefix-of i:list int, i:list int.
prefix-of [] _.
prefix-of [D|A] [D|B] :- prefix-of A B.

% A fresh instance of the literal at Y: a new variable for each position
% from the root to Y.
pred fresh-subst i:list int, i:list int, o:list (pair (list int) (list it)).
fresh-subst _ [] [].
fresh-subst Pre [D|Y] [pr Pre _|S] :- std.append Pre [D] Pre1, fresh-subst Pre1 Y S.
pred fresh-inst i:list int, o:list (pair (list int) (list it)).
fresh-inst Y S :- fresh-subst [] Y S1, S = [pr Y _|S1].

% [prove F Lits D Path X S C Q0 Q]: C proves the instance (X, S) with at
% most D connections along each branch; Q0, Q: the disequalities.
pred prove i:fm, i:list (list int), i:int, i:list iinst, i:list int,
  i:list (pair (list int) (list it)), o:cert, i:list dq, o:list dq.
prove F Ls D Path X S C Q0 Q :- kind-at F X K, prove-k K F Ls D Path X S C Q0 Q.

pred prove-k i:kd, i:fm, i:list (list int), i:int, i:list iinst, i:list int,
  i:list (pair (list int) (list it)), o:cert, i:list dq, o:list dq.
prove-k ktrue _ _ _ _ _ _ ctrue Q Q.
prove-k kalpha F Ls D Path X S (calpha Dir C) Q0 Q :-
  (Dir = 1 ; Dir = 0), std.append X [Dir] X1, prove F Ls D Path X1 S C Q0 Q.
prove-k kbeta F Ls D Path X S (cbeta V C0 C1) Q0 Q :-
  S1 = [pr X V|S], std.append X [0] X0, std.append X [1] X1,
  prove F Ls D Path X0 S1 C0 Q0 Q1, prove F Ls D Path X1 S1 C1 Q1 Q.
prove-k (klit P K) F Ls D Path X S C Q0 Q :- restricted, !,
  prove-lit P K F Ls D Path X S C Q0 Q, !.
prove-k (klit P K) F Ls D Path X S C Q0 Q :- prove-lit P K F Ls D Path X S C Q0 Q.

% Restricted backtracking (Otten, leanCoP 2.0): a literal once proved is
% not proved again another way.  Incomplete, tried first.
pred restricted.

pred prove-lit i:int, i:int, i:fm, i:list (list int), i:int, i:list iinst, i:list int,
  i:list (pair (list int) (list it)), o:cert, i:list dq, o:list dq.
prove-lit P K F Ls D Path X S (cconn V Y SY Cs) Q0 Q :-
  D > 0, D1 is D - 1,
  SX = [pr X V|S], Path1 = [iinst X SX|Path], lpre F SX X LX,
  not (regular-fail F Path P K LX), NP is 1 - P,
  target F Ls Path NP K Y SY, lpre F SY Y LY, unif LX LY, step,
  isibs F Path1 SY [] Y Es Q0 Q1,
  prove-all F Ls D1 Path1 Es Cs Q1 Q.

% Regularity: no literal twice on the path with the same prefix.
pred regular-fail i:fm, i:list iinst, i:int, i:int, i:list it.
regular-fail F Path P K LX :-
  member (iinst E SE) Path, kind-at F E (klit P K), lpre F SE E LE,
  norm LE NE, norm LX NX, ident NE NX.

% The literal connected to: an instance on the path, or a fresh one.
pred target i:fm, i:list (list int), i:list iinst, i:int, i:int, o:list int,
  o:list (pair (list int) (list it)).
target F _ Path P K Y SY :- member (iinst Y SY) Path, kind-at F Y (klit P K).
target F Ls _ P K Y SY :- member Y Ls, kind-at F Y (klit P K), fresh-inst Y SY.

pred prove-all i:fm, i:list (list int), i:int, i:list iinst, i:list iinst, o:list cert,
  i:list dq, o:list dq.
prove-all _ _ _ _ [] [] Q Q.
prove-all F Ls D Path [iinst X S|Es] [C|Cs] Q0 Q :-
  prove F Ls D Path X S C Q0 Q1, prove-all F Ls D Path Es Cs Q1 Q.

% The extension clause (MesonIConn.isibs): at each beta node from the
% root to Y, the sibling unless a literal of the path in the direction of
% Y has the same prefix there.  A cover by unification is a choice; no
% cover records the disequalities, checked at the end.
pred isibs i:fm, i:list iinst, i:list (pair (list int) (list it)), i:list int,
  i:list int, o:list iinst, i:list dq, o:list dq.
isibs _ _ _ _ [] [] Q Q.
isibs F Path SY Pre [D|Y] Es Q0 Q :-
  std.append Pre [D] Pre1, kind-at F Pre K,
  if (K = kbeta)
     (gpre F SY Pre1 G, covers F Path Pre1 Gs, ND is 1 - D,
      std.append Pre [ND] Sib,
      cover G Gs (iinst Sib SY) Es Es1 Q0 Q1)
     (Es = Es1, Q1 = Q0),
  isibs F Path SY Pre1 Y Es1 Q1 Q.

% The prefixes at Pre of the path literals below Pre.
pred covers i:fm, i:list iinst, i:list int, o:list (list it).
covers _ [] _ [].
covers F [iinst E SE|Path] Pre Gs :-
  if (prefix-of Pre E) (gpre F SE Pre G, Gs = [G|Gs1]) (Gs = Gs1),
  covers F Path Pre Gs1.

pred cover i:list it, i:list (list it), i:iinst, o:list iinst, i:list iinst, i:list dq, o:list dq.
cover G Gs _ Es Es Q Q :- norm G NG, member H Gs, norm H NH, ident NG NH, !.
cover G Gs _ Es Es Q Q :- member H Gs, unif G H.
cover G Gs I [I|Es] Es Q0 Q :-
  std.fold Gs Q0 (h\ q0\ q\ q = [dq G h|q0]) Q.

% Free variables of the prefixes are set to the empty string.
pred ground-str i:list it.
ground-str L :- norm L NL, std.forall NL ground-it.
pred ground-it i:it.
ground-it (pc _).
ground-it (pv V) :- var V, !, V = [].
ground-it (pv _).

pred ground-subst i:list (pair (list int) (list it)).
ground-subst S :- std.forall S (e\ sigma Q V\ e = pr Q V, ground-str [pv V]).

pred ground-cert i:cert.
ground-cert ctrue.
ground-cert (calpha _ C) :- ground-cert C.
ground-cert (cbeta V C0 C1) :- ground-str [pv V], ground-cert C0, ground-cert C1.
ground-cert (cconn V _ SY Cs) :- ground-str [pv V], ground-subst SY, std.forall Cs ground-cert.

pred differ i:dq.
differ (dq A B) :- norm A NA, norm B NB, not (NA = NB).

% Iterative deepening, with restricted backtracking up to depth 8, then
% without.
pred isearch i:fm, i:list (list int), o:cert.
isearch F Ls C :- (restricted => ideepen F Ls 1 8 C), !.
isearch F Ls C :- ideepen F Ls 1 1000 C.

pred ideepen i:fm, i:list (list int), i:int, i:int, o:cert.
ideepen F Ls D _ C :-
  prove F Ls D [] [] [] C [] Q, ground-cert C, std.forall Q differ, !.
ideepen F Ls D M C :- D < M, D1 is D + 1, step, ideepen F Ls D1 M C.

% Translation to Rocq.
pred pos->term i:list int, o:term.
pos->term X T :- std.map X (d\ t\ if (d = 1) (t = {{ true }}) (t = {{ false }})) Ts,
  rocq-seq {{ bool }} Ts T.

pred str->term i:list it, o:term.
str->term V T :- norm [pv V] NL,
  std.map NL (i\ t\ sigma Q\ i = pc Q, pos->term Q t) Ts, rocq-seq {{ pos }} Ts T.

pred subst->term i:list (pair (list int) (list it)), o:term.
subst->term S T :-
  std.map S (e\ t\ sigma Q V TQ TV\ e = pr Q V, pos->term Q TQ, str->term V TV,
    t = {{ @pair pos gstr lp:TQ lp:TV }}) Ts,
  rocq-seq {{ (pos * gstr)%type }} Ts T.

pred cert->term i:cert, o:term.
cert->term ctrue {{ ITrue }}.
cert->term (calpha D C) {{ IAlpha lp:B lp:T }} :-
  if (D = 1) (B = {{ true }}) (B = {{ false }}), cert->term C T.
cert->term (cbeta V C0 C1) {{ IBeta lp:TV lp:T0 lp:T1 }} :-
  str->term V TV, cert->term C0 T0, cert->term C1 T1.
cert->term (cconn V Y SY Cs) {{ IConn lp:TV lp:TY lp:TS lp:TCs }} :-
  str->term V TV, pos->term Y TY, subst->term SY TS,
  std.fold-right Cs {{ IDone }} (c\ a\ r\ sigma TC\ cert->term c TC, r = {{ INext lp:TC lp:a }}) TCs.

% [imeson-conn-failed]: the failure message (time limit, budget, or no proof).
pred imeson-conn-failed.
imeson-conn-failed :- deadline D, gettimeofday T, T > D, !,
  coq.ltac.fail _ "imeson_conn: time limit reached".
imeson-conn-failed :- new_int N, budget-limit L, N > L, !,
  the-settings (settings _ _ _ _ B _),
  coq.ltac.fail _ "imeson_conn: search budget exhausted, budget" B.
imeson-conn-failed :-
  coq.ltac.fail _ "imeson_conn: no intuitionistic connection proof found".

solve (goal _ _ _ _ Args as Goal) GL :- with-tags Args [] (solve-goal Goal GL).

pred solve-goal i:goal, o:list sealed-goal.
solve-goal (goal Ctx _ G _ _ as Goal) GL :-
  reify-goal Ctx G F Env Benv Ps Bs Xs,
  dec-atoms 0 Ps PKs PWs,
  dec-atoms 1 {std.map Bs (b\ t\ t = {{ is_true lp:b }})} BKs BWs,
  std.append PKs BKs Ks, std.append PWs BWs Ws, all-dec Ws W,
  std.map Ks nat KTs, rocq-seq {{ nat }} KTs DsT,
  coq.reduction.vm.norm {{ dec_goal lp:DsT lp:F }} _ FF, read-fm FF G0,
  all-pos 0 G0 Ls, node-table G0 Ls Ns,
  budget-init L,
  if ([budget-limit L|Ns] => isearch G0 Ls C) true
     (budget-limit L => imeson-conn-failed),
  cert->term C T,
  coq.mk-app {{ @iconn_sound lp:Env lp:Benv lp:DsT lp:W lp:F lp:T _ }} Xs Proof,
  refine Proof Goal GL.

}}.

(* [imeson_conn tags]: the tags of [meson] (Meson.v). *)
Ltac imeson_conn_close m := intros; m; vm_compute; reflexivity.
Tactic Notation "imeson_conn" ident_list(t) :=
  imeson_conn_close ltac:(elpi imeson_conn ltac_string_list:(t)).
Tactic Notation "imeson_conn" ident_list(t) integer(n) ident_list(t2) :=
  imeson_conn_close ltac:(elpi imeson_conn ltac_string_list:(t) ltac_int:(n) ltac_string_list:(t2)).
Tactic Notation "imeson_conn" ident_list(t) integer(n) ident_list(t2) integer(n2) ident_list(t3) :=
  imeson_conn_close ltac:(elpi imeson_conn ltac_string_list:(t) ltac_int:(n) ltac_string_list:(t2)
    ltac_int:(n2) ltac_string_list:(t3)).

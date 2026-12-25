(* The tactic [nano]: nano's search (Otten's nanoCoP 2.0 in λProlog,
   nano/nano.elpi) on a first-order Rocq goal, its certificate
   checked by Rocq with [fcheck] (MesonFCheck.v).  Step 3 of FO-CHECK.md.

   The goal (with the facts given to the tactic as premises) is reified
   into a formula [g] of [xform] (the connectives of Rocq: also ¬, ⇔, ⊤,
   ⊥) and an interpretation: a domain [D] (the type of the quantified
   variables), an element [d0] (of the context, a constant of the goal or
   a constructor without argument),
   tables [F] and [P] of the function and predicate symbols.  The goal is
   [xholds d0 F P [::] g] up to conversion.  [nanof] reads [g] as nano
   reads its input (¬A is A ⇒ ⊥, A ⇔ B is (A ⇒ B) ∧ (B ⇒ A), ⊤ and ⊥ are
   formulas over two atoms [kt], [kf]); [nanof_sound] gives [g] from a
   certificate that [fcheck] accepts for [nanof kt kf g].

   Several types (sorts) [S i] (the reading: prep/types.elpi): the domain
   is [{i & S i}]; a sort with an element known has no guard (its symbols
   read their arguments through [cast]), the quantifiers over the others
   are guarded by the predicate "of sort i" ([relm]), and the function
   symbols into them have typing axioms, premises proved by [erefl];
   [nanom_sound] gives the many-sorted meaning [sholds] of [g] from a
   certificate for [relm g] when [g] is well sorted ([wsf], computed).
   The same reading is used when no element of the only type is known
   (the sort [unit] is added).  ([relf], all sorts guarded, is the
   reading of nanoi: MesonNanoI.v.)
   Equality on a sort: the equality axioms (reflexivity, symmetry and
   transitivity, congruences) are premises, Rocq lemmas with their
   proofs, as in [meson].

   What the kernel checks: the conversion of the goal with
   [xholds d0 F P [::] g], [fcheck] (by [vm_compute]), the proofs of
   [nanof_sound] and [fcheck_sound].  Axiom: [classic] (in
   [fcheck_sound]).  Nothing of the Elpi side is trusted: the reification,
   nano's search and the translation of its certificate only propose the
   proof term. *)

From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Meson Require Import MesonFTerm MesonFCheck.
From Meson Require Export MesonPrep.
From Meson.prep Require Export Prep.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* The formula of nano: ⊤ is (kt ⇒ kt), ⊥ is (kf ∧ ¬kf), as nanoCoP reads
   $true and $false (nanocop_tptp2.pl l. 61-62). *)
Fixpoint nanof (kt kf : nat) g :=
  match g with
  | XAtom k ts => QAtom k ts
  | XTop => QImp (QAtom kt [::]) (QAtom kt [::])
  | XBot => QAnd (QAtom kf [::]) (QImp (QAtom kf [::]) QBot)
  | XNot a => QImp (nanof kt kf a) QBot
  | XAnd a b => QAnd (nanof kt kf a) (nanof kt kf b)
  | XOr a b => QOr (nanof kt kf a) (nanof kt kf b)
  | XImp a b => QImp (nanof kt kf a) (nanof kt kf b)
  | XIff a b =>
      QAnd (QImp (nanof kt kf a) (nanof kt kf b)) (QImp (nanof kt kf b) (nanof kt kf a))
  | XAll _ a => QAll (nanof kt kf a)
  | XEx _ a => QEx (nanof kt kf a)
  end.

(* nano's reading has the same meaning, whatever [kt] and [kf]. *)
Lemma nanof_holds D d0 F P kt kf g e :
  holds d0 F P e (nanof kt kf g) <-> @xholds D d0 F P e g.
Proof.
elim: g e => [k ts|||a IH|a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa b IHb|i a IH|i a IH] e /=.
- by [].
- by split.
- by split=> [[]|].
- by rewrite IH.
- by rewrite IHa IHb.
- by rewrite IHa IHb.
- by rewrite IHa IHb.
- by rewrite IHa IHb.
- by split=> H d; apply/IH.
- by split=> -[d H]; exists d; apply/IH.
Qed.

(* A certificate that fcheck accepts for nano's reading of [g] proves [g]
   in every interpretation. *)
Theorem nanof_sound kt kf g o c : fcheck (nanof kt kf g) o c ->
  forall (D : Type) (d0 : D) (F : nat -> seq D -> D) (P : nat -> seq D -> Prop),
  xholds d0 F P [::] g.
Proof. by move=> Hc D d0 F P; apply/(nanof_holds d0 F P kt kf); exact: (fcheck_sound Hc). Qed.

(* A certificate that fcheck accepts for nano's reading of [relm g], [g]
   well sorted, proves the many-sorted meaning of [g]: the sorts with an
   element in [E] have no guard, their symbols read their arguments
   through [cast]. *)
Theorem nanom_sound kt kf ps fs fo base g o c (S : nat -> Type) (d0 : {j & S j})
    (E : seq {j & S j}) (Fc : nat -> seq {j & S j} -> {j & S j})
    (Pc : nat -> seq {j & S j} -> Prop) :
  wsf E ps fs fo base [::] g && fcheck (nanof kt kf (relm E base g)) o c ->
  sholds d0 (Fw d0 E fs fo Fc) (guardP d0 base (Pw d0 E ps Pc)) [::] g.
Proof.
case/andP=> Hw Hc.
have Ha : agree d0 E [::] [::] [::] by [].
apply/(@relm_agree S d0 E ps fs fo base Fc Pc (guardP_spec d0 base _) [::] [::] [::] g Hw Ha).
exact: (nanof_sound Hc).
Qed.

(* ------------------------------------------------------------------ tactic *)

(* nano, the translation tofcheck and the code shared by the tactics, one
   file built by make (nano-core.elpi, nano.elpi, nanocheck/tofcheck.elpi,
   nanocheck/rocq-terms.elpi, nanocheck/rocq-xform.elpi). *)
From Meson.nanocheck Extra Dependency "nano_rocq.elpi" as nano_rocq.

Elpi Tactic nano.
Elpi Accumulate File nano_rocq.
Elpi Accumulate lp:{{

% ----------------------------------------------------------- reification

% [rf A S0 F S]: F is the nano formula of the Rocq formula A, S0 and S
% the symbol tables before and after.
pred rf term, rsyms -> form, rsyms.
rf {{ True }} S top S :- !.
rf {{ False }} S bot S :- !.
rf {{ ~ lp:A }} S0 (neg F) S :- !, rf A S0 F S.
rf {{ lp:A /\ lp:B }} S0 (and FA FB) S :- !, rf A S0 FA S1, rf B S1 FB S.
rf {{ lp:A \/ lp:B }} S0 (or FA FB) S :- !, rf A S0 FA S1, rf B S1 FB S.
rf {{ lp:A <-> lp:B }} S0 (iff FA FB) S :- !, rf A S0 FA S1, rf B S1 FB S.
rf {{ @ex lp:T lp:P }} S0 (ex G) S :- !, in-domain T,
  (P = fun _ _ B, ! ; B = x\ app [P, x]),
  (@pi-decl `x` T x\ pi y\ rq-bnd x y ==> rf (B x) S0 (F y) S), ts-guard-ex T F G.
rf (prod N A (_\ B)) S0 (imp FA FB) S :- prep-is-prop A, !, rf A S0 FA S1, rf B S1 FB S.
rf (prod N T B) S0 (all G) S :- !, in-domain T,
  (@pi-decl N T x\ pi y\ rq-bnd x y ==> rf (B x) S0 (F y) S), ts-guard-all T F G.
rf A (rsyms Ps0 Fs0) (pa K Ts) (rsyms Ps Fs) :-
  rq-sym-of A Hd As, !, std.length As N, rq-add-sym (rsym Hd N) Ps0 K Ps,
  rts As Fs0 Ts Fs.
rf A _ _ _ :- coq.error "nano: not a first-order formula:" {coq.term->string A}.

pred in-domain term.
in-domain T :- rq-domain D, coq.unify-eq T D ok, !.
in-domain T :- coq.error "nano: a quantifier over" {coq.term->string T} "(not a sort)".

pred rts list term, list rsym -> list ind, list rsym.
rts [] F [] F.
rts [A|As] F0 [T|Ts] F :- rt A F0 T F1, rts As F1 Ts F.

% [rt A Fs0 T Fs]: T is the nano term of the Rocq term A.
pred rt term, list rsym -> ind, list rsym.
rt X F Y F :- rq-bnd X Y, !.
rt A F0 (fa K Ts) F :- rq-sym-of A Hd As, !, std.length As N,
  rq-add-sym (rsym Hd N) F0 K F1, rts As F1 Ts F.
rt A _ _ _ :- coq.error "nano: not a first-order term:" {coq.term->string A}.

% nano's terms: the function K applied to Ts is [fa K Ts] (tofcheck).
rq-term-sym (fa K Ts) K Ts.

% ------------------------------------------------------- Rocq terms

pred rgt gt -> term.
rgt gdef {{ GDef }}.
rgt (gobj J) {{ GObj lp:N }} :- rq-nat J N.

pred roent oent -> term.
roent (osk RQ E) {{ OSk lp:P lp:L }} :- rq-pos {std.rev RQ} P, rq-list {{ gterm }} rgt E L.
roent (oapp F Gs) {{ OApp lp:N lp:L }} :- rq-nat F N, rq-list {{ gterm }} rgt Gs L.

% [rfc Objs T C]: C, the certificate (table Objs, walk T) for fcheck.
pred rfc list oent, fcert -> term.
rfc Objs T {{ (lp:L, lp:C) }} :- rq-list {{ oent }} roent Objs L, rcert T C.

pred rbinding pair (list bool) gt -> term.
rbinding (pr Q T) {{ (lp:P, lp:U) }} :- rq-pos Q P, rgt T U.

pred rcert fcert -> term.
rcert ftrue {{ FTrue }}.
rcert (fconn Y SY Ts) {{ FConn lp:P lp:S lp:L }} :-
  rq-pos Y P, rq-list {{ (pos * gterm)%type }} rbinding SY S, rcerts Ts L.
rcert (falpha D T) {{ FAlpha lp:B lp:C }} :- rq-bool D B, rcert T C.
rcert (fbeta T0 T1) {{ FBeta lp:C0 lp:C1 }} :- rcert T0 C0, rcert T1 C1.
rcert (fbetaone D T) {{ FBetaOne lp:B lp:C }} :- rq-bool D B, rcert T C.
rcert (fgamma G T) {{ FGamma lp:U lp:C }} :- rgt G U, rcert T C.
rcert (fdelta T) {{ FDelta lp:C }} :- rcert T C.
rcert (flem I J Z) {{ FLem lp:NI lp:NJ lp:P }} :- rq-nat I NI, rq-nat J NJ, rq-pos Z P.

pred rcerts list fcert -> term.
rcerts [] {{ FDone }}.
rcerts [T|Ts] {{ FNext lp:C lp:L }} :- rcert T C, rcerts Ts L.

% ------------------------------------------------------- interpretation

pred kindex list string, string -> term.
kindex Ps S K :- rq-index Ps S 0 I, !, rq-nat I K.
kindex _ _ {{ O }}.

% [element Ctx D Fs X]: X is an element of D: a variable of type D of the
% context (or of the section), or a constant of the goal (a function
% symbol of Fs without argument in the domain).
pred element goal-ctx, term, list rsym -> term.
element _ {{ unit }} _ {{ tt }} :- !.
element Ctx D _ X :- std.mem Ctx (decl X _ T), coq.unify-eq T D ok, !.
element _ D _ (global (const C)) :- coq.env.section-variables Vs, std.mem Vs C,
  coq.env.typeof (const C) T, coq.unify-eq T D ok, !.
element _ _ Fs X :- std.mem Fs (rsym X 0), !.
element _ D _ X :- ts-constant-constructor D X.

% --------------------------------------------------------- equality axioms

% [eq-sym? D S]: S is the predicate [@eq D] (equality on the domain).
pred eq-sym? term, rsym.
eq-sym? D (rsym (fun _ _ x\ fun _ _ y\ app [{{ @eq }}, D1, x, y]) 2) :- coq.unify-eq D D1 ok.

% [eq-axioms D Ps Fs Axs]: the equality axioms of the type D, as HOL
% Light's MESON (create_equality_axioms in meson.ml, also MesonFO.v):
% reflexivity, [x = y -> x = z -> y = z] (symmetry and transitivity) and,
% for each symbol of Ps (predicates) and Fs (functions) and each of its
% arguments of type D, the congruence axiom; each axiom is a pair (proof,
% statement).
pred eq-axioms term, list rsym, list rsym -> list (pair term term).
eq-axioms D Ps Fs [Refl, Trans|Congs] :-
  Refl = pr {{ fun x : lp:D => @Logic.eq_refl lp:D x }} {{ forall x : lp:D, @eq lp:D x x }},
  Trans = pr {{ fun (x y z : lp:D) (e1 : @eq lp:D x y) (e2 : @eq lp:D x z) =>
                  @eq_ind lp:D x (fun w : lp:D => @eq lp:D w z) e2 y e1 }}
             {{ forall x y z : lp:D, @eq lp:D x y -> @eq lp:D x z -> @eq lp:D y z }},
  std.filter Ps (s\ not (eq-sym? D s)) Ps1,
  std.map Ps1 (cong-axioms D tt) CPs, std.map Fs (cong-axioms D ff) CFs,
  std.flatten {std.append CPs CFs} Congs.

% [cong-axioms D Pred S Axs]: the congruence axioms of the symbol S (a
% predicate if Pred is tt), one for each argument of type D.
pred cong-axioms term, bool, rsym -> list (pair term term).
cong-axioms D Pred (rsym Hd N) Axs :-
  hd-types Hd N Tys,
  std.map-filter {std.iota N} (j\ a\ std.nth j Tys TJ, coq.unify-eq TJ D ok,
    cong-axiom D Pred Hd Tys j [] a) Axs.

% [hd-types Hd N Tys]: Tys the types of the N arguments of Hd.
pred hd-types term, int -> list term.
hd-types _ 0 [] :- !.
hd-types (fun _ T F) N [T|Ts] :- N1 is N - 1, pi x\ hd-types (F x) N1 Ts.

% [cong-axiom D Pred Hd Tys J Xs A]: A is the congruence axiom of Hd for
% the argument J, [forall x1 .. xn y, xj = y -> Hd x1 .. xn -> Hd x1 .. y
% .. xn] for a predicate, [.. -> Hd x1 .. xn = Hd x1 .. y .. xn] for a
% function (Xs the variables already bound, reversed, Tys the types of
% the others).
pred cong-axiom term, bool, term, list term, int, list term -> pair term term.
cong-axiom D Pred Hd [] J Xs (pr P S) :- !,
  std.rev Xs Args, std.nth J Args X,
  ts-beta Hd Args L, (pi z\ sigma As\ replace-nth J z Args As, ts-beta Hd As (Lz z)),
  F = fun `z` D Lz,
  if (Pred = tt)
     (S = prod `y` D (y\ prod `_` {{ @eq lp:D lp:X lp:y }} (_\ prod `_` L (_\ Lz y))),
      P = fun `y` D (y\ fun `e` {{ @eq lp:D lp:X lp:y }} (e\ fun `h` L (h\
            {{ @eq_ind lp:D lp:X lp:F lp:h lp:y lp:e }}))))
     (coq.typecheck L R ok,
      S = prod `y` D (y\ prod `_` {{ @eq lp:D lp:X lp:y }} (_\ app [{{ @eq }}, R, L, Lz y])),
      P = fun `y` D (y\ fun `e` {{ @eq lp:D lp:X lp:y }} (e\
            {{ @f_equal lp:D lp:R lp:F lp:X lp:y lp:e }}))).
cong-axiom D Pred Hd [T|Ts] J Xs (pr (fun `x` T P) (prod `x` T S)) :-
  @pi-decl `x` T x\ cong-axiom D Pred Hd Ts J [x|Xs] (pr (P x) (S x)).

% [all-eq-axioms Ds Ps Fs Axs]: the equality axioms of the types of Ds
% whose equality is in Ps.
pred all-eq-axioms list term, list rsym, list rsym -> list (pair term term).
all-eq-axioms Ds Ps Fs Axs :-
  std.filter Ds (d\ std.exists Ps (eq-sym? d)) Es,
  std.map Es (d\ a\ eq-axioms d Ps Fs a) Axss, std.flatten Axss Axs.

pred replace-nth int, term, list term -> list term.
replace-nth 0 Z [_|Xs] [Z|Xs] :- !.
replace-nth J Z [X|Xs] [X|Ys] :- J1 is J - 1, replace-nth J1 Z Xs Ys.

% ---------------------------------------------------------- several types

% The reading in the sum of the sorts is in prep/types.elpi (the
% preprocessor shared with nanoi); nano gives it its terms.
ts-mk-term K Ts (fa K Ts).

% [nano-search F C]: nano proves F, certificate C, within the step budget
% [nano-budget] (the calls of close, as nano/test.elpi counts them; 0, the
% default: no bound).  A file sets it with [Elpi Accumulate nano lp:{{
% :before "nano-budget" nano-budget 20000. }}].
pred nano-search form -> cert.
nano-search F C :- nano-budget Max, Max > 0, !, new_int N0,
  (pi D P A Ct\ close D P A Ct :- new_int N, N - N0 > Max, !, fail) ==> nano F C.
nano-search F C :- nano F C.

% [nano-budget Max]: the step budget of the search (0: no bound).
pred nano-budget o:int.
:name "nano-budget"
nano-budget 0.

% [nano-attempt F C]: nano-search, an error if no proof is found (a
% failure only in a slice that is not the last one, nano-soft).
pred nano-attempt form -> cert.
nano-attempt F C :- nano-search F C, !.
nano-attempt _ _ :- nano-soft, !, fail.
nano-attempt _ _ :- coq.error "nano: no proof found".

% ------------------------------------------------------- the tactic

% A goal [forall x : S, A] with S a sort ([forall p : Prop, ..], [forall
% T : Type, ..]) is not first order: x is introduced first.
pred intro-solve term, goal -> list sealed-goal.
intro-solve A (goal _ _ _ _ Args as G) GL :-
  refine {{ fun _ : lp:A => _ }} G [G1],
  coq.ltac.set-goal-arguments Args G G1 G2,
  coq.ltac.open solve G2 GL.

% One type with an element: nano-prove; several types, or one type with
% no element known: nano-prove-sorted, the many-sorted reading, where a
% sort may be empty (if no sort has an element known, the sort unit is
% added for the element d0 of the domain).
solve (goal _ _ Ty _ _ as G) GL :-
  coq.reduction.lazy.whd Ty (prod _ A _), prep-sort? A, !, intro-solve A G GL.
solve (goal _ _ Ty _ Args as G) GL :-
  std.map Args (a\ h\ a = trm h) Hs00,
  % the preprocessor (prep/): its slices, each a goal Ty1 (convertible to
  % Ty), facts (instances of the facts with type parameters, helper
  % facts) and their statements, tried in order
  prep-problems "nano:" Ty Hs00 Slices,
  nano-slices Slices G GL.

% [nano-slices Slices G GL]: the first slice that nano proves; a slice
% but the last one fails without error when nano finds no proof.
pred nano-slices list prep-slice, goal -> list sealed-goal.
nano-slices [S] G GL :- !, nano-slice S G GL.
nano-slices [S|Ss] G GL :- (nano-soft => nano-slice S G GL), !.
nano-slices [_|Ss] G GL :- nano-slices Ss G GL.

% [nano-soft]: in a slice that is not the last one.
pred nano-soft.

% [nano-slice S G GL]: G proved with the facts of the slice S, read as
% its goal Ty1 (convertible to the goal of G: the proof term is
% elaborated against Ty1, the kernel checks the conversion at Qed).
pred nano-slice prep-slice, goal -> list sealed-goal.
nano-slice (prep-slice Ty1 Hs0 As0) (goal Ctx R _ E A) GL :-
  nano-solve Hs0 As0 (goal Ctx R Ty1 E A) GL.

% [nano-solve Hs0 As0 G GL]: the goal G with the facts Hs0 of statements As0.
pred nano-solve list term, list term, goal -> list sealed-goal.
nano-solve Hs0 As0 (goal Ctx _ Ty _ _ as G) GL :-
  rq-premises As0 Ty Form0,
  ts-domains-of tt Form0 [] Ds0,
  (Ds0 = [] , Ds = [{{ unit }}] ; Ds = Ds0), !,
  ts-domain-clauses Ds Cs,
  (Cs => rf Form0 (rsyms [] []) _ (rsyms PSyms0 FSyms0)),
  % the equality axioms, when the goal or the facts have [@eq D]
  all-eq-axioms Ds PSyms0 FSyms0 Axs,
  std.map Axs (p\ h\ p = pr h _) EHs, std.map Axs (p\ a\ p = pr _ a) EAs,
  std.append Hs0 EHs Hs, std.append As0 EAs As,
  if (Ds = [D], element Ctx D FSyms0 D0) (nano-prove G D D0 Hs As GL)
  (if (ts-sorted-element Ctx Ds FSyms0 I X0) (nano-prove-sorted G Ds I X0 Hs As GL)
      (std.length Ds M, std.append Ds [{{ unit }}] Ds1,
       nano-prove-sorted G Ds1 M {{ tt }} Hs As GL)).

% [nano-refine P G GL]: the goal G refined by the proof term P, an error
% (with Rocq's diagnostic) if it does not typecheck or does not prove G.
pred nano-refine term, goal -> list sealed-goal.
nano-refine P G GL :- refine P G GL, !.
nano-refine P (goal _ _ Ty _ _) _ :- coq.typecheck P T D, !,
  if (D = ok) (coq.unify-leq T Ty D1, coq.error "nano: internal error (the proof term does not prove the goal):" D1)
     (coq.error "nano: internal error (the proof term does not typecheck):" D).

% [nano-prove G D D0 Hs As GL]: G proved by nano with the facts Hs (of
% statements As), D the domain and D0 an element.
pred nano-prove goal, term, term, list term, list term -> list sealed-goal.
nano-prove (goal _ _ Ty _ _ as G) D D0 Hs As GL :-
  rq-premises As Ty Form,
  (rq-domain D => rf Form (rsyms [] []) F (rsyms PSyms FSyms)),
  nano-attempt F C,
  std.assert! (fcert-syms F C _ O Objs T Fs Ps) "nano: the certificate is not translated",
  std.assert! (rq-x [] F Ps Fs X, rq-list {{ pos }} rq-pos O OT, rfc Objs T CT) "nano: internal error (rq-x, rcert)",
  kindex Ps "true___" KT, kindex Ps "false___" KF,
  std.assert! (rq-table D D0 {{ Prop }} {{ fun _ : seq lp:D => True }} PSyms "p:" Ps PT,
    rq-table D D0 D {{ fun _ : seq lp:D => lp:D0 }} FSyms "f:" Fs FT) "nano: internal error (rq-table)",
  coq.mk-app {{ @nanof_sound lp:KT lp:KF lp:X lp:OT lp:CT _ lp:D lp:D0 lp:FT lp:PT }} Hs P,
  nano-refine P G GL.

% [nano-prove-sorted G Ds I X0 Hs As GL]: the same over the sorts Ds (X0
% an element of the sort I): the domain is [{i & Sm i}], Sm the table of
% the sorts; nano proves the relativised formula (prep/types.elpi): the
% quantifiers over the sorts with an element known (the monotone sorts
% Ms) have no guard, the others the guard "of sort i"; the typing axioms
% of the function symbols into the sorts not in Ms are premises
% (nanom_sound).
pred nano-prove-sorted goal, list term, int, term, list term, list term -> list sealed-goal.
nano-prove-sorted (goal Ctx _ Ty _ _ as G) Ds I X0 Hs As GL :-
  rq-premises As Ty Form,
  std.length Ds M, ts-guard-syms M GSyms,
  ts-sort-table Ds Sm, D = {{ @sigT nat lp:Sm }},
  rq-nat I NI, D0 = {{ @existT nat lp:Sm lp:NI lp:X0 }},
  ts-domain-clauses Ds Cs,
  (ts-sorts Ds => Cs => rf Form (rsyms GSyms []) F0 (rsyms PSyms FSyms)),
  ts-mono-sorts Ctx Ds FSyms Ms, std.map Ms (p\ i\ p = pr i _) MIs,
  ts-typing-axioms Ds Sm MIs FSyms TAs,
  std.map TAs (p\ a\ p = pr a _) TAFs, std.map TAs (p\ h\ p = pr _ h) TAHs,
  ts-imps TAFs F0 F1, ts-erase MIs F1 F,
  nano-attempt F C,
  std.assert! (fcert-syms F C _ O Objs T Fs Ps) "nano: the certificate is not translated",
  std.length Ps B, rq-nat B NB,
  std.assert! (ts-xrs M B [] F1 Ps Fs X, rq-list {{ pos }} rq-pos O OT, rfc Objs T CT)
    "nano: internal error (ts-xrs, rcert)",
  kindex Ps "true___" KT, kindex Ps "false___" KF,
  std.assert! (ts-rtable-s Sm Ds D D0 {{ Prop }} {{ fun _ : seq lp:D => True }} PSyms M "p:" Ps PT,
    ts-rtable-s Sm Ds D D0 D {{ fun _ : seq lp:D => lp:D0 }} FSyms 0 "f:" Fs FT,
    ts-arg-sorts Ds PSyms "p:" Ps PS, ts-arg-sorts Ds FSyms "f:" Fs FS,
    ts-out-sorts Ds FSyms Fs FO, ts-elements Sm Ms E) "nano: internal error (ts-rtable-s)",
  std.append TAHs Hs Hs1,
  coq.mk-app {{ @nanom_sound lp:KT lp:KF lp:PS lp:FS lp:FO lp:NB lp:X lp:OT lp:CT lp:Sm lp:D0 lp:E lp:FT lp:PT _ }}
    Hs1 P,
  nano-refine P G GL.

}}.

(* [nano] and [nano [h1; ..; hn]] (the facts h1 .. hn): the certificate
   of nano is checked by [vm_compute]. *)
Ltac nano_check := vm_compute; reflexivity.
Tactic Notation "nano" := elpi nano; nano_check.
Tactic Notation "nano" "[" ne_constr_list_sep(ls, ";") "]" :=
  elpi nano ltac_term_list:(ls); nano_check.

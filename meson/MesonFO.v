(* [meson [lem1; ...; lemn]]: first-order MESON.  Nothing in this file is
   trusted.

   The search (in Elpi) is model elimination with unification on the
   clauses of the lemmas, of the hypotheses and of the negated goal; the
   quantified variables are Elpi unification variables, renamed at each
   use of a clause.  From the proof found it keeps only the instances of
   the lemmas and hypotheses it used (Herbrand's theorem), adds them to
   the context as ordinary hypotheses, proved by applying the lemma to
   the terms found, and the propositional [meson] of Meson.v proves the
   goal from them, with its checker [meson_dec] or [meson_sound].

   Interface: the tactics [meson tags [l1; ..; ln]] and [rw_meson [l1;
   ..; ln]] (end of the file).  In order: the lemmas used by the proof
   terms ([meson_view], [meson_eqb], [meson_eqb_goal], [meson_skolem],
   [meson_skolem_in]), the other readings of a statement (database
   [meson.readings]), the Elpi tactics [meson_unfold_goal] and [meson_fo]
   (Skolemization, the search with unification, the instances and their
   proofs, equality, the order of the searches), the Ltac notations,
   [rw_meson]. *)

From elpi Require Import elpi.
From Stdlib Require Import Classical_Prop.
From mathcomp Require Import ssreflect ssrbool eqtype.
From Meson Require Export Meson.

(* A view [reflect P b] is the equivalence [P <-> b]. *)
Lemma meson_view (P : Prop) (b : bool) : reflect P b -> (P <-> is_true b).
Proof. by case=> H; split. Qed.

(* An equation between booleans is the equivalence [a <-> b]. *)
Lemma meson_eqb (a b : bool) : a = b -> (is_true a <-> is_true b).
Proof. by move=> ->. Qed.

(* The goal [a = b] between booleans is proved as [a <-> b] (when meson
   fails on [a = b]). *)
Lemma meson_eqb_goal (a b : bool) : (is_true a <-> is_true b) -> a = b.
Proof. by case: a; case: b => -[H1 H2] //; [rewrite H1 | rewrite H2]. Qed.

(* A case split that replaces a Skolem term by a variable: either
   [forall y, P y] holds, or [~ P y] for some y. *)
Lemma meson_skolem (T : Type) (P : T -> Prop) (G : Prop) :
  ((forall y, P y) -> G) -> (forall y, ~ P y -> G) -> G.
Proof.
move=> H1 H2; have [[y Hy]|Hn] := classic (exists y, ~ P y); first exact: H2 Hy.
by apply: H1 => y; apply: NNPP => Hy; apply: Hn; exists y.
Qed.

(* The same in one case, given a value x of T (the drinker's paradox): for
   some y, [P y] implies [forall z, P z]. *)
Lemma meson_skolem_in (T : Type) (P : T -> Prop) (G : Prop) (x : T) :
  (forall y, (P y -> forall z, P z) -> G) -> G.
Proof.
move=> H; have [[y Hy]|Hn] := classic (exists y, ~ P y).
  by apply: (H y) => /Hy.
by apply: (H x) => _ z; apply: NNPP => Hz; apply: Hn; exists z.
Qed.

(* The other readings of a statement (tags of Meson.v):
   - unfolding: an atom whose head is a constant that may be unfolded
     (tags nounfold, unfold) and whose head normal form ([unfold-head]) is a product is
     read as this product (the proof is the same, Rocq checks the
     conversion);
   - views: a conclusion [reflect P b] is read as [P <-> b] (tag
     noviews, the proof is [meson_view]).
   - boolean equations: a conclusion [b1 = b2] between booleans is read as
     [b1 <-> b2] ([meson_eqb]), in a second search only ([eqb-on]). *)
Elpi Db meson.readings lp:{{

% Settings and unfolding, from meson.db (Meson.v).
pred unfold-ok constant.
pred views-on.
% [eqb-on]: the boolean equations of the statements are read as
% equivalences.
pred eqb-on.
pred unfold-head term -> term.
pred beta term -> term.

% [unfold-prod A B]: B is the head normal form of the atom A
% ([unfold-head]), a product.  The connective [~] is not an atom.
pred unfold-prod term -> term.
unfold-prod {{ ~ _ }} _ :- !, fail.
unfold-prod A B :- unfold-head A B, B = prod _ _ _.

% [reading S P S1 P1]: P1 is a proof of S1, another reading of the
% statement S proved by P: its conclusion (after the variables and
% premises) unfolded, read as an equivalence, or, for [exists x, Q x], read
% as [(forall x, Q x -> False) -> False] (its universal is then a premise,
% Skolemized as the others).
pred reading term, term -> term, term.
reading (prod N T B) P (prod N T B1) (fun N T P1) :- !,
  @pi-decl N T x\ reading (B x) {coq.mk-app P [x]} (B1 x) (P1 x).
reading A P B P :- unfold-prod A B, !.
reading A P {{ lp:H -> False }} (fun `h` H Pf) :- ex-parts A Ind _ Args N T Fs, !,
  H = prod N T H1, (pi x\ prems Fs x {{ False }} (H1 x)),
  pi h\ coq.mk-app Ind {std.append Args [{{ False }}, h, P]} (Pf h).
reading {{ reflect lp:X lp:Bo }} P {{ lp:X <-> is_true lp:Bo }} {{ meson_view lp:X lp:Bo lp:P }} :-
  views-on.
reading {{ @eq bool lp:A lp:B }} P {{ is_true lp:A <-> is_true lp:B }} {{ meson_eqb lp:A lp:B lp:P }} :-
  views-on, eqb-on.
% [ex-parts A Ind Intro Args N T Fs]: A is [exists N : T, F N] (Fs = [F])
% or [exists2 N : T, F N & G N] (Fs = [F, G]), with its arguments Args,
% its eliminator Ind and its constructor Intro.
pred ex-parts term -> term, term, list term, name, term, list (term -> term).
ex-parts {{ @ex lp:T lp:Q }} {{ @ex_ind }} {{ @ex_intro }} [T, Q] N T [F] :- Q = fun N _ F.
ex-parts {{ @ex2 lp:T lp:Q lp:R }} {{ @ex2_ind }} {{ @ex_intro2 }} [T, Q, R] N T [F, G] :-
  Q = fun N _ F, R = fun _ _ G.

% [prems Fs X B R]: R is [F1 X -> .. -> Fn X -> B].
pred prems list (term -> term), term, term -> term.
prems [] _ B B.
prems [F|Fs] X B (prod `_` (F X) (_\ R)) :- prems Fs X B R.

% [readings P S Rs]: S proved by P and its other readings; a statement
% whose conclusion is a conjunction or an equivalence is replaced by its
% two parts ([concl-part]).
pred readings term, term -> list (pair term term).
readings P S Rs :- concl-part 1 S P S1 P1, !, concl-part 2 S P S2 P2,
  std.append {readings P1 S1} {readings P2 S2} Rs.
readings P S [pr P S|Rs] :-
  if (reading S P S1 P1)
     (readings P1 S1 Rs)
     (Rs = []).

% [concl-part I S P S1 P1]: S1, proved by P1, is S with its conclusion
% (after the variables and premises) [A /\ B] replaced by A (I = 1) or B
% (I = 2), [A <-> B] by [A -> B] or [B -> A]: the universals hidden in
% A and B are then reached as premises or conclusions (views [reflect P
% b] with a quantified P, read as [P <-> b]).
pred concl-part int, term, term -> term, term.
concl-part I (prod N T B) P (prod N T B1) (fun N T P1) :- !,
  @pi-decl N T x\ concl-part I (B x) {coq.mk-app P [x]} (B1 x) (P1 x).
concl-part 1 {{ lp:A /\ lp:B }} P A {{ @proj1 lp:A lp:B lp:P }}.
concl-part 2 {{ lp:A /\ lp:B }} P B {{ @proj2 lp:A lp:B lp:P }}.
concl-part 1 {{ lp:A <-> lp:B }} P {{ lp:A -> lp:B }} {{ @proj1 (lp:A -> lp:B) (lp:B -> lp:A) lp:P }}.
concl-part 2 {{ lp:A <-> lp:B }} P {{ lp:B -> lp:A }} {{ @proj2 (lp:A -> lp:B) (lp:B -> lp:A) lp:P }}.

}}.

(* [meson_unfold_goal] fails, or unfolds the goal when it is an atom whose
   δβ-head-normal form is a product, so that [intros] can go on. *)
Elpi Tactic meson_unfold_goal.
Elpi Accumulate Db meson.db.
Elpi Accumulate Db meson.readings.
Elpi Accumulate lp:{{
solve (goal _ _ G _ Args as Goal) GL :- with-tags Args (unfold-prod G G1) _, !, refine {{ (_ : lp:G1) }} Goal GL.
solve _ _ :- coq.ltac.fail _ "meson: nothing to unfold".
}}.

(* The preprocessor (prep/, shared with nano), with the profile of
   mathcomp's booleans (PrepMathcomp). *)
From Prep Require Export Prep PrepMathcomp.
From Prep.elpi Extra Dependency "mono.elpi" as prep_mono.
From Prep.elpi Extra Dependency "ho.elpi" as prep_ho.

Elpi Tactic meson_fo.
Elpi Accumulate Db meson.db.
Elpi Accumulate Db meson.readings.
Elpi Accumulate Db prep.hooks.
Elpi Accumulate File prep_mono.
Elpi Accumulate File prep_ho.
Elpi Accumulate lp:{{

% A statement [forall x1 .. xn, A1 -> .. -> Am -> B] (variables and
% premises in any order) is read as [qall T1 (x1\ .. qbody (A1 -> .. -> B))]:
% the variables in front, the premises kept in order.  A premise
% [exists z, C z] gives a variable z and the premise C z ([exists2 z, C z
% & D z]: the premises C z and D z).
data qform.
symb qall : term -> (term -> qform) -> qform.
symb qbody : term -> qform.

pred quant term -> qform.
quant {{ ~ lp:A }} Q :- !, quant (prod `_` A (_\ {{ False }})) Q.
quant (prod _ A (_\ B)) (qall T Q) :- is-prop A, ex-parts A _ _ _ _ T Fs, !,
  @pi-decl `z` T z\ sigma B1\ prems Fs z B B1, quant B1 (Q z).
quant (prod _ A (_\ B)) Q :- is-prop A, !, quant B QB, push A QB Q.
quant (prod N T B) (qall T Q) :- !, @pi-decl N T x\ quant (B x) (Q x).
quant B (qbody B).

pred push term, qform -> qform.
push A (qall T Q) (qall T Q1) :- pi x\ push A (Q x) (Q1 x).
push A (qbody B) (qbody (prod `_` A (_\ B))).

% Universals in negative position (Skolemization: Harrison's Handbook,
% section 3.6; HOL Light's MESON Skolemizes every statement).  A premise A
% that is a universal, or an atom that unfolds to one (tags nounfold,
% unfold), gets a definition [forall ps, B -> A] (B: A unfolded, ps: the
% variables of the statement that occur in A), proved by [fun ps h => h]:
% what HOL Light's MESON gets when the definition is given as a theorem.
% The universals of B in negative position become Skolem terms [sk ps],
% for the search only: in the ground instances each one is replaced by a
% variable from a case split ([split-term]), so no choice axiom is needed.
% [sk-bind T D (sk\ R)]: R with a Skolem function sk of type T for the
% formula D ([fun ps => forall y, P y], maybe an atom to unfold).
data skt.
symb sk-bind : term -> term -> (term -> skt) -> skt.
symb sk-done : term -> skt.

data skdef.
symb sk-def : term -> term -> skdef.

% [defs-of Xs S Ds0 Ds]: Ds is Ds0 with the definitions (proofs and
% statements) of the premises of S; Xs: the variables in scope.
data bv.
symb bv : name -> term -> term -> bv.

pred defs-of list bv, term, list (pair term term) -> list (pair term term).
defs-of Xs {{ ~ lp:A }} D0 D :- !, def-neg Xs A D0 D.
defs-of Xs (prod _ A (_\ B)) D0 D :- is-prop A, !, def-neg Xs A D0 D1, defs-of Xs B D1 D.
defs-of Xs (prod N T F) D0 D :- !, @pi-decl N T x\ defs-of [bv N T x|Xs] (F x) D0 D.
defs-of _ _ D D.

pred def-neg list bv, term, list (pair term term) -> list (pair term term).
def-neg Xs (prod _ A (_\ B)) D0 D :- is-prop A, !, def-neg Xs B D0 D.
def-neg Xs (prod _ T _ as P) D0 D :- not (is-prop T), !, def-add Xs P P D0 D.
def-neg Xs A D0 D :- unfold-prod A (prod N T F), not (is-prop T), !, def-add Xs (prod N T F) A D0 D.
def-neg _ _ D D.

% [def-add Xs B A Ds0 Ds]: the definition [forall ps, B -> A] added.
pred def-add list bv, term, term, list (pair term term) -> list (pair term term).
def-add Xs B A D0 D :-
  def-close Xs (prod `_` B (_\ A)) (fun `h` B (h\ h)) S P,
  if (std.exists D0 (d\ sigma S1\ d = pr _ S1, S1 == S)) (D = D0) (D = [pr P S|D0]).

% [def-close Xs S P S1 P1]: S1 is the statement S, P1 its proof P, for
% all the variables of Xs (the last one first) that occur in S.
pred def-close list bv, term, term -> term, term.
def-close [] S P S P.
def-close [bv N T X|Xs] S P S2 P2 :- occurs X S, !,
  (pi z\ copy X z =!=> (copy S (S1 z), copy P (P1 z))),
  def-close Xs (prod N T S1) (fun N T P1) S2 P2.
def-close [_|Xs] S P S2 P2 :- def-close Xs S P S2 P2.

% [sk-top S R]: R is the definition S with its premise Skolemized.
pred sk-top term -> skt.
sk-top (prod N A (_\ B)) R :- is-prop A, !, sk-neg A RA, sk-map RA (a\ r\ r = prod N a (_\ B)) R.
sk-top (prod N T F) R :-
  (@pi-decl N T x\ sk-top (F x) (RF x)), sk-hoist N T RF H,
  sk-map H (f\ r\ sigma B\ f = fun _ _ B, r = prod N T B) R.

% [sk-neg A R]: R is A with its universals in negative position (those of
% A as a premise) Skolemized.
pred sk-neg term -> skt.
sk-neg (prod N A (_\ B)) R :- is-prop A, !, sk-neg B RB, sk-map RB (b\ r\ r = prod N A (_\ b)) R.
sk-neg (prod N T F as P) (sk-bind T P R) :- not (is-prop T), !, @pi-decl N T y\ sk-neg (F y) (R y).
sk-neg A R :- unfold-prod A (prod N T F), not (is-prop T), !,
  R = sk-bind T A R1, @pi-decl N T y\ sk-neg (F y) (R1 y).
sk-neg A (sk-done A).

% [sk-hoist N T R H]: R x is a reading under the variable x : T; in H the
% Skolem functions are taken out of the binder (they get the argument x)
% and the statement is [fun x : T => ..].
pred sk-hoist name, term, (term -> skt) -> skt.
sk-hoist N T (x\ sk-done (S x)) (sk-done (fun N T S)).
sk-hoist N T (x\ sk-bind (Ty x) (D x) (R x)) (sk-bind (prod N T Ty) (fun N T D) H) :-
  pi s\ sk-hoist N T (x\ R x (app [s, x])) (H s).

pred sk-map skt, (pred term -> term) -> skt.
sk-map (sk-done S) F (sk-done S1) :- F S S1.
sk-map (sk-bind T D R) F (sk-bind T D R1) :- pi s\ sk-map (R s) F (R1 s).

% [sk-open Rs Ds Ss K]: the Skolem functions of the readings Rs are
% declared, and K is called with the statements and their Skolem
% functions; Ds: the Skolem functions of the current reading.
pred sk-open list skt, list skdef, list (pair term (list skdef)),
  (pred list (pair term (list skdef))).
sk-open [] _ Ss K :- K {std.rev Ss}.
sk-open [sk-done S|Rs] Ds Ss K :- beta S S1, sk-open Rs [] [pr S1 {std.rev Ds}|Ss] K.
sk-open [sk-bind T D R|Rs] Ds Ss K :-
  beta T T1, beta D D1, new_int I, Id is "meson_sk" ^ int_to_string I, coq.id->name Id N,
  @pi-decl N T1 s\ sk-open [R s|Rs] [sk-def s D1|Ds] Ss K.

pred has-sk list skdef, term.
has-sk Ds T :- std.exists Ds (d\ sigma S\ d = sk-def S _, occurs S T).

% [subst-args D As R]: R is the body of [fun xs => ..] D for the values As.
pred subst-args term, list term -> term.
subst-args (fun _ _ F) [A|As] R :- !, subst-args (F A) As R.
subst-args D [] D.

% [split-term Ds Ctx Os Ps G T]: T proves G from the instances Ps (proofs
% and statements); Os: the Skolem terms [s ts] of the instances, each with
% the formula [forall y, P y] it stands for.  They are replaced one at a
% time (one whose formula and arguments have no Skolem term) by a new
% variable y: with a variable of the same type in Ctx, by [meson_skolem_in]
% (one case, with the hypothesis [P y -> forall y, P y]), else by the case
% split [meson_skolem] (either the formula holds, and the instances with
% [s ts] are dropped, or [~ P y]).  At a leaf the goal [F1 -> .. -> Fn ->
% G] is given through [@id] (a cast would show the types of the proofs).
pred split-term list skdef, list (pred), list (pair term term), list (pair term term),
  term -> term.
split-term Ds Ctx Os Ps G T :-
  std.mem Os (pr O A), head-args O As, not (std.exists [A|As] (has-sk Ds)),
  (A = prod N Ty Q ; unfold-prod A (prod N Ty Q)), !,
  std.filter Os (o\ sigma O1\ o = pr O1 _, not (O1 == O)) Os1,
  P = fun N Ty Q,
  if (std.mem Ctx (decl V _ Ty1), Ty1 == Ty)
     (F = fun N Ty T2, T = {{ meson_skolem_in lp:Ty lp:P lp:G lp:V lp:F }},
      pi y\ decl y N Ty ==> sigma H\ H = prod `_` (Q y) (_\ A),
        T2 y = fun `h` H (h\ T3 y h),
        pi h\ decl h `h` H ==> split-replace Ds [decl y N Ty|Ctx] O y Os1 Ps G (T3 y h))
     (F1 = fun `h` A T1, F2 = fun N Ty T2,
      T = {{ meson_skolem lp:Ty lp:P lp:G lp:F1 lp:F2 }},
      (pi h\ decl h `h` A ==> split-term Ds Ctx Os1 Ps G (T1 h)),
      (pi y\ decl y N Ty ==> sigma NQ\ NQ = app [{{ not }}, Q y],
         T2 y = fun `h` NQ (h\ T3 y h),
         pi h\ decl h `h` NQ ==> split-replace Ds [decl y N Ty|Ctx] O y Os1 Ps G (T3 y h))).
split-term Ds _ _ Ps G T :-
  std.filter Ps (p\ sigma Pf F\ p = pr Pf F, not (has-sk Ds F), not (has-sk Ds Pf)) Ps1,
  std.fold-right Ps1 G (p\ t\ r\ sigma Pf F\ p = pr Pf F, r = prod `_` F (_\ t)) FG,
  std.map Ps1 (p\ pf\ sigma F\ p = pr pf F) Pfs,
  coq.mk-app {{ @id lp:FG _ }} Pfs T.

% [split-replace .. O V ..]: split-term after the replacement of O by V.
pred split-replace list skdef, list (pred), term, term, list (pair term term),
  list (pair term term), term -> term.
split-replace Ds Ctx O V Os Ps G T :-
  (copy O V =!=> (std.map Os copy-pair Os1, std.map Ps copy-pair Ps1)),
  split-term Ds Ctx Os1 Ps1 G T.

pred copy-pair pair term term -> pair term term.
copy-pair (pr A B) (pr A1 B1) :- copy A A1, copy B B1.

% [instance Ctx S P Vs Pf F]: Pf proves F, the body of the statement S of
% the proof P for the values Vs of its variables, in the order of [quant].
% A value left free by the search is a variable of Ctx of the same type
% (types may be empty: without one, Rocq rejects the instance).
pred instance list (pred), term, term, list term -> term, term.
instance Ctx {{ ~ lp:A }} P Vs Pf F :- !, instance Ctx (prod `_` A (_\ {{ False }})) P Vs Pf F.
instance Ctx (prod _ A (_\ B)) P [V|Vs] Pf F :- is-prop A, ex-parts A _ Intro Args _ T Fs, !,
  ground-var Ctx T V, coq.mk-app Intro {std.append Args [V]} W,
  instance-ex Ctx Fs V W B P Vs Pf F.
instance Ctx (prod _ A (_\ B)) P Vs (fun `h` A Pf) (prod `_` A (_\ F)) :- is-prop A, !,
  pi h\ instance Ctx B {coq.mk-app P [h]} Vs (Pf h) F.
instance Ctx (prod _ T B) P [V|Vs] Pf F :- !,
  ground-var Ctx T V, instance Ctx (B V) {coq.mk-app P [V]} Vs Pf F.
instance _ S P [] P S.

% [instance-ex Ctx Fs V W B P Vs Pf F]: [instance] of B after the premises
% Fs V of an existential premise of P; W applied to their proofs proves
% that premise.
pred instance-ex list (pred), list (term -> term), term, term, term, term, list term -> term, term.
instance-ex Ctx [] _ W B P Vs Pf F :- instance Ctx B {coq.mk-app P [W]} Vs Pf F.
instance-ex Ctx [G|Gs] V W B P Vs (fun `h` (G V) Pf) (prod `_` (G V) (_\ F)) :-
  pi h\ instance-ex Ctx Gs V {coq.mk-app W [h]} B P Vs (Pf h) F.

pred ground-var list (pred), term, term.
ground-var Ctx T V :- var V, !, std.mem Ctx (decl V _ T1), T1 == T, !.
ground-var _ _ _.

% A clause comes from the hypothesis K with the variables Vs ([ins K Vs]),
% or from the negated goal.  The variables are universally quantified in
% the rules, so each use of a rule renames them.
symb ins : int -> list term -> inst.
symb goal-clause : inst.

pred qrules int, qform, list term -> list (pred).
qrules K (qall T Q) Vs Rs :-
  (@pi-decl `x` T x\ qrules K (Q x) [x|Vs] (L x)), distribute L Rs.
qrules K (qbody B) Vs Rs :-
  std.rev Vs RVs, clausal-form B {{ true }} _ _ Cs,
  std.map RVs (x\ p\ sigma T\ decl x _ T, p = pr x T) VTs,
  std.flatten {std.map Cs (clause-rules (ins K RVs))} Rs0,
  std.map Rs0 (r\ r1\ r1 = (r :- typed-vars VTs)) Rs.

pred distribute (term -> list (pred)) -> list (pred).
distribute (_\ []) [].
distribute (x\ [A x|L x]) [(pi x\ A x)|R] :- distribute L R.

% Types of the variables of the clauses: each use of a clause declares,
% for each of its variables X of type T, the Elpi constraint [typed X T]:
% when X and T are ground, Rocq checks that X has type T.  So Elpi's
% unification, which ignores types, does not build atoms with a ground
% part of the wrong type, which Rocq's unification is not given (it raised
% the anomaly "conversion was given unreduced term (FLambda)" on
% bigop.big_nat_recr of the boot scan).
pred typed-vars list (pair term term).
typed-vars VTs :- std.forall VTs (p\ sigma X T\ p = pr X T, typed X T).

func typed term, term.
typed X T :- uvars-of [X, T] [] Us, not (Us = []), !, declare_constraint (typed X T) Us.
typed X T :- coq.typecheck X T ok, !.

% [uvars-of Ts Us0 Us]: Us is Us0 with the unification variables of Ts.
pred uvars-of list term, list term -> list term.
uvars-of [] U U.
uvars-of [X|Xs] U0 U :- var X, !, uvars-of Xs [X|U0] U.
uvars-of [app L|Xs] U0 U :- !, uvars-of L U0 U1, uvars-of Xs U1 U.
uvars-of [fun _ T F|Xs] U0 U :- !, uvars-of [T] U0 U1, (pi x\ uvars-of [F x] U1 U2), uvars-of Xs U2 U.
uvars-of [prod _ T F|Xs] U0 U :- !, uvars-of [T] U0 U1, (pi x\ uvars-of [F x] U1 U2), uvars-of Xs U2 U.
uvars-of [_|Xs] U0 U :- uvars-of Xs U0 U.

% The search of Meson.v with unification: a literal larger than the
% term size (tag size) is not refuted (unification can make terms grow
% exponentially), and reduction and extension also unify ([unify-lit])
% after the identical matches.
:before "refute:reduction"
refute L _ _ _ _ _ :- not (lit-fits L), !, fail.
:before "refute:extension"
refute L _ Q N N red :- compl L C, std.mem Q C1, step, unify-lit C C1.
extension C I R :- contra C1 I R, not (C1 = C), step, unify-lit C C1.

% [lit-fits L]: the atom of L has at most the term size nodes (tag
% size); [fits T N M]: T has at most N nodes, M is what is left (the
% traversal stops as soon as N is passed, so it costs at most N steps).
pred lit-fits lit.
lit-fits (pos A) :- term-size-limit S, fits A S _.
lit-fits (neg A) :- term-size-limit S, fits A S _.

pred fits term, int -> int.
fits _ N _ :- N =< 0, !, fail.
fits (app L) N M :- !, N1 is N - 1, fits-list L N1 M.
fits (prod _ T F) N M :- !, N1 is N - 1, fits T N1 N2, pi x\ fits (F x) N2 M.
fits (fun _ T F) N M :- !, N1 is N - 1, fits T N1 N2, pi x\ fits (F x) N2 M.
fits (let _ T V F) N M :- !, N1 is N - 1, fits T N1 N2, fits V N2 N3,
  pi x\ fits (F x) N3 M.
fits (match A R Bs) N M :- !, N1 is N - 1, fits-list [A, R|Bs] N1 M.
fits (fix _ _ T F) N M :- !, N1 is N - 1, fits T N1 N2, pi x\ fits (F x) N2 M.
fits _ N M :- M is N - 1.

pred fits-list list term, int -> int.
fits-list [] N N.
fits-list [X|Xs] N M :- fits X N N1, fits-list Xs N1 M.

% [unify-lit C C1]: Elpi's unification, else first-order unification on
% curried applications ([unif]), else (unless the tag noconv is given)
% Rocq's unification, only when one atom is ground (on two open atoms it
% can run for minutes, not stopped by [timeout]).  A match is kept only
% when it leaves both atoms ground: an evar left by Rocq is outside Elpi's
% pattern fragment, an error rather than a failure.  A failure of Rocq's
% unification slower than 5 ms is cached for the rest of the search (the
% same problem comes back at each depth), keyed by [skel], then [freeze];
% an if-then-else, so that backtracking after a success records nothing.
pred unify-lit lit, lit.
unify-lit C C :- !.
unify-lit (pos A) (pos B) :- unify-atom A B.
unify-lit (neg A) (neg B) :- unify-atom A B.

pred unify-atom term, term.
unify-atom A B :- unif A B, !.
unify-atom A B :- conv-unify, (ground_term A ; ground_term B), not (clash A B),
  type-binders A, type-binders B, !, step,
  unify-failures S, open_safe S Fs, skel A SA, skel B SB,
  not (known-failure Fs SA SB A B),
  gettimeofday T0,
  if (coq.unify-eq A B ok, ground_term A, ground_term B) true
     (gettimeofday T1, D is T1 - T0,
      if (D > 0.005) (freeze [A, B] K, stash_in_safe S (pr [SA, SB] K)) true, fail).

% [type-binders A]: the types of the λ-binders of A that are unification
% variables are declared to be types.  Rocq-Elpi gives such a variable to
% Rocq as an evar, of unknown type otherwise, and Rocq's unification then
% stopped with an anomaly ("in retyping: Not a sort",
% bigop.sub_le_big_seq, finset.subset_le_big_cond of the boot scan).
pred type-binders term.
type-binders (app L) :- !, std.forall L type-binders.
type-binders (fun _ T F) :- !, (if (var T) (coq.typecheck-ty T _ ok) true), pi x\ type-binders (F x).
type-binders (prod _ T F) :- !, type-binders T, pi x\ type-binders (F x).
type-binders _.

pred known-failure list (pair (list term) (list term)), term, term, term, term.
known-failure Fs SA SB A B :-
  std.exists Fs (f\ sigma K\ f = pr [SA, SB] K), !,
  freeze [A, B] K, std.mem! Fs (pr [SA, SB] K).

% [skel A S]: S is the head of A and the heads of its arguments, when they
% are constants (inductive types, constructors), [True] for the other
% subterms: a closed term, cheap to compute.
pred skel term -> term.
skel (app [H|As]) (app [H1|As1]) :- !, skel-head H H1, std.map As skel-head As1.
skel A A1 :- skel-head A A1.

pred skel-head term -> term.
skel-head (global _ as G) G :- !.
skel-head (pglobal G _) (global G) :- !.
skel-head (app [H|_]) H1 :- !, skel-head H H1.
skel-head _ {{ True }}.

pred unify-failures -> safe.

% [freeze Ts Ks]: Ks is Ts with each unification variable (an applied one
% as a whole, compared with [==]) and each name replaced by a mark, a
% primitive string; the variables are numbered by order of first
% occurrence, so that problems equal up to renaming have the same key, a
% closed term (it is kept in a safe).
pred freeze list term -> list term.
freeze Ts Ks :-
  (pi X Vs M Vs1\ fold-map X Vs M Vs1 :- var X, !, uvar-mark X Vs M Vs1) ==>
  (pi X Vs M\ fold-map X Vs M Vs :- name X, !, mark "meson_name_" X M) ==>
  std.fold-map Ts [] fold-map Ks _.

% [uvar-mark X Vs M Vs1]: M marks X by its position in Vs, the variables
% met so far; Vs1 is Vs with X added at the end if it is new.
func uvar-mark term, list term -> term, list term.
uvar-mark X Vs M Vs1 :-
  if (position X Vs 0 N) (Vs1 = Vs) (std.length Vs N, std.append Vs [X] Vs1),
  mark "meson_var_" N M.

pred position term, list term, int -> int.
position X [V|_] N N :- V == X, !.
position X [_|Vs] K N :- K1 is K + 1, position X Vs K1 N.

func mark string, A -> term.
mark Prefix X (primitive (pstring P)) :- S is Prefix ^ {std.any->string X}, coq.string->pstring S P.

% [clash A B]: A and B are not convertible, since they have different rigid
% heads at the same place under equal rigid heads (the clash rule of
% Martelli and Montanari's unification); Rocq's unification is not called
% then (it may unfold constants for seconds before failing).
pred clash term, term.
clash A B :- rigid-head A HA, rigid-head B HB, not (HA == HB), !.
clash (app [H|As]) (app [H1|Bs]) :- rigid-head H H, H == H1,
  std.length As N, std.length Bs N, std.exists2 As Bs clash.

% [rigid-head A H]: the head H of A is a variable of the context (not a
% local definition), a constructor or an inductive type.
pred rigid-head term -> term.
rigid-head (app [H|_]) R :- !, rigid-head H R.
rigid-head H H :- name H, !, not (def H _ _ _).
rigid-head (global (indc _) as H) H :- !.
rigid-head (global (indt _) as H) H.

% [unif A B]: first-order unification where [F a1 .. ak], F a variable of
% a lemma, and [g b1 .. bn] (n > k) give F := g b1 .. b(n-k) (Elpi's
% unification compares the lists of arguments: it fails there).
pred unif term, term.
unif A B :- var A, !, A = B.
unif A B :- var B, !, A = B.
unif (app [app L|As]) B :- !, std.append L As C, unif (app C) B.
unif A (app [app L|Bs]) :- !, std.append L Bs C, unif A (app C).
unif (app [F|As]) (app Bs) :- var F, !, unif-spine F As Bs.
unif (app Bs) (app [F|As]) :- var F, !, unif-spine F As Bs.
unif (app As) (app Bs) :- !, std.length As N, std.length Bs N, std.forall2 As Bs unif.
unif (fun _ T F) (fun _ U G) :- !, unif T U, pi x\ unif (F x) (G x).
unif (prod _ T F) (prod _ U G) :- !, unif T U, pi x\ unif (F x) (G x).
unif A B :- A = B.

pred unif-spine term, list term, list term.
unif-spine F As Bs :-
  M is {std.length Bs} - {std.length As}, M > 0,
  std.split-at M Bs Hd Tl,
  if (Hd = [H]) (F = H) (F = app Hd),
  std.forall2 As Tl unif.

% The instances used by a tableau.
pred instances tab, list inst -> list inst.
instances red Is Is.
instances (ext I Ts) Is0 Is :- std.fold Ts [I|Is0] instances Is.

pred same-inst inst, inst.
same-inst (ins K Vs) (ins K Ws) :- std.forall2 Vs Ws (x\ y\ x == y).

pred undup list inst, list inst -> list inst.
undup [] _ [].
undup [goal-clause|Is] Seen R :- !, undup Is Seen R.
undup [I|Is] Seen R :- std.exists Seen (same-inst I), !, undup Is Seen R.
undup [I|Is] Seen [I|R] :- undup Is [I|Seen] R.

% A hypothesis of the context without variables is not added again.
pred new-hyp list (pred), list (pair term term), inst.
new-hyp Ctx Hs (ins K Vs) :-
  not (Vs = [], std.nth K Hs (pr P _), std.mem! Ctx (decl P _ _)).

% [check-instances Ctx Hs SDs T Ps Os]: Ps are the proofs and statements
% of the instances used by the tableau T, Hs the hypotheses (proofs and
% statements), SDs their Skolem functions, Os the Skolem terms of the
% instances used, with their formulas.  Rocq checks each proof against
% its statement (up to conversion).
pred check-instances list (pred), list (pair term term), list (list skdef), tab ->
  list (pair term term), list (pair term term).
check-instances Ctx Hs SDs T Ps Os :-
  std.rev {instances T []} Is0, undup Is0 [] Is1,
  std.filter Is1 (new-hyp Ctx Hs) Is,
  std.map Is (i\ p\ sigma K Vs P S Pf F\ i = ins K Vs, std.nth K Hs (pr P S),
     instance Ctx S P Vs Pf F, coq.typecheck Pf F ok, p = pr Pf F) Ps,
  std.flatten {std.map Is1 (i\ os\ sigma K Vs\ i = ins K Vs,
    std.map {std.nth K SDs} (d\ o\ sigma S D\ d = sk-def S D,
      o = pr {coq.mk-app S Vs} {subst-args D Vs}) os)} Os.

% Equality with the equality axioms, as HOL Light's MESON
% (create_equality_axioms in meson.ml): reflexivity, [x = y -> x = z ->
% y = z] (symmetry and transitivity) and, for each symbol H applied to n
% arguments and each position j, the congruence axiom [aj = y ->
% H a1 .. an = H a1 .. y .. an] ([.. -> H a1 .. an -> H a1 .. y .. an]
% for a predicate), as lemmas with their proofs.  [Syms]: the symbols of
% the statements ([syms-of]).
pred eq-axioms list (pair term int) -> list (pair term term).
eq-axioms Syms [Refl, Trans|Congs] :- refl-axiom Refl, trans-axiom Trans,
  std.filter Syms (s\ not (s = pr {{ @eq }} _)) Syms1,
  std.flatten {std.map Syms1 cong-axioms} Congs.

% [syms-of T S0 S]: the symbols of T, with their numbers of arguments.
pred syms-of term, list (pair term int) -> list (pair term int).
syms-of (app [H|As]) S0 S :- !, std.length As N,
  if (sym-ok H, not (std.mem! S0 (pr H N))) (S1 = [pr H N|S0]) (S1 = S0),
  std.fold As S1 syms-of S.
syms-of (prod _ T F) S0 S :- !, syms-of T S0 S1, pi x\ syms-of (F x) S1 S.
syms-of (fun _ T F) S0 S :- !, syms-of T S0 S1, pi x\ syms-of (F x) S1 S.
syms-of _ S S.

pred sym-ok term.
sym-ok (global _).
sym-ok (pglobal _ _).
sym-ok X :- name X, decl X _ _.

% Reflexivity, and [x = y -> x = z -> y = z] (symmetry and transitivity),
% with their proofs.
func refl-axiom -> pair term term.
refl-axiom (pr {{ fun (A : Type) (x : A) => @Logic.eq_refl A x }} {{ forall (A : Type) (x : A), @eq A x x }}).

func trans-axiom -> pair term term.
trans-axiom (pr {{ fun (A : Type) (x y z : A) (e1 : @eq A x y) (e2 : @eq A x z) => @Logic.eq_ind A x (fun w : A => @eq A w z) e2 y e1 }}
                {{ forall (A : Type) (x y z : A), @eq A x y -> @eq A x z -> @eq A y z }}).

pred cong-axioms pair term int -> list (pair term term).
cong-axioms (pr H N) Ax :-
  coq.typecheck H Ty ok,
  std.map-filter {std.iota N} (j\ a\ sigma S P\ cong-build H Ty N j [] S P,
    coq.typecheck P S ok, a = pr P S) Ax, !.
cong-axioms _ [].

% [cong-build H Ty K J ArgsRev S P]: the statement S and the proof P of the
% congruence axiom of H (of type Ty after the arguments ArgsRev, K
% arguments left) for the argument at position J, whose type is neither a
% sort nor a proposition.
pred cong-build term, term, int, int, list term -> term, term.
cong-build H _ 0 J ArgsRev S P :- !,
  std.rev ArgsRev Args, std.nth J Args X,
  coq.typecheck X TJ ok, coq.typecheck TJ STJ ok,
  coq.reduction.lazy.whd STJ (sort (typ _)), not (coq.reduction.lazy.whd TJ (sort _)),
  coq.mk-app H Args L, coq.typecheck L R ok,
  (pi z\ sigma As\ replace-nth J z Args As, coq.mk-app H As (Lz z)),
  F = fun `z` TJ Lz,
  if (coq.reduction.lazy.whd R (sort prop))
     (S = prod `y` TJ (y\ prod `_` {{ @eq lp:TJ lp:X lp:y }} (_\ prod `_` L (_\ Lz y))),
      P = fun `y` TJ (y\ fun `e` {{ @eq lp:TJ lp:X lp:y }} (e\ fun `h` L (h\
            {{ @Logic.eq_ind lp:TJ lp:X lp:F lp:h lp:y lp:e }}))))
     (S = prod `y` TJ (y\ prod `_` {{ @eq lp:TJ lp:X lp:y }} (_\ app [{{ @eq }}, R, L, Lz y])),
      P = fun `y` TJ (y\ fun `e` {{ @eq lp:TJ lp:X lp:y }} (e\
            {{ @Logic.f_equal lp:TJ lp:R lp:F lp:X lp:y lp:e }}))).
cong-build H Ty K J ArgsRev (prod N T S1) (fun N T P1) :-
  coq.reduction.lazy.whd Ty (prod N T F), K1 is K - 1,
  @pi-decl N T x\ cong-build H (F x) K1 J [x|ArgsRev] (S1 x) (P1 x).

pred replace-nth int, term, list term -> list term.
replace-nth 0 Z [_|Xs] [Z|Xs] :- !.
replace-nth J Z [X|Xs] [X|Ys] :- J1 is J - 1, replace-nth J1 Z Xs Ys.

% Equality with Brand's modification method, the last search (D. Brand, Proving
% theorems with the modification method, SIAM J. Comput. 4, 1975; the
% E-, S- and T-modifications of Harrison's Handbook, section 4.8,
% eqelim.ml), done on the statements with their proofs.
% - E ([flatten]): an argument s of a function or of a predicate inside
%   an atom (not a side of an equation), which is not a variable of the
%   statement, is replaced by a new variable w with the premise [s = w],
%   until there is none left; only the arguments whose type is the type
%   of an equation of the statements are replaced (no other equation can
%   be derived).  Proof: [eq_ind] ([B s] is [forall w, s = w -> B w]).
% - S and T ([tmodify]): a statement whose conclusion is an equation
%   [s = t] is replaced by [.. -> t = w -> s = w] and [.. -> s = w -> t = w]
%   (proofs: [eq_trans], [eq_sym]).
% Then reflexivity is the only equality axiom needed, no congruence;
% [x = y -> x = z -> y = z] (symmetry and transitivity) is added only when
% an equation is left in a positive position that is not a conclusion.
pred brand-axioms list (pair term term) -> list (pair term term).
brand-axioms Hs [Refl|Trans] :- refl-axiom Refl,
  if (std.exists Hs (h\ sigma S\ h = pr _ S, pos-eq-spine S)) (trans-axiom T, Trans = [T]) (Trans = []).

% [tmodify H Hs]: the S- and T-modifications of the statement and proof H.
pred tmodify pair term term -> list (pair term term).
tmodify (pr P S) [pr P1 S1, pr P2 S2] :- tmod 1 S P S1 P1, !, tmod 2 S P S2 P2.
tmodify H [H].

pred tmod int, term, term -> term, term.
tmod I (prod N T B) P (prod N T B1) (fun N T P1) :- !,
  @pi-decl N T x\ tmod I (B x) {coq.mk-app P [x]} (B1 x) (P1 x).
tmod 1 {{ @eq lp:Ty lp:S lp:T }} P (prod `w` Ty S1) (fun `w` Ty P1) :-
  pi w\ S1 w = {{ @eq lp:Ty lp:T lp:w -> @eq lp:Ty lp:S lp:w }},
    P1 w = {{ fun e : @eq lp:Ty lp:T lp:w => @Logic.eq_trans lp:Ty lp:S lp:T lp:w lp:P e }}.
tmod 2 {{ @eq lp:Ty lp:S lp:T }} P (prod `w` Ty S1) (fun `w` Ty P1) :-
  pi w\ S1 w = {{ @eq lp:Ty lp:S lp:w -> @eq lp:Ty lp:T lp:w }},
    P1 w = {{ fun e : @eq lp:Ty lp:S lp:w => @Logic.eq_trans lp:Ty lp:T lp:S lp:w (@Logic.eq_sym lp:Ty lp:S lp:T lp:P) e }}.

% [pos-eq-spine S]: an equation occurs in a positive position of S that is
% not its conclusion; [pos-eq Pol A]: an equation occurs in A with the
% polarity Pol (tt: positive).
pred pos-eq-spine term.
pos-eq-spine (prod _ T F) :- is-prop T, !, (pos-eq ff T ; pi x\ pos-eq-spine (F x)).
pos-eq-spine (prod N T F) :- !, @pi-decl N T x\ pos-eq-spine (F x).
pos-eq-spine {{ @eq _ _ _ }} :- !, fail.
pos-eq-spine A :- pos-eq tt A.

pred pos-eq bool, term.
pos-eq tt {{ @eq _ _ _ }} :- !.
pos-eq P {{ ~ lp:A }} :- !, neg P Q, pos-eq Q A.
pos-eq P {{ lp:A /\ lp:B }} :- !, (pos-eq P A ; pos-eq P B).
pos-eq P {{ lp:A \/ lp:B }} :- !, (pos-eq P A ; pos-eq P B).
pos-eq _ {{ lp:A <-> lp:B }} :- !, (pos-eq tt A ; pos-eq ff A ; pos-eq tt B ; pos-eq ff B).
pos-eq P (prod _ T F) :- is-prop T, !, ((neg P Q, pos-eq Q T) ; pi x\ pos-eq P (F x)).

pred neg bool -> bool.
neg tt ff.
neg ff tt.

% [eq-types T Tys0 Tys]: Tys is Tys0 with the types of the equations in T;
% [any] when such a type depends on a variable of the statement.
data eqty.
symb ty : term -> eqty.
symb any : eqty.

pred bound -> term.

pred eq-types term, list eqty -> list eqty.
eq-types {{ @eq lp:T lp:X lp:Y }} L0 L :- !,
  if (bound V, occurs V T) (E = any) (E = ty T),
  if (std.mem! L0 E) (L1 = L0) (L1 = [E|L0]),
  eq-types X L1 L2, eq-types Y L2 L.
eq-types (app As) L0 L :- !, std.fold As L0 eq-types L.
eq-types (prod _ T F) L0 L :- !, eq-types T L0 L1, pi x\ bound x ==> eq-types (F x) L1 L.
eq-types (fun _ T F) L0 L :- !, eq-types T L0 L1, pi x\ bound x ==> eq-types (F x) L1 L.
eq-types _ L L.

% [flatten Tys H H1]: H1 is the statement and proof H after the
% E-modification, for the types of equations Tys.
pred flatten list eqty, pair term term -> pair term term.
flatten Tys (pr P S) (pr P1 S1) :- flat-spine Tys [] S P S1 P1.

% [flat-spine Tys Vs S P S1 P1]: under the variables Vs of the statement.
pred flat-spine list eqty, list term, term, term -> term, term.
flat-spine Tys Vs (prod N T F) P (prod N T F1) (fun N T P1) :- not (is-prop T), !,
  @pi-decl N T x\ flat-spine Tys [x|Vs] (F x) {coq.mk-app P [x]} (F1 x) (P1 x).
flat-spine Tys Vs B P (prod `w` Ty S1) (fun `w` Ty P1) :-
  flat-arg Vs ff B S, coq.typecheck S Ty ok, eq-type Tys Ty,
  (pi w\ abstract S w B (Bw w)),
  M = fun `w` Ty Bw,
  (@pi-decl `w` Ty w\ sigma Eq\ Eq = {{ @eq lp:Ty lp:S lp:w }},
     occurs w (Bw w),
     Q w = fun `e` Eq (e\ {{ @Logic.eq_ind lp:Ty lp:S lp:M lp:P lp:w lp:e }}),
     coq.typecheck (Q w) (prod `_` Eq (_\ Bw w)) ok), !,
  @pi-decl `w` Ty w\ flat-spine Tys [w|Vs] (prod `_` {{ @eq lp:Ty lp:S lp:w }} (_\ Bw w)) (Q w) (S1 w) (P1 w).
flat-spine _ _ B P B P.

% [abstract S W T T1]: T1 is T with S replaced by W where the type of the
% context does not depend on it: an argument of a function whose type is
% not dependent in it, the premise of an implication.  So T1 is well typed
% when W has the type of S, and the type check of the proof of the
% E-modification only meets syntactic equalities (a failed check of
% [S = W -> T] could make Rocq unfold large terms: finset.pblock_inj).
pred abstract term, term, term -> term.
abstract S W T W :- T == S, !.
abstract S W (app [H|As]) (app [H|As1]) :- !,
  coq.typecheck H TH ok, abstract-args S W TH As As1.
abstract S W (prod N T F) (prod N T1 F1) :- !,
  if (pi x\ F x = _) (abstract S W T T1) (T1 = T),
  @pi-decl N T x\ abstract S W (F x) (F1 x).
abstract S W (fun N T F) (fun N T F1) :- !, @pi-decl N T x\ abstract S W (F x) (F1 x).
abstract _ _ T T.

pred abstract-args term, term, term, list term -> list term.
abstract-args _ _ _ [] [] :- !.
abstract-args S W TH [A|As] [A1|As1] :-
  coq.reduction.lazy.whd TH (prod _ _ F), !,
  if (pi x\ F x = F0) (abstract S W A A1, TH1 = F0) (A1 = A, TH1 = F A),
  abstract-args S W TH1 As As1.
abstract-args _ _ _ As As.

% [flat-arg Vs L A S]: S is an argument to replace in the formula A of
% level L (as in [reify]); the sides of an equation are not replaced,
% their arguments are.
pred flat-arg list term, bool, term -> term.
flat-arg Vs L A S :- connective L A _ Ss, !, std.mem Ss (sub L1 A1 _), flat-arg Vs L1 A1 S.
flat-arg Vs L A S :- unfold-connective L A A1, !, flat-arg Vs L A1 S.
flat-arg Vs ff {{ @eq _ lp:X lp:Y }} S :- !, std.mem [X, Y] (app [_|As]), std.mem As S, flat-ok Vs S.
flat-arg Vs _ (app [_|As]) S :- std.mem As S, flat-ok Vs S.

% [flat-ok Vs S]: S is not a variable of the statement, not a type, a
% proof or a function.
pred flat-ok list term, term.
flat-ok Vs S :- not (std.exists Vs (v\ v == S)),
  coq.typecheck S Ty ok, coq.typecheck Ty Sort ok, coq.reduction.lazy.whd Sort (sort (typ _)),
  coq.reduction.lazy.whd Ty Ty1, not (Ty1 = sort _), not (Ty1 = prod _ _ _).

pred eq-type list eqty, term.
eq-type Tys _ :- std.mem! Tys any, !.
eq-type Tys Ty :- std.exists Tys (e\ sigma T\ e = ty T, (T == Ty ; coq.unify-eq T Ty ok)).

% A lemma given, with its statement.
pred lemma argument -> pair term term.
lemma (trm P) (pr P S) :- coq.typecheck P S ok.

pred hyp-rules list qform, int -> list (pred).
hyp-rules [] _ [].
hyp-rules [Q|Qs] K Rs :-
  qrules K Q [] R1, K1 is K + 1, hyp-rules Qs K1 R2, std.append R1 R2 Rs.

% [quant-def S Q]: the definition [forall ps, B -> A] read with its
% variables ps and its conclusion A kept as an atom (A may be a product).
pred quant-def term -> qform.
quant-def (prod _ A (_\ B)) (qbody (prod `_` A (_\ B))) :- is-prop A, !.
quant-def (prod N T B) (qall T Q) :- @pi-decl N T x\ quant-def (B x) (Q x).

% [prove Ctx G Hs N SSs T]: T proves the goal G from the instances found
% by the search, after the case splits of the Skolem terms ([split-term]).
% Hs: the hypotheses (proofs and statements), the first N of them read
% with [quant], the others definitions read with [quant-def]; SSs: their
% Skolemized statements, each with its Skolem functions.
pred prove list (pred), term, list (pair term term), int, list (pair term (list skdef)) -> term.
prove Ctx G Hs N SSs T :-
  std.unzip SSs Ss SDs, std.flatten SDs Ds, std.split-at N Ss Ss1 Ss2,
  hyp-rules {std.append {std.map Ss1 quant} {std.map Ss2 quant-def} } 0 R1,
  clausal-form G {{ false }} _ _ GCs, std.map GCs (clause-rules goal-clause) GRs,
  std.flatten [R1|GRs] Rules, new_safe Failures,
  search [unify-failures Failures|Rules] (t\ step, check-instances Ctx Hs SDs t Ps Os) _,
  split-term Ds Ctx Os Ps G T.

% Several searches, one after the other ([solve-hs]): without equality,
% then, unless the tag noeq is given and when [=] occurs, with the
% equality axioms and with Brand's method ([solve-eq]); each method proves
% problems that the others do not (bench/BOOSTFIX.md).  All but the last
% search fail quietly.
%
% The preprocessor (prep/, as for nano; the only place where meson calls
% it) gives, from the problem as given, the slices of [prep-problems]
% that differ from it: the goal with its definitions of formulas unfolded
% and the lemmas with type parameters replaced by their instances, then
% the same with the helper facts of the profile (PrepMathcomp: booleans)
% and the equations of the definitions (prep/elpi/ho.elpi), tried in
% order by [prep-first-slice].  A
% lemma without instance is kept as it is ([prep-mono-keep]).  The
% hypotheses of the context are not preprocessed.  When it is called is
% the tag [prep M] ([prep-mode], MesonReify.v).
solve (goal _ _ G _ Args as Goal) GL :-
  with-tags Args (std.map Lemmas (a\ h\ a = trm h) Hs, prep-now M,
                  meson-prep M G Hs Goal GL) Lemmas.

% On a slice that is not the last one ([prep-soft], prep/elpi/ho.elpi), the
% searches fail quietly.
quiet-failure :- prep-soft.

% [prep-now M]: the mode of the preprocessor for this call: [last] is
% [never] in an early attempt of the tactic, [fallback] otherwise.
pred prep-now o:string.
prep-now M :- prep-mode M0, !,
  if (M0 = "last") (if early-attempt (M = "never") (M = "fallback")) (M = M0).

% [meson-prep M G Hs Goal GL]: Goal proved from the problem of goal G and
% lemmas Hs ([never]); from it, else from the slices of the preprocessor
% ([fallback]); from it then the slices, computed before the first
% search ([first]).  When the slices add nothing, the problem as given is
% tried again, for its failure message.
pred meson-prep string, term, list term, goal -> list sealed-goal.
meson-prep "never" G Hs Goal GL :- meson-slice (prep-slice G Hs []) Goal GL.
meson-prep "first" G Hs Goal GL :- meson-prep-slices G Hs Ss,
  prep-first-slice [prep-slice G Hs []|Ss] (s\ meson-slice s Goal GL).
meson-prep "fallback" G Hs Goal GL :-
  (prep-soft => meson-slice (prep-slice G Hs []) Goal GL), !.
meson-prep "fallback" G Hs Goal GL :- meson-prep-slices G Hs Ss,
  if (Ss = []) (Ss1 = [prep-slice G Hs []]) (Ss1 = Ss),
  prep-first-slice Ss1 (s\ meson-slice s Goal GL).

% [meson-prep-slices G Hs Ss]: the slices of the preprocessor that differ
% from the problem of goal G and lemmas Hs.
pred meson-prep-slices term, list term -> list prep-slice.
meson-prep-slices G Hs Ss :-
  (prep-mono-keep => prep-problems "meson:" G Hs Ss0),
  std.filter Ss0 (s\ not (sigma G1 Hs1\ s = prep-slice G1 Hs1 _, G1 == G, Hs1 == Hs)) Ss.

% [meson-slice S Goal GL]: Goal proved with the lemmas of the slice S,
% read as its goal G1 (convertible to the goal of Goal: the proof term is
% elaborated against G1, the kernel checks the conversion at Qed).
pred meson-slice prep-slice, goal -> list sealed-goal.
meson-slice (prep-slice G1 Hs _) (goal Ctx R _ E A) GL :-
  std.map Hs (h\ a\ a = trm h) Ls, solve-goal (goal Ctx R G1 E A) Ls GL.

% [stmt-hyps Ctx Hs]: the hypotheses of the context in Prop, and the
% others with a reading in Prop (a view [reflect P b], in Set).
pred stmt-hyps list (pred) -> list (pair term term).
stmt-hyps Ctx Hs :- std.map-filter Ctx (d\ h\ sigma X T Rs\ d = decl X _ T,
  (is-prop T ; readings X T Rs, std.exists Rs (r\ sigma S\ r = pr _ S, is-prop S)), !,
  h = pr X T) Hs.

% [const-atom B T]: T (level B, as in [reify]) has an atom whose head is
% not a variable bound in T.
pred const-atom bool, term.
const-atom B T :- connective B T _ Ss, !,
  std.exists Ss (s\ sigma B1 T1\ s = sub B1 T1 _, const-atom B1 T1).
const-atom _ (prod N T F) :- !, @pi-decl N T x\ const-atom ff (F x).
const-atom _ (app [H|_]) :- !, not (name H).
const-atom _ T :- not (name T).

pred solve-goal goal, list argument -> list sealed-goal.
% The given lemmas without atoms other than variables of the statement
% (contraNN, isT) are dropped: the search does propositional reasoning
% itself, and their clauses only take up the budget.  The goals tried
% ([variant]) are the goal, and, for [b1 = b2] between booleans, [b1 <->
% b2] ([meson_eqb_goal]); the readings are the statements as they are,
% and with their boolean equations read as equivalences ([eqb-on]), when
% there are some.  [solve-hs] orders the searches.
solve-goal (goal Ctx _ G _ _ as Goal) Args GL :-
  std.map Args lemma Ls0, std.filter Ls0 (l\ sigma S\ l = pr _ S, const-atom ff S) Ls,
  stmt-hyps Ctx Cs, std.append Ls Cs LCs,
  all-readings LCs Hs1, (eqb-on ==> all-readings LCs Hs2), !,
  if (std.length Hs1 N, std.length Hs2 N) (Hss = [Hs1]) (Hss = [Hs1, Hs2]),
  solve-hs Ctx {goal-variants G} LCs Hss T,
  refine T Goal GL.

% A goal G1 to prove instead of G, with W, from a proof of G1 to one of G.
data variant.
symb variant : term -> (term -> term) -> variant.

% [goal-variants G Vs]: G, and [b1 <-> b2] when G is [b1 = b2] between
% booleans.
pred goal-variants term -> list variant.
goal-variants ({{ @eq bool lp:X lp:Y }} as G)
    [variant G (t\ t), variant {{ is_true lp:X <-> is_true lp:Y }} (t\ {{ meson_eqb_goal lp:X lp:Y lp:t }})] :- !.
goal-variants G [variant G (t\ t)].

pred all-readings list (pair term term) -> list (pair term term).
all-readings LCs Hs :- std.flatten {std.map LCs (h\ rs\ sigma P S\ h = pr P S, readings P S rs)} Hs.

% [solve-hs Ctx Gs LCs Hss T]: the searches for the goals Gs, with the
% statements LCs read as each of Hss, in each mode of [shared-modes], one
% after the other, each with the whole budget.  First the goal and the
% statements as they are, without then with the equality axioms (the
% searches before the boot scan); then the other goals, readings and modes,
% without then with the equality axioms (first reading only); then
% Brand's method.  The cheap searches that succeed most often come first
% (bench/BOOSTFIX.md); the last one fails with the message.
pred solve-hs list (pred), list variant, list (pair term term), list (list (pair term term)) -> term.
solve-hs Ctx [variant G W|Gs] LCs [Hs|Hss] T :-
  std.unzip LCs _ Ss0, shared-modes [G|Ss0] Ms0, std.unzip Hs _ Ss,
  number 1 Ms0 Ms, number 1 [variant G W|Gs] Vs, number 1 [Hs|Hss] Rs,
  each-goal Ms Vs (m\ v\ ts\ std.map Rs (plain-try "plain" Ctx m v) ts) Plain,
  if (eq-on, std.fold [G|Ss] [] syms-of Syms, std.mem! Syms (pr {{ @eq }} 3))
     (eq-tries Ctx Ms Vs Ss Hs Syms Plain Tries)
     (Tries = Plain),
  % a quiet failure of the searches (a slice of the preprocessor that is
  % not the last one) does not build the searches again
  !, run-tries Tries T.

% [eq-tries Ctx Ms Vs Ss Hs Syms Plain Tries]: the searches Plain without
% equality, interleaved with those with the equality axioms for the
% symbols Syms (the first ones after the first plain search), then those
% with Brand's method.
pred eq-tries list (pred), list (pair int (list (pred))), list (pair int variant), list term,
  list (pair term term), list (pair term int), list try -> list try.
eq-tries Ctx Ms Vs Ss Hs Syms [P1|Ps] Tries :-
  EHs = {std.append Hs {eq-axioms Syms} },
  each-goal Ms Vs (m\ v\ ts\ sigma C\ plain-try "cong" Ctx m v (pr 1 EHs) C, ts = [C]) [C1|Cs],
  each-goal Ms Vs (m\ v\ ts\ sigma B\ brand-try Ctx m v Ss Hs B, ts = [B]) Brand,
  std.flatten [[P1, C1], Ps, Cs, Brand] Tries.

% [each-goal Ms Vs F Ts]: the searches [F m v] for each mode m of Ms and
% each goal v of Vs, in this order.
pred each-goal list A, list B, (pred A, B -> list try) -> list try.
each-goal Ms Vs F Ts :- std.flatten {std.map Ms (m\ ts\ std.flatten {std.map Vs (F m)} ts)} Ts.

% A search, with its name, given the term to prove.
data try.
symb try : string -> (pred term) -> try.

pred try-name string, int, int, int -> string.
try-name K M V R S :- S is K ^ "/m" ^ {std.any->string M} ^ "/g" ^ {std.any->string V} ^ "/r" ^ {std.any->string R}.

pred plain-try string, list (pred), pair int (list (pred)), pair int variant, pair int (list (pair term term)) -> try.
% [plain-try K Ctx M V R Try]: the search named K in the mode M, for the goal
% V, with the statements R (each with its rank).
plain-try K Ctx (pr Mi M) (pr Vi (variant G W)) (pr Ri Hs) (try S P) :-
  try-name K Mi Vi Ri S,
  P = (t\ sigma T1\ (M ==> solve-with (goal Ctx _ G _ []) Hs T1), t = W T1).

pred brand-try list (pred), pair int (list (pred)), pair int variant, list term, list (pair term term) -> try.
% [brand-try Ctx M V Ss Hs Try]: the search with Brand's method, when the
% statements Ss have equations.
brand-try Ctx (pr Mi M) (pr Vi (variant G W)) Ss Hs (try S P) :-
  try-name "brand" Mi Vi 1 S,
  P = (t\ sigma Tys T1\ std.fold [G|Ss] [] eq-types Tys, not (Tys = []),
         (M ==> solve-eq (goal Ctx _ G _ []) Tys Hs T1), t = W T1).

% [run-tries Ps T]: the first search of Ps that succeeds, the last one with
% the failure message.  With the environment variable MESON_PROFILE set,
% every search is run and timed (bench/BOOSTFIX.md).
pred run-tries list try -> term.
run-tries Ps T :- getenv "MESON_PROFILE" (some _), !, profile-tries Ps none T.
run-tries [try _ P] T :- !, P T.
run-tries [try _ P|Ps] T :- if (quiet-failure ==> P T) true (run-tries Ps T).

pred profile-tries list try, option term -> term.
profile-tries [] (some T) T :- !.
profile-tries [] none _ :- coq.ltac.fail _ "meson: no proof (profile)".
profile-tries [try S P|Ps] A T :-
  new_int N0, gettimeofday T0,
  if (quiet-failure ==> P T1) (R = "ok") (R = "fail"),
  gettimeofday T2, new_int N1, Steps is N1 - N0, Ms is (T2 - T0) * 1000.0,
  coq.say "TRY" S R Steps Ms,
  if (A = none, R = "ok") (profile-tries Ps (some T1) T) (profile-tries Ps A T).

% [solve-eq Goal Tys Hs T]: the search with Brand's method: the goal G
% is refuted (its negation is a hypothesis h, the goal is False), the
% statements are modified by Brand's method ([flatten], [tmodify]) and
% reflexivity is added ([brand-axioms]).
pred solve-eq goal, list eqty, list (pair term term) -> term.
solve-eq (goal Ctx _ G _ _) Tys Hs {{ NNPP lp:G lp:F }} :-
  NG = {{ ~ lp:G }}, F = fun `h` NG Th, std.map Hs (flatten Tys) Hs1, brand-axioms Hs1 EAx,
  std.flatten {std.map Hs1 tmodify} Hs2,
  @pi-decl `h` NG h\ sigma H\ flatten Tys (pr h NG) H,
    solve-with (goal [decl h `h` NG|Ctx] _ {{ False }} _ []) [H|{std.append Hs2 EAx}] (Th h).

% [solve-with Goal Hs T]: T proves the goal from the hypotheses Hs (proofs
% and statements) and the definitions hidden in their premises ([defs-of]).
pred solve-with goal, list (pair term term) -> term.
solve-with (goal Ctx _ G _ _) Hs T :-
  std.fold Hs [] (h\ d0\ d\ sigma S\ h = pr _ S, defs-of [] S d0 d) RDefs,
  std.rev RDefs Defs, std.append Hs Defs HDs,
  std.append {std.map Hs (h\ r\ sigma S\ h = pr _ S, r = sk-done S)}
             {std.map Defs (h\ r\ sigma S\ h = pr _ S, sk-top S r)} Rs, !,
  sk-open Rs [] [] (ss\ prove Ctx G HDs {std.length Hs} ss T).

}}.

(* The goal is introduced, also when it is an atom that unfolds to a
   product (tags nounfold, unfold).  An existential hypothesis
   [exists x, P x] is replaced by a new x and P x (destructed, then cleared:
   destructing a section hypothesis keeps it), an existential goal
   is refuted: [~ exists x, P x] is the hypothesis [forall x, ~ P x]. *)
Ltac meson_ex_goal :=
  repeat match goal with
  | H : ex _ |- _ => assert_succeeds (clear H);
      let x := fresh "x" in let Hx := fresh "H" in destruct H as [x Hx]; try clear H
  | H : ex2 _ _ |- _ => assert_succeeds (clear H);
      let x := fresh "x" in let Hx := fresh "H" in let Hy := fresh "H" in
      destruct H as [x Hx Hy]; try clear H
  end;
  lazymatch goal with |- ex _ => apply NNPP; intro | |- ex2 _ _ => apply NNPP; intro | _ => idtac end.

(* [meson tags [..]]: [u], [f] and [m] are the Elpi tactics, given the tags,
   that unfold the goal, search with the lemmas and close the propositional
   goal left. *)
Ltac meson_go u f m := intros; repeat (u; intros); meson_ex_goal;
  f; meson_close m.
Tactic Notation "meson" ident_list(t) "[" constr_list_sep(ls, ";") "]" :=
  meson_go ltac:(elpi meson_unfold_goal ltac_string_list:(t))
    ltac:(elpi meson_fo ltac_string_list:(t) ltac_term_list:(ls)) ltac:(elpi meson ltac_string_list:(t)).
Tactic Notation "meson" ident_list(t) integer(n) ident_list(t2) "[" constr_list_sep(ls, ";") "]" :=
  meson_go ltac:(elpi meson_unfold_goal ltac_string_list:(t) ltac_int:(n) ltac_string_list:(t2))
    ltac:(elpi meson_fo ltac_string_list:(t) ltac_int:(n) ltac_string_list:(t2) ltac_term_list:(ls))
    ltac:(elpi meson ltac_string_list:(t) ltac_int:(n) ltac_string_list:(t2)).
Tactic Notation "meson" ident_list(t) integer(n) ident_list(t2) integer(n2) ident_list(t3)
    "[" constr_list_sep(ls, ";") "]" :=
  meson_go
    ltac:(elpi meson_unfold_goal ltac_string_list:(t) ltac_int:(n) ltac_string_list:(t2)
      ltac_int:(n2) ltac_string_list:(t3))
    ltac:(elpi meson_fo ltac_string_list:(t) ltac_int:(n) ltac_string_list:(t2)
      ltac_int:(n2) ltac_string_list:(t3) ltac_term_list:(ls))
    ltac:(elpi meson ltac_string_list:(t) ltac_int:(n) ltac_string_list:(t2)
      ltac_int:(n2) ltac_string_list:(t3)).

(* [rw_meson tags [l1; ..; ln]]: HOL Light's REWRITE then MESON.  The given
   lemmas whose conclusion (after their variables and premises) is an
   equation [a = b], not permutative, rewrite the goal left to right
   ([rw_meson_rewrite]); [meson [l1; ..; ln]] is then called on the goal
   and on the side goals of the conditional equations (with all the
   lemmas).  Before, [meson [l1; ..; ln]] is tried on the goal as it is,
   as an early attempt (tag [early]: with the default [prep last], without
   the preprocessor): rw_meson proves all that [meson noprep [..]] proves.
   The tags are given to each call of meson. *)
Ltac rw_meson_rw1 l := rewrite l.

Elpi Tactic rw_meson_rewrite.
Elpi Accumulate Db meson.db.
Elpi Accumulate lp:{{

% At most 5 rounds; a round rewrites once with each equation, in order
% (the default settings for the unfolding of the statements).
solve (goal _ _ _ _ Args as G) GL :- with-tags [] (
  std.map-filter Args (a\ l\ sigma T S\ a = trm T, coq.typecheck T S ok, rewrite-rule S, l = T) Eqs,
  rw-rounds 5 Eqs (seal G) GL) _.

% [rewrite-rule S]: the conclusion of S (unfolded by [unfold-head]) is an
% equation [a = b] where a is not a variable of S and b is not a with its
% variables permuted (as [addnC]: such an equation rewrites forever).
pred rewrite-rule term.
rewrite-rule (prod N T F) :- !, @pi-decl N T x\ rewrite-rule (F x).
rewrite-rule {{ @eq _ lp:A lp:B }} :- !, not (name A),
  shape A SA, shape B SB, not (SA == SB).
rewrite-rule T :- unfold-head T T1, rewrite-rule T1.

% [shape A S]: A with its variables replaced by one mark.
pred shape term -> term.
shape A S :- (pi x\ copy x {{ tt }} :- name x, !) ==> copy A S.

% [rw-rounds N Eqs G GL]: GL is the goal G rewritten in at most N rounds
% (until a round changes nothing), then the side goals.
pred rw-rounds int, list term, sealed-goal -> list sealed-goal.
rw-rounds 0 _ G [G] :- !.
rw-rounds N Eqs G GL :-
  goal-string G S0, rw-round Eqs G G1 Sides, goal-string G1 S1,
  if (S0 = S1) (GL = [G1|Sides])
     (N1 is N - 1, rw-rounds N1 Eqs G1 GL1, std.append GL1 Sides GL).

pred rw-round list term, sealed-goal -> sealed-goal, list sealed-goal.
rw-round [] G G [].
rw-round [L|Ls] G G2 Sides :-
  if (coq.ltac.open (coq.ltac.call "rw_meson_rw1" [trm L]) G [G1|S1]) true (G1 = G, S1 = []),
  rw-round Ls G1 G2 S2, std.append S1 S2 Sides.

% [goal-string G S]: S prints the statement of the goal G.
pred goal-string sealed-goal -> string.
goal-string G S :- coq.ltac.open (g\ gl\ sigma T\ g = goal _ _ T _ _, coq.term->string T S, gl = []) G _.

}}.

Ltac rw_meson_go t f :=
  meson_go ltac:(elpi meson_unfold_goal ltac_string_list:(t)) f
    ltac:(elpi meson ltac_string_list:(t)).
Tactic Notation "rw_meson" ident_list(t) "[" constr_list_sep(ls, ";") "]" :=
  intros;
  first [ rw_meson_go t ltac:(elpi meson_fo ltac_string_list:(t) early ltac_term_list:(ls))
        | elpi rw_meson_rewrite ltac_term_list:(ls);
          solve [done | rw_meson_go t ltac:(elpi meson_fo ltac_string_list:(t) ltac_term_list:(ls))] ].

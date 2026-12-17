(* [meson [lem1; ...; lemn]]: first-order MESON.  Nothing in this file is
   trusted.

   The search (in Elpi) is model elimination with unification on the
   clauses of the lemmas, of the hypotheses and of the negated goal; the
   quantified variables are Elpi unification variables, renamed at each
   use of a clause.  From the proof found it keeps only the instances of
   the lemmas and hypotheses it used (Herbrand's theorem), adds them to
   the context as ordinary hypotheses, proved by applying the lemma to
   the terms found, and the propositional [meson] of Meson.v proves the
   goal from them, with its checker [meson_sound]. *)

From elpi Require Import elpi.
From Stdlib Require Import Classical_Prop.
From Meson Require Export Meson.

(* A view [reflect P b] read as an equivalence. *)
Lemma meson_view (P : Prop) (b : bool) : reflect P b -> (P <-> is_true b).
Proof.
intros []; unfold is_true; split; intros H;
  solve [reflexivity | assumption | discriminate | contradiction].
Qed.

(* The case split that replaces a Skolem term by a variable: either the
   premise [forall y, P y] holds, or [~ P y] for some y. *)
(* The same with a value x of T, in one case (the drinker's paradox): for
   some y, [P y] implies [forall z, P z] (y := x when [forall z, P z]
   holds, else a y with [~ P y]). *)
Lemma meson_skolem_in (T : Type) (P : T -> Prop) (G : Prop) (x : T) :
  (forall y, (P y -> forall z, P z) -> G) -> G.
Proof.
intros H; destruct (classic (exists y, ~ P y)) as [[y hy] | h].
- apply (H y); intros p; contradiction.
- apply (H x); intros _ z; apply NNPP; intros hz; exact (h (ex_intro _ z hz)).
Qed.

Lemma meson_skolem (T : Type) (P : T -> Prop) (G : Prop) :
  ((forall y, P y) -> G) -> (forall y, ~ P y -> G) -> G.
Proof.
intros H1 H2; destruct (classic (exists y, ~ P y)) as [[y hy] | h]; [exact (H2 y hy) |].
apply H1; intros y; apply NNPP; intros hy; exact (h (ex_intro _ y hy)).
Qed.

(* The other readings of a statement (options of Meson.v):
   - unfolding: an atom whose head is a constant that may be unfolded
     (option Meson Unfold) and whose δβ-head-normal form is a product is
     read as this product (the proof is the same, Rocq checks the
     conversion);
   - views: a conclusion [reflect P b] is read as [P <-> b] (option
     Meson Views, the proof is [meson_view]). *)
Elpi Db meson.readings lp:{{

% The options, read in the database meson.options (Meson.v).
pred unfold-ok i:constant.
pred views-on.
pred eq-mode o:string.

pred is-prop i:term.
is-prop A :- coq.typecheck A {{ Prop }} ok.

% [unfold-prod A B]: B is the δβ-head-normal form of the atom A, a
% product, by unfolding constants allowed by the option Meson Unfold.
% The connective [~] is not an atom.
pred unfold-prod i:term, o:term.
unfold-prod {{ ~ _ }} _ :- !, fail.
unfold-prod A B :-
  (A = global (const C), Args = [] ; A = app [global (const C)|Args]), !,
  unfold-ok C, coq.env.const C (some Bo) _,
  coq.mk-app Bo Args B1,
  if (B1 = prod _ _ _) (beta B1 B) (unfold-prod B1 B).

% [beta T R]: R is the β-normal form of T (only β: Rocq's reduction
% functions would also change other parts of the term).
func beta term -> term.
beta (app [H|As]) R :- !, beta H H1, std.map As beta As1, beta-app H1 As1 R.
beta (fun N T F) (fun N T1 F1) :- !, beta T T1, pi x\ beta (F x) (F1 x).
beta (prod N T F) (prod N T1 F1) :- !, beta T T1, pi x\ beta (F x) (F1 x).
beta (let N T V F) (let N T1 V1 F1) :- !, beta T T1, beta V V1, pi x\ beta (F x) (F1 x).
beta (match A R Bs) (match A1 R1 Bs1) :- !, beta A A1, beta R R1, std.map Bs beta Bs1.
beta (fix N K T F) (fix N K T1 F1) :- !, beta T T1, pi x\ beta (F x) (F1 x).
beta X X.

func beta-app term, list term -> term.
beta-app (fun _ _ F) [A|As] R :- !, beta (F A) B, beta-app B As R.
beta-app H As R :- coq.mk-app H As R.

% [reading S P S1 P1]: P1 is a proof of S1, another reading of the
% statement S proved by P: its conclusion (after the variables and
% premises) unfolded or read as an equivalence.
pred reading i:term, i:term, o:term, o:term.
reading {{ ~ _ }} _ _ _ :- !, fail.
reading (prod N T B) P (prod N T B1) (fun N T P1) :- !,
  @pi-decl N T x\ reading (B x) {coq.mk-app P [x]} (B1 x) (P1 x).
reading A P B P :- unfold-prod A B, !.
reading {{ reflect lp:X lp:Bo }} P {{ lp:X <-> is_true lp:Bo }} {{ meson_view lp:X lp:Bo lp:P }} :-
  views-on.

% [readings P S Rs]: S proved by P and its other readings.
pred readings i:term, i:term, o:list (pair term term).
readings P S [pr P S|Rs] :-
  if (reading S P S1 P1)
     (readings P1 S1 Rs)
     (Rs = []).

}}.

(* [meson_unfold_goal] fails, or unfolds the goal when it is an atom whose
   δβ-head-normal form is a product, so that [intros] can go on. *)
Elpi Tactic meson_unfold_goal.
Elpi Accumulate Db meson.options.
Elpi Accumulate Db meson.readings.
Elpi Accumulate lp:{{
solve (goal _ _ G _ _ as Goal) GL :- unfold-prod G G1, !, refine {{ (_ : lp:G1) }} Goal GL.
solve _ _ :- coq.ltac.fail _ "meson: nothing to unfold".
}}.

Elpi Tactic meson_fo.
Elpi Accumulate Db meson.options.
Elpi Accumulate Db meson.readings.
Elpi Accumulate lp:{{

% A statement [forall x1 .. xn, A1 -> .. -> Am -> B] (variables and
% premises in any order) is read as [qall T1 (x1\ .. qbody (A1 -> .. -> B))]:
% the variables in front, the premises kept in order.  A premise
% [exists z, C z] gives a variable z and the premise C z.
kind qform type.
type qall term -> (term -> qform) -> qform.
type qbody term -> qform.

pred quant i:term, o:qform.
quant {{ ~ lp:A }} Q :- !, quant (prod `_` A (_\ {{ False }})) Q.
quant (prod _ A (_\ B)) (qall T Q) :- is-prop A, A = {{ @ex lp:T lp:C }}, C = fun _ _ F, !,
  @pi-decl `z` T z\ quant (prod `_` (F z) (_\ B)) (Q z).
quant (prod _ A (_\ B)) Q :- is-prop A, !, quant B QB, push A QB Q.
quant (prod N T B) (qall T Q) :- !, @pi-decl N T x\ quant (B x) (Q x).
quant B (qbody B).

pred push i:term, i:qform, o:qform.
push A (qall T Q) (qall T Q1) :- pi x\ push A (Q x) (Q1 x).
push A (qbody B) (qbody (prod `_` A (_\ B))).

% Universals in negative position.  The clausal form of a premise
% [forall y, P y] needs a Skolem function (Harrison's Handbook, section
% 3.6; HOL Light's MESON Skolemizes every statement), also when the
% premise is an atom that unfolds to a universal ([{in D &, injective f}],
% [A =i B], option Meson Unfold).  Two rules:
% - definitions: such a premise A of a statement gets the statement
%   [forall ps, B -> A], B the universal (A unfolded), ps the variables of
%   the statement that occur in A; its proof is [fun ps h => h] (Rocq
%   checks the conversion).  This is what HOL Light's MESON gets when the
%   definition is given as a theorem ([MESON[injective]]).  The statement
%   itself is not changed: the atom A links it to the definition;
% - Skolemization, of the definitions only: the universals of B in
%   negative position become Skolem terms [sk ps], also inside an atom
%   that unfolds to a universal.
% The Skolemized definitions are used by the search only.  The proof does
% not need a choice axiom: the instances used are ground, so each Skolem
% term [sk ts] is replaced by a variable given by a case split
% ([split-term]).  A Skolem function sk is a variable of the Elpi context,
% declared with its type [forall ps, T]; a definition is read as
% [sk-bind T D (sk\ ..)], D the formula [fun ps => forall y, P y] (maybe
% an atom to unfold), the Skolemized definition inside.
kind skt type.
type sk-bind term -> term -> (term -> skt) -> skt.
type sk-done term -> skt.

kind skdef type.
type sk-def term -> term -> skdef.

% [defs-of Xs S Ds0 Ds]: Ds is Ds0 with the definitions (proofs and
% statements) of the premises of S; Xs: the variables in scope.
kind bv type.
type bv name -> term -> term -> bv.

pred defs-of i:list bv, i:term, i:list (pair term term), o:list (pair term term).
defs-of Xs {{ ~ lp:A }} D0 D :- !, def-neg Xs A D0 D.
defs-of Xs (prod _ A (_\ B)) D0 D :- is-prop A, !, def-neg Xs A D0 D1, defs-of Xs B D1 D.
defs-of Xs (prod N T F) D0 D :- !, @pi-decl N T x\ defs-of [bv N T x|Xs] (F x) D0 D.
defs-of _ _ D D.

pred def-neg i:list bv, i:term, i:list (pair term term), o:list (pair term term).
def-neg _ {{ ~ _ }} D D :- !.
def-neg Xs (prod _ A (_\ B)) D0 D :- is-prop A, !, def-neg Xs B D0 D.
def-neg Xs (prod _ T _ as P) D0 D :- not (is-prop T), !, def-add Xs P P D0 D.
def-neg Xs A D0 D :- unfold-prod A (prod N T F), not (is-prop T), !, def-add Xs (prod N T F) A D0 D.
def-neg _ _ D D.

% [def-add Xs B A Ds0 Ds]: the definition [forall ps, B -> A] added.
pred def-add i:list bv, i:term, i:term, i:list (pair term term), o:list (pair term term).
def-add Xs B A D0 D :-
  def-close Xs (prod `_` B (_\ A)) (fun `h` B (h\ h)) S P,
  if (std.exists D0 (d\ sigma S1\ d = pr _ S1, S1 == S)) (D = D0) (D = [pr P S|D0]).

% [def-close Xs S P S1 P1]: S1 is the statement S, P1 its proof P, for
% all the variables of Xs (the last one first) that occur in S.
pred def-close i:list bv, i:term, i:term, o:term, o:term.
def-close [] S P S P.
def-close [bv N T X|Xs] S P S2 P2 :- occurs X S, !,
  (pi z\ (copy X z :- !) => (copy S (S1 z), copy P (P1 z))),
  def-close Xs (prod N T S1) (fun N T P1) S2 P2.
def-close [_|Xs] S P S2 P2 :- def-close Xs S P S2 P2.

% [sk-top S R]: R is the definition S with its premise Skolemized.
pred sk-top i:term, o:skt.
sk-top (prod N A (_\ B)) R :- is-prop A, !, sk-neg A RA, sk-map RA (a\ r\ r = prod N a (_\ B)) R.
sk-top (prod N T F) R :-
  (@pi-decl N T x\ sk-top (F x) (RF x)), sk-hoist N T RF H,
  sk-map H (f\ r\ sigma B\ f = fun _ _ B, r = prod N T B) R.

% [sk-neg A R]: R is A with its universals in negative position (those of
% A as a premise) Skolemized.
pred sk-neg i:term, o:skt.
sk-neg ({{ ~ _ }} as A) (sk-done A) :- !.
sk-neg (prod N A (_\ B)) R :- is-prop A, !, sk-neg B RB, sk-map RB (b\ r\ r = prod N A (_\ b)) R.
sk-neg (prod N T F as P) (sk-bind T P R) :- not (is-prop T), !, @pi-decl N T y\ sk-neg (F y) (R y).
sk-neg A R :- unfold-prod A (prod N T F), not (is-prop T), !,
  R = sk-bind T A R1, @pi-decl N T y\ sk-neg (F y) (R1 y).
sk-neg A (sk-done A).

% [sk-hoist N T R H]: R x is a reading under the variable x : T; in H the
% Skolem functions are taken out of the binder (they get the argument x)
% and the statement is [fun x : T => ..].
pred sk-hoist i:name, i:term, i:(term -> skt), o:skt.
sk-hoist N T (x\ sk-done (S x)) (sk-done (fun N T S)).
sk-hoist N T (x\ sk-bind (Ty x) (D x) (R x)) (sk-bind (prod N T Ty) (fun N T D) H) :-
  pi s\ sk-hoist N T (x\ R x (app [s, x])) (H s).

pred sk-map i:skt, i:(term -> term -> prop), o:skt.
sk-map (sk-done S) F (sk-done S1) :- F S S1.
sk-map (sk-bind T D R) F (sk-bind T D R1) :- pi s\ sk-map (R s) F (R1 s).

% [sk-open Rs Ds Ss K]: the Skolem functions of the readings Rs are
% declared, and K is called with the statements and their Skolem
% functions; Ds: the Skolem functions of the current reading.
pred sk-open i:list skt, i:list skdef, i:list (pair term (list skdef)),
  i:(list (pair term (list skdef)) -> prop).
sk-open [] _ Ss K :- K {std.rev Ss}.
sk-open [sk-done S|Rs] Ds Ss K :- flat S S1, sk-open Rs [] [pr S1 {std.rev Ds}|Ss] K.
sk-open [sk-bind T D R|Rs] Ds Ss K :-
  flat T T1, flat D D1, new_int I, Id is "meson_sk" ^ int_to_string I, coq.id->name Id N,
  @pi-decl N T1 s\ is-skolem s => sk-open [R s|Rs] [sk-def s D1|Ds] Ss K.

% [flat T R]: R is T with the applications of applications flattened
% ([sk-hoist] makes [app [app [s, x1], x2]]).
pred flat i:term, o:term.
flat T R :- (pi L As B L1\ copy (app [app L|As]) B :- !, std.append L As L1, copy (app L1) B) => copy T R.

pred has-sk i:list skdef, i:term.
has-sk Ds T :- std.exists Ds (d\ sigma S\ d = sk-def S _, occurs S T).

pred sk-args i:term, o:list term.
sk-args (app [_|As]) As :- !.
sk-args _ [].

% [subst-args D As R]: R is the body of [fun xs => ..] D for the values As.
pred subst-args i:term, i:list term, o:term.
subst-args (fun _ _ F) [A|As] R :- !, subst-args (F A) As R.
subst-args D [] D.

% [split-term Ds Ctx Os Ps G T]: T proves G from the instances Ps
% (proofs and statements); Os: the Skolem terms of the instances, with the
% formula [forall y, P y] they come from ([pr (s ts) Formula]).  They are
% taken one at a time, one whose formula and arguments have no Skolem
% term:
% - with a variable x of the same type T in the context, [s ts] is
%   replaced everywhere (also in the formulas) by a new variable y given by
%   [meson_skolem_in] (one case, from the axiom [classic]) with the
%   hypothesis [P y -> Formula]: the instance of the Skolemized definition
%   that the search used;
% - else (T may be empty) a case split ([meson_skolem], from [classic]):
%   either the formula holds (h : the formula), and the instances where
%   [s ts] occurs are not used, or [~ P y] for some y, which replaces
%   [s ts] (and then the Skolem terms of type T that are left have a
%   variable of their type).
% The proof of the goal is copied in each case: with a case split for each
% Skolem term, the 7 path problems of the bench had 8 to 15 thousand nodes
% (2 to 4 cases), 3 to 4 thousand with [meson_skolem_in] (one case).  A
% case split on the type ([T] empty or not, for all the Skolem terms of
% type T at once) gave larger proofs on the bench.
% At a leaf the new goal is [F1 -> .. -> Fn -> G], given through [@id]: with
% a cast [(_ : F1 -> .. -> G)] under the binders of the Skolem functions,
% Rocq showed the types of the proofs instead (β-redexes left by unfolding).
pred split-term i:list skdef, i:list prop, i:list (pair term term), i:list (pair term term),
  i:term, o:term.
split-term Ds Ctx Os Ps G T :-
  std.mem Os (pr O A), sk-args O As, not (std.exists [A|As] (has-sk Ds)),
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
pred split-replace i:list skdef, i:list prop, i:term, i:term, i:list (pair term term),
  i:list (pair term term), i:term, o:term.
split-replace Ds Ctx O V Os Ps G T :-
  ((copy O V :- !) => (std.map Os copy-pair Os1, std.map Ps copy-pair Ps1)),
  split-term Ds Ctx Os1 Ps1 G T.

pred copy-pair i:pair term term, o:pair term term.
copy-pair (pr A B) (pr A1 B1) :- copy A A1, copy B B1.

% [instance S P Vs Pf F] : Pf proves F, the body of the statement S of the
% proof P for the values Vs of its variables, in the order of [quant].
pred instance i:term, i:term, i:list term, o:term, o:term.
instance {{ ~ lp:A }} P Vs Pf F :- !, instance (prod `_` A (_\ {{ False }})) P Vs Pf F.
instance (prod _ A (_\ B)) P Vs Pf F :- is-prop A, A = {{ @ex lp:T lp:C }}, C = fun _ _ G, !,
  Vs = [V|Vs1], Pf = fun `h` (G V) (h\ Pf1 h), F = prod `_` (G V) (_\ F1),
  pi h\ instance B {coq.mk-app P [{{ @ex_intro lp:T lp:C lp:V lp:h }}]} Vs1 (Pf1 h) F1.
instance (prod _ A (_\ B)) P Vs (fun `h` A Pf) (prod `_` A (_\ F)) :- is-prop A, !,
  pi h\ instance B {coq.mk-app P [h]} Vs (Pf h) F.
instance (prod _ _ B) P [V|Vs] Pf F :- !, instance (B V) {coq.mk-app P [V]} Vs Pf F.
instance S P [] P S.

% Clausal form of a proposition (the same as [cnf] in MesonCore.v, on
% terms): [pcnf P Cs] for P, [ncnf P Cs] for ~ P.
% A literal carries the rigid skeleton of its atom ([rskel] below).
kind lit type.
type pos, neg term -> rsk -> lit.

pred compl i:lit, o:lit.
compl (pos T S) (neg T S).
compl (neg T S) (pos T S).

% Rigid skeletons, an index for the candidate clauses: Rocq's unification
% is tried between any two atoms (conversion), so the rules cannot be
% indexed by predicate symbol as in HOL Light's meson.ml (where a rule
% whose predicate differs is never tried).  The skeleton of an atom is its
% weak head normal form (Rocq's [lazy.whd]) as far as the head is rigid:
% a variable of the context (not a let), a Skolem function, an inductive
% type or a constructor (not of a record with primitive projections, which
% has η), with the skeletons of the arguments, to depth 3; a product; else
% a hole.  Reduction commutes with substitution, so an instance of the
% atom has a head normal form with the same rigid part, and two atoms
% whose skeletons have different rigid heads at the same place are not
% convertible: no unification is tried between them (the try still counts
% one step of the budget: not counting it let the search go further in the
% same budget, which made the failures slower and solved no new problem
% on the bench).  The variables of the clauses are holes.  (On
% path.sorted_ltn_nth of the bench, 67% of the steps were tries of
% candidate clauses that fail, 24% calls to Rocq's unification, many of
% them between [is_true b] and [{in D & &, R}], an equation and a product.)
kind rsk type.
type rnode term -> list rsk -> rsk.
type rprod rsk.
type rhole rsk.

pred rskel i:list term, i:int, i:term, o:rsk.
rskel Vs D T S :- coq.reduction.lazy.whd T T1, rskel-whd Vs D T1 S.

pred rskel-whd i:list term, i:int, i:term, o:rsk.
rskel-whd _ _ (prod _ _ _) rprod :- !.
rskel-whd Vs D (app [H|As]) S :- !, rskel-app Vs D H As S.
rskel-whd Vs D H S :- rskel-app Vs D H [] S.

pred rskel-app i:list term, i:int, i:term, i:list term, o:rsk.
rskel-app Vs D H As (rnode H1 Ss) :- rigid Vs H H1, !,
  if (D > 0) (D1 is D - 1, std.map As (rskel Vs D1) Ss) (std.map As (_\ s\ s = rhole) Ss).
rskel-app _ _ _ _ rhole.

pred rigid i:list term, i:term, o:term.
rigid Vs H H :- name H, !, not (std.exists Vs (v\ v == H)), not (def H _ _ _).
rigid _ (pglobal G _) H :- !, rigid [] (global G) H.
rigid _ (global (indt _) as H) H :- !.
rigid _ (global (indc K) as H) H :- coq.env.indc->indt K I _, not (coq.env.record? I tt).

% [rsk-clash S1 S2]: the atoms of skeletons S1 and S2 are not convertible.
pred rsk-clash i:rsk, i:rsk.
rsk-clash (rnode H1 _) (rnode H2 _) :- not (H1 == H2), !.
rsk-clash (rnode _ As) (rnode _ Bs) :- !, std.length As N, std.length Bs N, std.exists2 As Bs rsk-clash.
rsk-clash rprod (rnode _ _).
rsk-clash (rnode _ _) rprod.

pred lit-rsk i:lit, o:rsk.
lit-rsk (pos _ S) S.
lit-rsk (neg _ S) S.

% [fill-rsk Vs L]: the skeleton of the literal L is computed (a literal may
% be shared by several clauses of [pcnf]).
pred fill-rsk i:list term, i:lit.
fill-rsk Vs (pos A S) :- var S, !, rskel Vs 3 A S.
fill-rsk Vs (neg A S) :- var S, !, rskel Vs 3 A S.
fill-rsk _ _.

pred cprod i:list (list lit), i:list (list lit), o:list (list lit).
cprod Xs Ys Zs :- std.map Xs (x\ r\ std.map Ys (y\ std.append x y) r) L, std.flatten L Zs.

pred pcnf i:term, o:list (list lit).
pred ncnf i:term, o:list (list lit).
pcnf {{ True }} [] :- !.
pcnf {{ False }} [[]] :- !.
pcnf {{ lp:A /\ lp:B }} Cs :- !, pcnf A CA, pcnf B CB, std.append CA CB Cs.
pcnf {{ lp:A \/ lp:B }} Cs :- !, pcnf A CA, pcnf B CB, cprod CA CB Cs.
pcnf {{ ~ lp:A }} Cs :- !, ncnf A Cs.
pcnf {{ lp:A <-> lp:B }} Cs :- !, pcnf {{ (lp:A -> lp:B) /\ (lp:B -> lp:A) }} Cs.
pcnf (prod _ A (_\ B)) Cs :- is-prop A, !, ncnf A CA, pcnf B CB, cprod CA CB Cs.
pcnf A [[pos A _]].
ncnf {{ True }} [[]] :- !.
ncnf {{ False }} [] :- !.
ncnf {{ lp:A /\ lp:B }} Cs :- !, ncnf A CA, ncnf B CB, cprod CA CB Cs.
ncnf {{ lp:A \/ lp:B }} Cs :- !, ncnf A CA, ncnf B CB, std.append CA CB Cs.
ncnf {{ ~ lp:A }} Cs :- !, pcnf A Cs.
ncnf {{ lp:A <-> lp:B }} Cs :- !, ncnf {{ (lp:A -> lp:B) /\ (lp:B -> lp:A) }} Cs.
ncnf (prod _ A (_\ B)) Cs :- is-prop A, !, pcnf A CA, ncnf B CB, std.append CA CB Cs.
ncnf A [[neg A _]].

% The clauses as rules (Harrison's contrapositives), asserted during the
% search: [contra M I R] when the clause has the literal M and the other
% literals R, [start-rule I C] for a clause C with negative literals only.
% I = [ins K Vs] records the hypothesis K the clause comes from and its
% variables Vs; the variables are universally quantified in the rule, so
% each use of the rule renames them.
kind inst type.
type ins int -> list term -> inst.
type goal-clause inst.

:index(2)
pred contra o:lit, o:inst, o:list lit.
pred start-rule o:inst, o:list lit.

pred clause-rules i:inst, i:list lit, o:list prop.
clause-rules I C Rs :-
  contras I [] C Ext,
  if (std.forall C (l\ sigma T S\ l = neg T S)) (Rs = [start-rule I C|Ext]) (Rs = Ext).

% [contras I Before After Rs]: the rules for the literals of After.
pred contras i:inst, i:list lit, i:list lit, o:list prop.
contras _ _ [] [].
contras I B [M|A] [contra M I R|Rs] :-
  std.append {std.rev B} A R, contras I [M|B] A Rs.

pred qrules i:int, i:qform, i:list term, o:list prop.
qrules K (qall T Q) Vs Rs :-
  (@pi-decl `x` T x\ qrules K (Q x) [x|Vs] (L x)), distribute L Rs.
qrules K (qbody B) Vs Rs :-
  std.rev Vs RVs, pcnf B Cs, std.forall {std.flatten Cs} (fill-rsk Vs),
  std.flatten {std.map Cs (clause-rules (ins K RVs))} Rs.

pred distribute i:(term -> list prop), o:list prop.
distribute (_\ []) [].
distribute (x\ [A x|L x]) [(pi x\ A x)|R] :- distribute L R.

% Model elimination with unification, after Harrison's Handbook, section
% 3.15 and HOL Light's meson.ml, as in Meson.v: [refute L P Q N0 N T]
% refutes the literal L under the path P (ancestors) and Q (ancestors and
% complements of the lemmas, literals refuted at the left of L), with N0
% subgoals that may still be created, N what is left; T is the tableau.
% Reduction with an identical literal is final; reduction by
% unification and extension are tried in turn on backtracking.
kind tab type.
type red tab.
type ext inst -> list tab -> tab.

pred same i:lit, i:lit.
same (pos A _) (pos B _) :- A == B.
same (neg A _) (neg B _) :- A == B.

% A literal larger than the bound of the option Meson Term Size is not
% refuted: unification can make terms grow exponentially (on
% eqtype.compareP, a lemma on a variable Q : Prop gets instances where Q is
% an atom whose type mentions Q again, and each depth doubled the time).
pred refute i:lit, i:list lit, i:list lit, i:int, o:int, o:tab.
refute L P Q N0 N T :- lit-fits L, refute-small L P Q N0 N T.

pred refute-small i:lit, i:list lit, i:list lit, i:int, o:int, o:tab.
refute-small L _ Q N N red :- step, compl L C, std.exists Q (same C), !.
refute-small L _ Q N N red :- compl L C, std.mem Q C1, step, not (lit-clash C C1), unify-lit C C1.
refute-small L P Q N0 N (ext I Ts) :-
  compl L C, contra-unify C I R, step,
  N1 is N0 - {std.length R}, N1 >= 0,
  not (std.exists R (r\ std.exists [L|P] (same r))),
  refute-list R [L|P] [L|Q] N1 N Ts.

% [lit-fits L]: the atom of L has at most Meson Term Size nodes; [fits T
% N M]: T has at most N nodes, M is what is left (the traversal stops as
% soon as N is passed, so it costs at most N steps).
pred lit-fits i:lit.
lit-fits (pos A _) :- term-size-limit S, fits A S _.
lit-fits (neg A _) :- term-size-limit S, fits A S _.

pred term-size-limit o:int.
term-size-limit S :- coq.option.get ["Meson", "Term", "Size"] (coq.option.int (some S)).

pred fits i:term, i:int, o:int.
fits _ N _ :- N =< 0, !, fail.
fits (app L) N M :- !, N1 is N - 1, fits-list L N1 M.
fits (prod _ T F) N M :- !, N1 is N - 1, fits T N1 N2, pi x\ fits (F x) N2 M.
fits (fun _ T F) N M :- !, N1 is N - 1, fits T N1 N2, pi x\ fits (F x) N2 M.
fits (let _ T V F) N M :- !, N1 is N - 1, fits T N1 N2, fits V N2 N3,
  pi x\ fits (F x) N3 M.
fits (match A R Bs) N M :- !, N1 is N - 1, fits-list [A, R|Bs] N1 M.
fits (fix _ _ T F) N M :- !, N1 is N - 1, fits T N1 N2, pi x\ fits (F x) N2 M.
fits _ N M :- M is N - 1.

pred fits-list i:list term, i:int, o:int.
fits-list [] N N.
fits-list [X|Xs] N M :- fits X N N1, fits-list Xs N1 M.

% Two literals are unified by Elpi's unification, else by first-order
% unification on curried applications ([unif]), else, with Meson
% Conversion "unification", by Rocq's unification (conversion, canonical
% structures) when one of them is ground (it matches the other one):
% Rocq's unification of two open atoms may run for very long (more than
% 20 min on fintype.lshift_subproof of the bench, not stopped by [timeout]).
% A slow failure of Rocq's unification (more than 5 ms) is remembered for
% the rest of the search (the same problem comes back at each depth of the
% iterative deepening: 100 times 0.1 s on finset.bigcup_disjoint).  The
% problem is kept as the pair of atoms where the unification variables are
% replaced by numbered marks, in order ([freeze]), with the skeleton of
% the two atoms ([skel]: head constants), which is compared first.  Only
% slow failures are kept, and the key is computed only when a skeleton
% matches: a key costs about 1 ms (Elpi traverses the atoms), more than
% most calls to Rocq's unification (0.2 to 1 ms).  (The key used to be the
% printing of the two atoms with all details, computed at each call, 5.6 ms:
% 7 s of the 7.3 s of the failure of ssrnat.inj_homo_ltn_in of the bench.)
% The choice of what is kept depends on the time, but not the result of
% the search: a problem kept fails anyway, and the step is counted before.
% (An if-then-else, not a disjunction: after a success, backtracking must
% not record the problem as a failure.)
% The match is kept only when it leaves both atoms ground: Rocq's
% unification may leave in the atom unknowns of its own (Rocq evars, for
% example the domain [?T] of a [fun x : ?T => ..]), and Elpi sees an evar
% whose context was extended, [?e@{x := t}], as a unification variable
% applied to the term t.  This is outside the pattern fragment of Elpi's
% unification, which stops with an error (not a failure) when it meets
% such a term, for example in the next call to Rocq's unification
% (morphism.mem_morphpre and perm.cast_perm_sym of the held-out test).
% With this check the atoms of the search never hold Rocq evars: the open
% atom given to Rocq has only the variables of the clauses.
pred unify-lit i:lit, i:lit.
unify-lit (pos A _) (pos A _) :- !.
unify-lit (neg A _) (neg A _) :- !.
unify-lit (pos A _) (pos B _) :- unify-atom A B.
unify-lit (neg A _) (neg B _) :- unify-atom A B.

pred lit-clash i:lit, i:lit.
lit-clash L1 L2 :- lit-rsk L1 S1, lit-rsk L2 S2, rsk-clash S1 S2.

pred unify-atom i:term, i:term.
unify-atom A B :- unif A B, !.
unify-atom A B :- conv-unify, (ground_term A ; ground_term B), not (sk-clash A B), !, step,
  unify-failures S, open_safe S Fs, skel A SA, skel B SB,
  not (known-failure Fs SA SB A B),
  gettimeofday T0,
  if (coq.unify-eq A B ok, ground_term A, ground_term B) true
     (gettimeofday T1, D is T1 - T0,
      if (D > 0.005) (freeze [A, B] K, stash_in_safe S (pr [SA, SB] K)) true, fail).

pred known-failure i:list (pair (list term) (list term)), i:term, i:term, i:term, i:term.
known-failure Fs SA SB A B :-
  std.exists Fs (f\ sigma K\ f = pr [SA, SB] K), !,
  freeze [A, B] K, std.mem! Fs (pr [SA, SB] K).

% [skel A S]: S is the head of A and the heads of its arguments, when they
% are constants (inductive types, constructors), [True] for the other
% subterms: a closed term, cheap to compute.
pred skel i:term, o:term.
skel (app [H|As]) (app [H1|As1]) :- !, skel-head H H1, std.map As skel-head As1.
skel A A1 :- skel-head A A1.

pred skel-head i:term, o:term.
skel-head (global _ as G) G :- !.
skel-head (pglobal G _) (global G) :- !.
skel-head (app [H|_]) H1 :- !, skel-head H H1.
skel-head _ {{ True }}.

pred unify-failures o:safe.

% [freeze Ts Ks]: Ks is Ts with each unification variable replaced by a
% mark (a primitive string, numbered by order of first occurrence), so
% that two problems equal up to renaming have the same key.  An applied
% variable [X a] is marked as a whole (compared with [==]; [var X Hd As]
% is not used: it instantiates X when X is seen under more binders).  The
% names (variables of the context, bound variables) are marked too: the
% key must be a closed term, to be kept in a safe.
pred freeze i:list term, o:list term.
freeze Ts Ks :- std.fold Ts [] uvars-of Vs, std.rev Vs RVs, std.map Ts (freeze-t RVs) Ks.

pred freeze-t i:list term, i:term, o:term.
freeze-t Vs X M :- var X, !, uvar-mark Vs X 0 M.
freeze-t _ X M :- name X, !, name-mark X M.
freeze-t Vs (app L) (app L1) :- !, std.map L (freeze-t Vs) L1.
freeze-t Vs (fun N T F) (fun N T1 F1) :- !, freeze-t Vs T T1, pi x\ freeze-t Vs (F x) (F1 x).
freeze-t Vs (prod N T F) (prod N T1 F1) :- !, freeze-t Vs T T1, pi x\ freeze-t Vs (F x) (F1 x).
freeze-t Vs (let N T V F) (let N T1 V1 F1) :- !, freeze-t Vs T T1, freeze-t Vs V V1,
  pi x\ freeze-t Vs (F x) (F1 x).
freeze-t Vs (match A R Bs) (match A1 R1 Bs1) :- !, freeze-t Vs A A1, freeze-t Vs R R1,
  std.map Bs (freeze-t Vs) Bs1.
freeze-t Vs (fix N K T F) (fix N K T1 F1) :- !, freeze-t Vs T T1, pi x\ freeze-t Vs (F x) (F1 x).
freeze-t _ X X.

pred uvars-of i:term, i:list term, o:list term.
uvars-of X Vs0 Vs :- var X, !, if (std.exists Vs0 (v\ v == X)) (Vs = Vs0) (Vs = [X|Vs0]).
uvars-of (app L) Vs0 Vs :- !, std.fold L Vs0 uvars-of Vs.
uvars-of (fun _ T F) Vs0 Vs :- !, uvars-of T Vs0 Vs1, pi x\ uvars-of (F x) Vs1 Vs.
uvars-of (prod _ T F) Vs0 Vs :- !, uvars-of T Vs0 Vs1, pi x\ uvars-of (F x) Vs1 Vs.
uvars-of (let _ T V F) Vs0 Vs :- !, uvars-of T Vs0 Vs1, uvars-of V Vs1 Vs2, pi x\ uvars-of (F x) Vs2 Vs.
uvars-of (match A R Bs) Vs0 Vs :- !, std.fold [A, R|Bs] Vs0 uvars-of Vs.
uvars-of (fix _ _ T F) Vs0 Vs :- !, uvars-of T Vs0 Vs1, pi x\ uvars-of (F x) Vs1 Vs.
uvars-of _ Vs Vs.

func name-mark term -> term.
name-mark X (primitive (pstring P)) :- S is "meson_name_" ^ {std.any->string X}, coq.string->pstring S P.

func uvar-mark list term, term, int -> term.
uvar-mark [V|_] X N (primitive (pstring P)) :- V == X, !,
  S is "meson_var_" ^ {std.any->string N}, coq.string->pstring S P.
uvar-mark [_|Vs] X N M :- N1 is N + 1, uvar-mark Vs X N1 M.

% [sk-clash A B]: A and B are not convertible because a Skolem term is
% against a different variable, a constructor or an inductive type, at
% the same place under variables, constructors and inductive types (they
% cannot be reduced away there).  Rocq's unification is not called then: it
% may unfold the constants around before failing (7 s for each problem
% [finv ?f (?f (sk ..)) = sk ..] against [finv f (f x) = x] on
% fingraph.finv_f_cycle of the bench).
pred is-skolem i:term.

pred sk-clash i:term, i:term.
sk-clash A B :- rigid-head A HA, rigid-head B HB, not (HA == HB),
  (is-skolem HA ; is-skolem HB), !.
sk-clash (app [H|As]) (app [H1|Bs]) :- rigid-head H H, H == H1, not (H = global (const _)),
  std.length As N, std.length Bs N, std.exists2 As Bs sk-clash.

% [rigid-head A H]: the head H of A is a variable of the context, a
% constructor or an inductive type.
pred rigid-head i:term, o:term.
rigid-head (app [H|_]) R :- !, rigid-head H R.
rigid-head H H :- name H, !.
rigid-head (global (indc _) as H) H :- !.
rigid-head (global (indt _) as H) H.

% [unif A B]: first-order unification where [F a1 .. ak], F a variable of
% a lemma, and [g b1 .. bn] (n > k) give F := g b1 .. b(n-k) (Elpi's
% unification compares the lists of arguments: it fails there).
pred unif i:term, i:term.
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

pred unif-spine i:term, i:list term, i:list term.
unif-spine F As Bs :-
  M is {std.length Bs} - {std.length As}, M > 0,
  std.split-at M Bs Hd Tl,
  if (Hd = [H]) (F = H) (F = app Hd),
  std.forall2 As Tl unif.

% [contra-unify C I R]: a rule [contra C1 I R] with C1 unifiable with C.
pred contra-unify i:lit, o:inst, o:list lit.
contra-unify C I R :- open-rsk C C0, contra C0 I R.
contra-unify C I R :- open-rsk C C0, contra C1 I R, not (C1 = C0), step, not (lit-clash C C1),
  unify-lit C C1.

% [open-rsk L L0]: L with a fresh skeleton (unification compares the atoms).
pred open-rsk i:lit, o:lit.
open-rsk (pos A _) (pos A _).
open-rsk (neg A _) (neg A _).

% [refute-list Ls P Q N0 N Ts], with Harrison's divide and conquer of the
% budget between the two halves of Ls (mexpands).
pred refute-list i:list lit, i:list lit, i:list lit, i:int, o:int, o:list tab.
refute-list [] _ _ N N [] :- !.
refute-list [L] P Q N0 N [T] :- !, refute L P Q N0 N T.
refute-list Ls P Q N0 N Ts :-
  M is {std.length Ls} div 2, std.split-at M Ls Ls1 Ls2,
  N1 is N0 div 2, N2 is N0 - N1,
  ((refute-list Ls1 P Q N1 R T1, B is N2 + R,
    refute-list Ls2 P {std.append {std.map Ls1 compl} Q} B N T2);
   (refute-list Ls2 P Q N1 R T2, B is N2 + R, refute-list Ls1 P Q B N T1, B - N > N1)),
  std.append T1 T2 Ts.

pred start i:int, o:tab.
start N (ext I Ts) :-
  start-rule I C, N1 is N - {std.length C}, N1 >= 0,
  refute-list C [] [] N1 _ Ts.

pred max-depth o:int.
max-depth 100.

% Iterative deepening; [Ok T] checks the instances of the tableau T
% (on failure the search goes on).
pred deepen i:int, i:(tab -> prop), o:tab.
deepen N Ok T :- start N T, step, Ok T, !.
deepen N Ok T :- max-depth M, N < M, N1 is N + 1, deepen N1 Ok T.

% The instances used by a tableau.
pred instances i:tab, i:list inst, o:list inst.
instances red Is Is.
instances (ext I Ts) Is0 Is :- std.fold Ts [I|Is0] instances Is.

pred same-inst i:inst, i:inst.
same-inst (ins K Vs) (ins K Ws) :- std.forall2 Vs Ws (x\ y\ x == y).

pred undup i:list inst, i:list inst, o:list inst.
undup [] _ [].
undup [goal-clause|Is] Seen R :- !, undup Is Seen R.
undup [I|Is] Seen R :- std.exists Seen (same-inst I), !, undup Is Seen R.
undup [I|Is] Seen [I|R] :- undup Is [I|Seen] R.

% A variable left free by the search is given the value of a variable of
% the context with the same type (types may be empty: without one, the
% instance is rejected).
pred ground-vars i:list prop, i:term, i:list term.
ground-vars Ctx {{ ~ lp:A }} Vs :- !, ground-vars Ctx (prod `_` A (_\ {{ False }})) Vs.
ground-vars Ctx (prod _ A (_\ B)) Vs :- is-prop A, A = {{ @ex lp:T _ }}, !,
  Vs = [V|Vs1], ground-var Ctx T V,
  pi h\ ground-vars Ctx B Vs1.
ground-vars Ctx (prod _ A (_\ B)) Vs :- is-prop A, !, pi h\ ground-vars Ctx B Vs.
ground-vars Ctx (prod _ T B) [V|Vs] :- !, ground-var Ctx T V, ground-vars Ctx (B V) Vs.
ground-vars _ _ [].

pred ground-var i:list prop, i:term, i:term.
ground-var Ctx T V :- var V, !, std.mem Ctx (decl V _ T1), T1 == T, !.
ground-var _ _ _.

% A hypothesis of the context without variables is not added again.
pred new-hyp i:list prop, i:list (pair term term), i:inst.
new-hyp Ctx Hs (ins K Vs) :-
  not (Vs = [], std.nth K Hs (pr P _), std.mem! Ctx (decl P _ _)).

% [check-instances Ctx Hs SDs T Ps Os]: Ps are the proofs and statements
% of the instances used by the tableau T, Hs the hypotheses (proofs and
% statements), SDs their Skolem functions, Os the Skolem terms of the
% instances used, with their formulas.  Rocq checks each proof against
% its statement (up to conversion).
pred check-instances i:list prop, i:list (pair term term), i:list (list skdef), i:tab,
  o:list (pair term term), o:list (pair term term).
check-instances Ctx Hs SDs T Ps Os :-
  std.rev {instances T []} Is0, undup Is0 [] Is1,
  std.forall Is1 (i\ sigma K Vs S\ i = ins K Vs, std.nth K Hs (pr _ S), ground-vars Ctx S Vs),
  std.flatten {std.map Is1 (i\ os\ sigma K Vs\ i = ins K Vs,
    std.map {std.nth K SDs} (d\ o\ sigma S D\ d = sk-def S D,
      o = pr {coq.mk-app S Vs} {subst-args D Vs}) os)} Os,
  std.filter Is1 (new-hyp Ctx Hs) Is,
  std.map Is (i\ p\ sigma K Vs P S Pf F\ i = ins K Vs, std.nth K Hs (pr P S),
     instance S P Vs Pf F, coq.typecheck Pf F ok, p = pr Pf F) Ps.

% Equality (option Meson Equality: "on", "retry" or "off"), as HOL Light's MESON
% ([create_equality_axioms] in meson.ml): when [=] occurs in the
% statements, reflexivity, the axiom [x = y -> x = z -> y = z] (symmetry
% and transitivity) and congruence axioms for the symbols that occur are
% added as ordinary lemmas, with their proofs.  A congruence axiom is
% for one argument position of a symbol (a constant, constructor,
% inductive type or variable of the context, applied to n arguments):
% [forall a1 .. an y, aj = y -> H a1 .. an = H a1 .. y .. an], or, when
% [H a1 .. an] is a proposition, [forall a1 .. an y, aj = y -> H a1 .. an
% -> H a1 .. y .. an]; positions whose type is a sort or a proposition
% are left out, and an axiom that Rocq does not type-check (a dependent
% position) too.  [=] itself has no congruence axiom.
eq-mode M :- coq.option.get ["Meson", "Equality"] (coq.option.string (some M)).

pred eq-axioms i:list term, o:list (pair term term).
eq-axioms Ss Ax :-
  std.fold Ss [] syms-of Syms,
  std.exists Syms (s\ s = pr {{ @eq }} 3), !,
  std.filter Syms (s\ not (s = pr {{ @eq }} _)) Syms1,
  std.flatten {std.map Syms1 cong-axioms} Congs,
  Ax0 = [pr {{ fun (A : Type) (x : A) => @eq_refl A x }} {{ forall (A : Type) (x : A), @eq A x x }},
        pr {{ fun (A : Type) (x y z : A) (e1 : @eq A x y) (e2 : @eq A x z) => @eq_ind A x (fun w : A => @eq A w z) e2 y e1 }}
           {{ forall (A : Type) (x y z : A), @eq A x y -> @eq A x z -> @eq A y z }} | Congs],
  std.filter Ax0 (a\ sigma P S\ a = pr P S, coq.typecheck P S ok) Ax.
eq-axioms _ [].

% [syms-of T S0 S]: the symbols of T, with their numbers of arguments.
pred syms-of i:term, i:list (pair term int), o:list (pair term int).
syms-of (app [H|As]) S0 S :- !, std.length As N,
  if (sym-ok H, not (std.mem! S0 (pr H N))) (S1 = [pr H N|S0]) (S1 = S0),
  std.fold As S1 syms-of S.
syms-of (prod _ T F) S0 S :- !, syms-of T S0 S1, pi x\ syms-of (F x) S1 S.
syms-of (fun _ T F) S0 S :- !, syms-of T S0 S1, pi x\ syms-of (F x) S1 S.
syms-of _ S S.

pred sym-ok i:term.
sym-ok (global _).
sym-ok (pglobal _ _).
sym-ok X :- name X, decl X _ _.

pred cong-axioms i:pair term int, o:list (pair term term).
cong-axioms (pr H N) Ax :-
  coq.typecheck H Ty ok,
  std.map-filter {std.iota N} (j\ a\ sigma S P\ cong-build H Ty N j [] S P,
    coq.typecheck P S ok, a = pr P S) Ax.
cong-axioms _ [].

% [cong-build H Ty K J ArgsRev S P]: the statement S and the proof P of the
% congruence axiom of H (of type Ty after the arguments ArgsRev, K
% arguments left) for the argument at position J.
pred cong-build i:term, i:term, i:int, i:int, i:list term, o:term, o:term.
cong-build H _ 0 J ArgsRev S P :- !,
  std.rev ArgsRev Args, std.nth J Args X,
  coq.typecheck X TJ ok, coq.typecheck TJ STJ ok,
  coq.reduction.lazy.whd STJ (sort (typ _)), not (coq.reduction.lazy.whd TJ (sort _)),
  coq.mk-app H Args L, coq.typecheck L R ok,
  std.length Args NA,
  (pi z\ sigma As\ replace-nth J z Args As, coq.mk-app H As (Lz z)),
  F = fun `z` TJ Lz,
  if (coq.reduction.lazy.whd R (sort prop))
     (S = prod `y` TJ (y\ prod `_` {{ @eq lp:TJ lp:X lp:y }} (_\ prod `_` L (_\ Lz y))),
      P = fun `y` TJ (y\ fun `e` {{ @eq lp:TJ lp:X lp:y }} (e\ fun `h` L (h\
            {{ @eq_ind lp:TJ lp:X lp:F lp:h lp:y lp:e }}))))
     (S = prod `y` TJ (y\ prod `_` {{ @eq lp:TJ lp:X lp:y }} (_\ app [{{ @eq }}, R, L, Lz y])),
      P = fun `y` TJ (y\ fun `e` {{ @eq lp:TJ lp:X lp:y }} (e\
            {{ @f_equal lp:TJ lp:R lp:F lp:X lp:y lp:e }}))),
  NA >= 0.
cong-build H Ty K J ArgsRev (prod N T S1) (fun N T P1) :-
  coq.reduction.lazy.whd Ty (prod N T F), K1 is K - 1,
  @pi-decl N T x\ cong-build H (F x) K1 J [x|ArgsRev] (S1 x) (P1 x).

pred replace-nth i:int, i:term, i:list term, o:list term.
replace-nth 0 Z [_|Xs] [Z|Xs] :- !.
replace-nth J Z [X|Xs] [X|Ys] :- J1 is J - 1, replace-nth J1 Z Xs Ys.

% The hypotheses: the lemmas given and the hypotheses of the context,
% each with its other readings.
pred ctx-hyps i:list prop, o:list (pair term term).
ctx-hyps [] [].
ctx-hyps [decl X _ T|Ctx] Hs :- is-prop T, !,
  readings X T Rs, ctx-hyps Ctx Hs1, std.append Rs Hs1 Hs.
ctx-hyps [_|Ctx] Hs :- ctx-hyps Ctx Hs.

pred lemma i:argument, o:list (pair term term).
lemma (trm P) Rs :- coq.typecheck P S ok, readings P S Rs.

pred hyp-rules i:list qform, i:int, o:list prop.
hyp-rules [] _ [].
hyp-rules [Q|Qs] K Rs :-
  qrules K Q [] R1, K1 is K + 1, hyp-rules Qs K1 R2, std.append R1 R2 Rs.

% [quant-def S Q]: the definition [forall ps, B -> A] read with its
% variables ps and its conclusion A kept as an atom (A may be a product).
pred quant-def i:term, o:qform.
quant-def (prod _ A (_\ B)) (qbody (prod `_` A (_\ B))) :- is-prop A, !.
quant-def (prod N T B) (qall T Q) :- @pi-decl N T x\ quant-def (B x) (Q x).

% [search Ctx G Hs Ss Ds T]: T proves the goal G from the instances found
% by the search (Ss: the Skolemized statements of the hypotheses Hs, Ds:
% the Skolem functions): [(_ : F1 -> .. -> Fn -> G) Pf1 .. Pfn], after the
% case splits of the Skolem terms.
pred search i:list prop, i:term, i:list (pair term term), i:int, i:list (pair term (list skdef)), o:term.
search Ctx G Hs N SSs T :-
  std.unzip SSs Ss SDs, std.flatten SDs Ds, std.split-at N Ss Ss1 Ss2,
  hyp-rules {std.append {std.map Ss1 quant} {std.map Ss2 quant-def} } 0 R1,
  ncnf G GCs, std.forall {std.flatten GCs} (fill-rsk []), std.map GCs (c\ r\ sigma Rs\ clause-rules goal-clause c Rs,
                              r = Rs) GRs,
  std.flatten [R1|GRs] Rules,
  budget-init Lim, new_safe Failures,
  if ([Lim, unify-failures Failures|Rules] => deepen 0 (t\ check-instances Ctx Hs SDs t Ps Os) _) true
     (max-depth M, Lim => search-fail "meson: no first-order proof found up to depth" M),
  split-term Ds Ctx Os Ps G T.

solve (goal _ _ _ _ _ as Goal) GL :- eq-mode "retry", !,
  if (retry-first => solve-pass ff Goal T) true (solve-pass tt Goal T),
  refine T Goal GL.
solve (goal _ _ _ _ _ as Goal) GL :-
  if (eq-mode "on") (E = tt) (E = ff), solve-pass E Goal T, refine T Goal GL.

% [solve-pass E Goal T]: T proves the goal; E: with the equality axioms.
% In the first search of the mode "retry" ([retry-first]), a failure is a
% failure of Elpi (not an error), and the choice points before the search
% are cut, so that the search is not run again.
pred retry-first.

pred search-fail i:string, i:int.
search-fail _ _ :- retry-first, !, fail.
search-fail Msg M :- budget-fail Msg M.

pred solve-pass i:bool, i:goal, o:term.
solve-pass E (goal Ctx _ G _ Args) T :-
  std.map Args lemma Lss, std.flatten Lss Ls, ctx-hyps Ctx Hs0, std.append Ls Hs0 Hs2,
  if (E = tt) (eq-axioms [G|{std.map Hs2 (h\ s\ h = pr _ s)}] EAx) (EAx = []),
  std.append Hs2 EAx Hs1,
  std.fold Hs1 [] (h\ d0\ d\ sigma S\ h = pr _ S, defs-of [] S d0 d) Defs,
  std.append Hs1 {std.rev Defs} Hs,
  std.append {std.map Hs1 (h\ r\ sigma S\ h = pr _ S, r = sk-done S)}
             {std.map {std.rev Defs} (h\ r\ sigma S\ h = pr _ S, sk-top S r)} Rs, !,
  sk-open Rs [] [] (ss\ search Ctx G Hs {std.length Hs1} ss T).

}}.

(* The goal is introduced, also when it is an atom that unfolds to a
   product (option Meson Unfold).  An existential hypothesis
   [exists x, P x] is eliminated (a new x with P x), an existential goal
   is refuted: [~ exists x, P x] is the hypothesis [forall x, ~ P x]. *)
Ltac meson_intros :=
  intros; repeat (elpi meson_unfold_goal; intros).

Ltac meson_ex_goal :=
  repeat match goal with H : ex _ |- _ => destruct H end;
  lazymatch goal with |- ex _ => apply NNPP; intro | _ => idtac end.

Tactic Notation "meson" "[" ne_constr_list_sep(ls, ";") "]" :=
  meson_intros; meson_ex_goal; elpi meson_fo ltac_term_list:(ls); meson.
Tactic Notation "meson" "[" "]" :=
  meson_intros; meson_ex_goal; elpi meson_fo; meson.

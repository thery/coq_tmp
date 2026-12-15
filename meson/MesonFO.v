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
kind lit type.
type pos, neg term -> lit.

pred compl i:lit, o:lit.
compl (pos T) (neg T).
compl (neg T) (pos T).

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
pcnf A [[pos A]].
ncnf {{ True }} [[]] :- !.
ncnf {{ False }} [] :- !.
ncnf {{ lp:A /\ lp:B }} Cs :- !, ncnf A CA, ncnf B CB, cprod CA CB Cs.
ncnf {{ lp:A \/ lp:B }} Cs :- !, ncnf A CA, ncnf B CB, std.append CA CB Cs.
ncnf {{ ~ lp:A }} Cs :- !, pcnf A Cs.
ncnf {{ lp:A <-> lp:B }} Cs :- !, ncnf {{ (lp:A -> lp:B) /\ (lp:B -> lp:A) }} Cs.
ncnf (prod _ A (_\ B)) Cs :- is-prop A, !, pcnf A CA, ncnf B CB, std.append CA CB Cs.
ncnf A [[neg A]].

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
  if (std.forall C (l\ sigma T\ l = neg T)) (Rs = [start-rule I C|Ext]) (Rs = Ext).

% [contras I Before After Rs]: the rules for the literals of After.
pred contras i:inst, i:list lit, i:list lit, o:list prop.
contras _ _ [] [].
contras I B [M|A] [contra M I R|Rs] :-
  std.append {std.rev B} A R, contras I [M|B] A Rs.

pred qrules i:int, i:qform, i:list term, o:list prop.
qrules K (qall T Q) Vs Rs :-
  (@pi-decl `x` T x\ qrules K (Q x) [x|Vs] (L x)), distribute L Rs.
qrules K (qbody B) Vs Rs :-
  std.rev Vs RVs, pcnf B Cs,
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
same (pos A) (pos B) :- A == B.
same (neg A) (neg B) :- A == B.

% A literal larger than the bound of the option Meson Term Size is not
% refuted: unification can make terms grow exponentially (on
% eqtype.compareP, a lemma on a variable Q : Prop gets instances where Q is
% an atom whose type mentions Q again, and each depth doubled the time).
pred refute i:lit, i:list lit, i:list lit, i:int, o:int, o:tab.
refute L P Q N0 N T :- lit-fits L, refute-small L P Q N0 N T.

pred refute-small i:lit, i:list lit, i:list lit, i:int, o:int, o:tab.
refute-small L _ Q N N red :- step, compl L C, std.exists Q (same C), !.
refute-small L _ Q N N red :- compl L C, std.mem Q C1, step, unify-lit C C1.
refute-small L P Q N0 N (ext I Ts) :-
  compl L C, contra-unify C I R, step,
  N1 is N0 - {std.length R}, N1 >= 0,
  not (std.exists R (r\ std.exists [L|P] (same r))),
  refute-list R [L|P] [L|Q] N1 N Ts.

% [lit-fits L]: the atom of L has at most Meson Term Size nodes; [fits T
% N M]: T has at most N nodes, M is what is left (the traversal stops as
% soon as N is passed, so it costs at most N steps).
pred lit-fits i:lit.
lit-fits (pos A) :- term-size-limit S, fits A S _.
lit-fits (neg A) :- term-size-limit S, fits A S _.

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
% A failure of Rocq's unification is remembered for the rest of the search
% (the same problem comes back at each depth of the iterative deepening:
% 100 times 0.1 s on finset.bigcup_disjoint); the problem is kept as its
% printing with all details (Printing All), where the unification
% variables are numbered in order.  (An if-then-else, not a disjunction:
% after a success, backtracking must not record the problem as a failure.)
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
unify-lit C C :- !.
unify-lit (pos A) (pos B) :- unify-atom A B.
unify-lit (neg A) (neg B) :- unify-atom A B.

pred unify-atom i:term, i:term.
unify-atom A B :- unif A B, !.
unify-atom A B :- conv-unify, (ground_term A ; ground_term B), !, step,
  (@ppall! => coq.term->string A SA), (@ppall! => coq.term->string B SB),
  K is SA ^ " =?= " ^ SB, unify-failures S, open_safe S Fs, not (std.mem! Fs K),
  if (coq.unify-eq A B ok, ground_term A, ground_term B) true (stash_in_safe S K, fail).

pred unify-failures o:safe.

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
unif (app As) (app Bs) :- !, std.forall2 As Bs unif.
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
contra-unify C I R :- contra C I R.
contra-unify C I R :- contra C1 I R, not (C1 = C), step, unify-lit C C1.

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

% [check-instances Ctx Hs T Ps]: Ps are the proofs and statements of the
% instances used by the tableau T, Hs the hypotheses (proofs and statements).
% Rocq checks each proof against its statement (up to conversion).
pred check-instances i:list prop, i:list (pair term term), i:tab, o:list (pair term term).
check-instances Ctx Hs T Ps :-
  std.rev {instances T []} Is0, undup Is0 [] Is1,
  std.filter Is1 (new-hyp Ctx Hs) Is,
  std.map Is (i\ p\ sigma K Vs P S Pf F\ i = ins K Vs, std.nth K Hs (pr P S),
     ground-vars Ctx S Vs, instance S P Vs Pf F,
     coq.typecheck Pf F ok, p = pr Pf F) Ps.

% The hypotheses: the lemmas given and the hypotheses of the context,
% each with its other readings.
pred ctx-hyps i:list prop, o:list (pair term term).
ctx-hyps [] [].
ctx-hyps [decl X _ T|Ctx] Hs :- is-prop T, !,
  readings X T Rs, ctx-hyps Ctx Hs1, std.append Rs Hs1 Hs.
ctx-hyps [_|Ctx] Hs :- ctx-hyps Ctx Hs.

pred lemma i:argument, o:list (pair term term).
lemma (trm P) Rs :- coq.typecheck P S ok, readings P S Rs.

pred hyp-rules i:list (pair term term), i:int, o:list prop.
hyp-rules [] _ [].
hyp-rules [pr _ S|Hs] K Rs :-
  quant S Q, qrules K Q [] R1, K1 is K + 1, hyp-rules Hs K1 R2,
  std.append R1 R2 Rs.

% The goal G proved from the instances: [(? : F1 -> .. -> Fn -> G) Pf1 .. Pfn].
pred add-hyps i:list (pair term term), i:goal, o:list sealed-goal.
add-hyps Ps (goal _ _ G _ _ as Goal) GL :-
  std.fold-right Ps G (p\ t\ r\ sigma Pf F\ p = pr Pf F, r = prod `_` F (_\ t)) FG,
  std.map Ps (p\ pf\ sigma F\ p = pr pf F) Pfs,
  refine (app [{{ (_ : lp:FG) }} | Pfs]) Goal GL.

solve (goal Ctx _ G _ Args as Goal) GL :-
  std.map Args lemma Lss, std.flatten Lss Ls, ctx-hyps Ctx Hs0, std.append Ls Hs0 Hs,
  hyp-rules Hs 0 R1,
  ncnf G GCs, std.map GCs (c\ r\ sigma Rs\ clause-rules goal-clause c Rs,
                              r = Rs) GRs,
  std.flatten [R1|GRs] Rules,
  budget-init Lim, new_safe Failures,
  if ([Lim, unify-failures Failures|Rules] => deepen 0 (t\ check-instances Ctx Hs t Ps) _) true
     (max-depth M, Lim => budget-fail "meson: no first-order proof found up to depth" M),
  add-hyps Ps Goal GL.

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

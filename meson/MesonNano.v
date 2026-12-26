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

   Several types (sorts) [S i] (the reading: prep/elpi/types.elpi): the domain
   is [{i & S i}]; a sort with an element known has no guard (its symbols
   read their arguments through [cast]), the quantifiers over the others
   are guarded by the predicate "of sort i" ([relm]), and the function
   symbols into them have typing axioms, premises proved by [erefl];
   [nanom_sound] gives the many-sorted meaning [sholds] of [g] from a
   certificate for [relm g] when [g] is well sorted ([wsf], computed).
   The same reading is used when no element of the only type is known
   (the sort [unit] is added).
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
From Meson Require Import MesonFTerm MesonFCheck MesonXRead.
From Meson Require Export MesonPrep.
From Prep Require Export Prep PrepMathcomp.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* The formula of nano: ⊤ is (kt ⇒ kt), ⊥ is (kf ∧ ¬kf), as nanoCoP reads
   $true and $false (nanocop_tptp2.pl l. 61-62). *)
Definition nanof (kt kf : nat) :=
  xread (QImp (QAtom kt [::]) (QAtom kt [::])) (QAnd (QAtom kf [::]) (QImp (QAtom kf [::]) QBot)).

(* nano's reading has the same meaning, whatever [kt] and [kf]. *)
Lemma nanof_holds D d0 F P kt kf g e :
  holds d0 F P e (nanof kt kf g) <-> @xholds D d0 F P e g.
Proof. by apply: xread_holds => [e1 /= //|e1 /= [Hk /(_ Hk)]]. Qed.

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
Elpi Accumulate Db prep.hooks.
Elpi Accumulate File nano_rocq.
Elpi Accumulate lp:{{

% ----------------------------------------------------------- reification

% The reification is rq-rf (rocq-terms.elpi), with nano's terms: the
% function K applied to Ts is [fa K Ts] (tofcheck).
rq-who "nano:".
rq-mk-term K Ts (fa K Ts).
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
element Ctx D _ X :- rq-ctx-element Ctx D X, !.
element _ _ Fs X :- std.mem Fs (rsym X 0), !.
element _ D _ X :- ts-constant-constructor D X.

% ------------------------------------------------------- the tactic

% A goal [forall x : S, A] with S a sort ([forall p : Prop, ..], [forall
% T : Type, ..]) is not first order: x is introduced first.
pred intro-solve term, goal -> list sealed-goal.
intro-solve A (goal _ _ _ _ Args as G) GL :-
  refine {{ fun _ : lp:A => _ }} G [G1],
  coq.ltac.set-goal-arguments Args G G1 G2,
  coq.ltac.open solve G2 GL.

% The preprocessor (prep/) gives slices, each a goal convertible to the
% goal, facts (instances of the facts with type parameters, helper facts,
% equations of definitions) and their statements; they are tried in
% order (nano-slice).
solve (goal _ _ Ty _ _ as G) GL :-
  coq.reduction.lazy.whd Ty (prod _ A _), prep-sort? A, !, intro-solve A G GL.
solve (goal _ _ Ty _ Args as G) GL :-
  std.map Args (a\ h\ a = trm h) Hs00,
  prep-problems "nano:" Ty Hs00 Slices,
  prep-first-slice Slices (s\ nano-slice s G GL).

% [nano-slice S G GL]: G proved with the facts of the slice S, read as
% its goal Ty1 (convertible to the goal of G: the proof term is
% elaborated against Ty1, the kernel checks the conversion at Qed).
pred nano-slice prep-slice, goal -> list sealed-goal.
nano-slice (prep-slice Ty1 Hs0 As0) (goal Ctx R _ E A) GL :-
  nano-solve Hs0 As0 (goal Ctx R Ty1 E A) GL.

% [nano-solve Hs0 As0 G GL]: the goal G with the facts Hs0 of statements
% As0: the sorts Ds of the goal (nano-sorts), the equality axioms added,
% then: one sort with an element known, nano-prove; otherwise
% nano-prove-sorted, the reading in the sum of the sorts.
pred nano-solve list term, list term, goal -> list sealed-goal.
nano-solve Hs0 As0 (goal Ctx _ Ty _ _ as G) GL :-
  nano-sorts Ty As0 Ds,
  rq-premises As0 Ty Form0,
  ts-domain-clauses Ds Cs,
  (Cs => rq-rf Form0 (rsyms [] []) _ (rsyms PSyms0 FSyms0)),
  % the equality axioms, when the goal or the facts have [@eq D]
  ts-eq-axioms Ds PSyms0 FSyms0 Axs,
  std.map Axs (p\ h\ p = pr h _) EHs, std.map Axs (p\ a\ p = pr _ a) EAs,
  std.append Hs0 EHs Hs, std.append As0 EAs As,
  if (Ds = [D], element Ctx D FSyms0 D0) (nano-prove G D D0 Hs As GL)
     (nano-prove-sorted G Ds FSyms0 Hs As GL).

% [nano-refine P G GL]: the goal G refined by the proof term P, an error
% (with Rocq's diagnostic) if it does not typecheck or does not prove G.
pred nano-refine term, goal -> list sealed-goal.
nano-refine P G GL :- refine P G GL, !.
nano-refine P (goal _ _ Ty _ _) _ :- coq.typecheck P T D, !,
  if (D = ok) (coq.unify-leq T Ty D1, coq.error "nano: internal error (the proof term does not prove the goal):" D1)
     (coq.error "nano: internal error (the proof term does not typecheck):" D).

% [nano-search F Ps Fs OT CT KT KF]: nano proves F; OT and CT, its
% certificate for fcheck (the β nodes where the path takes the second
% child; the table and the walk), Ps and Fs the names of the predicate
% and function symbols, KT and KF the numbers of nano's atoms true___ and
% false___.
pred nano-search form -> list string, list string, term, term, term, term.
nano-search F Ps Fs OT CT KT KF :-
  nano-attempt F C,
  std.assert! (fcert-syms F C _ O Objs T Fs Ps) "nano: the certificate is not translated",
  std.assert! (rq-list {{ pos }} rq-pos O OT, rfc Objs T CT) "nano: internal error (rcert)",
  kindex Ps "true___" KT, kindex Ps "false___" KF.

% [nano-attempt F C]: nano proves F, certificate C, within the step
% budget; an error if no proof is found (a failure only in a slice that
% is not the last one: prep-soft, prep/elpi/ho.elpi).
pred nano-attempt form -> cert.
nano-attempt F C :- nano-bounded F C, !.
nano-attempt _ _ :- prep-soft, !, fail.
nano-attempt _ _ :- coq.error "nano: no proof found".

% [nano-bounded F C]: nano proves F, certificate C, within the step budget
% [nano-budget] (the calls of close, as nano/test.elpi counts them; 0, the
% default: no bound).  A file sets it with [Elpi Accumulate nano lp:{{
% :before "nano-budget" nano-budget 20000. }}].
pred nano-bounded form -> cert.
nano-bounded F C :- nano-budget Max, Max > 0, !, new_int N0,
  (pi D P A Ct\ close D P A Ct :- new_int N, N - N0 > Max, !, fail) ==> nano F C.
nano-bounded F C :- nano F C.

% [nano-budget Max]: the step budget of the search (0: no bound).
pred nano-budget o:int.
:name "nano-budget"
nano-budget 0.

% [nano-prove G D D0 Hs As GL]: G proved by nano with the facts Hs (of
% statements As), D the domain and D0 an element (nanof_sound).
pred nano-prove goal, term, term, list term, list term -> list sealed-goal.
nano-prove (goal _ _ Ty _ _ as G) D D0 Hs As GL :-
  rq-premises As Ty Form,
  (rq-domain D => rq-rf Form (rsyms [] []) F (rsyms PSyms FSyms)),
  nano-search F Ps Fs OT CT KT KF,
  std.assert! (rq-x [] F Ps Fs X) "nano: internal error (rq-x)",
  std.assert! (rq-table D D0 {{ Prop }} {{ fun _ : seq lp:D => True }} PSyms "p:" Ps PT,
    rq-table D D0 D {{ fun _ : seq lp:D => lp:D0 }} FSyms "f:" Fs FT) "nano: internal error (rq-table)",
  coq.mk-app {{ @nanof_sound lp:KT lp:KF lp:X lp:OT lp:CT _ lp:D lp:D0 lp:FT lp:PT }} Hs P,
  ts-report F P, nano-refine P G GL.

% ------------------------------------------------------ the preprocessor

% nano calls the preprocessor (prep/) in solve (prep-problems,
% prep-first-slice), here, and in the guards of the reification (rq-rf,
% rocq-terms.elpi).

% nano's terms for the typing axioms (prep/elpi/types.elpi).
ts-mk-term K Ts (fa K Ts).

% [nano-sorts Ty As Ds]: Ds the sorts of the goal Ty and of the facts of
% statements As ([unit] if none, prep/elpi/types.elpi).
pred nano-sorts term, list term -> list term.
nano-sorts Ty As Ds :-
  rq-premises As Ty Form,
  ts-domains-of tt Form [] Ds0,
  (Ds0 = [], Ds = [{{ unit }}] ; Ds = Ds0), !.

% [nano-prove-sorted G Ds0 Fs Hs As GL]: G proved by nano over the sorts
% Ds0 (Fs the function symbols of the goal), with the facts Hs (of
% statements As): the domain is [{i & Sm i}], Sm the table of the sorts
% Ds (Ds0, and unit if no sort has an element known); nano proves the
% relativised formula (prep/elpi/types.elpi): the quantifiers over the sorts
% with an element known (the monotone sorts Ms) have no guard, the others
% the guard "of sort i"; the typing axioms of the function symbols into
% the sorts not in Ms are premises (nanom_sound).
pred nano-prove-sorted goal, list term, list rsym, list term, list term -> list sealed-goal.
nano-prove-sorted (goal Ctx _ Ty _ _ as G) Ds0 Fs0 Hs As GL :-
  ts-element-or-unit Ctx Ds0 Fs0 Ds I X0,
  rq-premises As Ty Form,
  std.length Ds M, ts-guard-syms M GSyms,
  ts-sort-table Ds Sm, D = {{ @sigT nat lp:Sm }},
  rq-nat I NI, D0 = {{ @existT nat lp:Sm lp:NI lp:X0 }},
  ts-domain-clauses Ds Cs,
  (ts-sorts Ds => Cs => rq-rf Form (rsyms GSyms []) F0 (rsyms PSyms FSyms)),
  ts-mono-sorts Ctx Ds FSyms Ms, std.map Ms (p\ i\ p = pr i _) MIs,
  ts-typing-axioms Ds Sm MIs FSyms TAs,
  std.map TAs (p\ a\ p = pr a _) TAFs, std.map TAs (p\ h\ p = pr _ h) TAHs,
  ts-imps TAFs F0 F1, ts-erase MIs F1 F,
  nano-search F Ps Fs OT CT KT KF,
  std.length Ps B, rq-nat B NB,
  std.assert! (ts-xrs M B [] F1 Ps Fs X) "nano: internal error (ts-xrs)",
  std.assert! (ts-rtable-s Sm Ds D D0 {{ Prop }} {{ fun _ : seq lp:D => True }} PSyms M "p:" Ps PT,
    ts-rtable-s Sm Ds D D0 D {{ fun _ : seq lp:D => lp:D0 }} FSyms 0 "f:" Fs FT,
    ts-arg-sorts Ds PSyms "p:" Ps PS, ts-arg-sorts Ds FSyms "f:" Fs FS,
    ts-out-sorts Ds FSyms Fs FO, ts-elements Sm Ms E) "nano: internal error (ts-rtable-s)",
  std.append TAHs Hs Hs1,
  coq.mk-app {{ @nanom_sound lp:KT lp:KF lp:PS lp:FS lp:FO lp:NB lp:X lp:OT lp:CT lp:Sm lp:D0 lp:E lp:FT lp:PT _ }}
    Hs1 P,
  ts-report F P, nano-refine P G GL.

}}.

(* [nano] and [nano [h1; ..; hn]] (the facts h1 .. hn): the certificate
   of nano is checked by [vm_compute]. *)
Ltac nano_check := vm_compute; reflexivity.
Tactic Notation "nano" := elpi nano; nano_check.
Tactic Notation "nano" "[" ne_constr_list_sep(ls, ";") "]" :=
  elpi nano ltac_term_list:(ls); nano_check.

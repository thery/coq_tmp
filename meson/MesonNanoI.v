(* The tactic [nanoi]: nanoi's search (Otten's nanoCoP-i 2.0 in λProlog,
   nano/nanoi.elpi) on an intuitionistic Rocq goal, its certificate
   checked by Rocq.

   Propositional goals: the goal (with the facts given to the tactic as
   premises) is reified into a formula [f] of [form] (MesonCore.v) and a
   list [env] of its atoms, so that the goal is [fsem env [::] f] up to
   conversion.  nanoi's certificate is translated by nano/toicheck.elpi
   into an [icert] (MesonIConn.v), with the list [rs] of the positions of
   its [IBetaS] nodes, and the goal is refined with
   [nanoi_propp_sound env f rs t] ([icheckp_fsem], IPCFmp.v): [icheckp]
   accepts [t] for [f], so [f] is forced in every finite Kripke model
   ([icheckp_sound]), so it is provable in a cut-free sequent calculus
   ([fmp_complete]), so it holds in [Prop].

   What the kernel checks: the conversion of the goal with
   [fsem env [::] f], [icheckp] (by [vm_compute]), the proofs of
   [icheckp_sound], [fmp_complete] and [prv_sound].  No axiom.

   First-order goals (quantifiers over one type [D], with an element [d0]
   in the context, symbols as in the tactic nano): no checker by
   reflection.  The certificate gives the instances of the γ nodes (the
   values of the term variables of each clause copy) and the
   eigenvariables of the δ nodes (Skolem terms); nanocheck/nanoi-rebuild.elpi
   then searches an intuitionistic sequent proof that uses only those
   instances and only the subformulas the certificate connects, and
   builds it as a Rocq proof term.  The kernel checks that term against
   the goal: no axiom, and no lemma of this file is involved.  A
   certificate whose proof is not rebuilt (search bound reached) makes
   the tactic fail with "the proof is not rebuilt".

   Several types (or one type without an element in the context): the
   goal is read in the sum of its types, with guards on the sorts
   without element known and typing axioms for the functions into them
   (prep/elpi/types.elpi, nanocheck/nanoi-sorts.elpi); the formula,
   stated over fresh symbols, is proved as above, then instantiated with
   the symbols of the goal read in the sum, and [nanois_sound] gives the
   goal (nanocheck/nanoi-sorts-rebuild.elpi).  No axiom.

   Nothing of the Elpi side is trusted: the reification
   (nanocheck/nanoi-reify.elpi), nanoi's search, the translation and the
   rebuild only propose the proof term.

   The tactic [nanoi_kripke] (MesonNanoIKripke.v) proves first-order
   goals the other way: nanoi's certificate is checked by reflection with
   the Kripke checker [ficheck] (MesonFICheck.v), axiom [classic].

   [elpi nanoi "S"] runs nanoi with the settings of the stage S of Otten's
   schedule (as nanobench/benchi.elpi) and without the path limit 12. *)

From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
(* MesonPrep first (the reading of goals over several types): the name
   [pos] of MesonFTerm is then hidden by the propositional checker's. *)
From Meson Require Import MesonFTerm MesonPrep.
From Prep Require Export Prep PrepMathcomp.
From Meson Require Import MesonCore MesonLJ MesonIConn IPCFmp.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* A certificate that [icheckp] accepts for [f], with the positions [rs]
   of its [IBetaS] nodes, proves the proposition of [f], whatever the
   propositions of its atoms. *)
Theorem nanoi_propp_sound env f rs t : icheckp (flat false f) rs t -> fsem env [::] f.
Proof. exact: icheckp_fsem. Qed.

(* Several types (sorts): the meaning in the sum of the sorts of [relm E
   base g] (MesonPrep.v: the guards of the sorts with an element in [E]
   dropped, the symbols reading their arguments through [cast]) gives the
   many-sorted meaning of [g], when [g] is well sorted ([wsf], computed);
   [relm_agree], no axiom.  The tactic proves [relm E base g] by the
   rebuilt proof term (nanocheck/nanoi-sorts-rebuild.elpi). *)
Theorem nanois_sound (S : nat -> Type) (d0 : {j & S j}) (E : seq {j & S j}) ps fs fo base
    (Fc : nat -> seq {j & S j} -> {j & S j}) (Pc : nat -> seq {j & S j} -> Prop) g :
  wsf E ps fs fo base [::] g ->
  xholds d0 (Fw d0 E fs fo Fc) (guardP d0 base (Pw d0 E ps Pc)) [::] (relm E base g) ->
  sholds d0 (Fw d0 E fs fo Fc) (guardP d0 base (Pw d0 E ps Pc)) [::] g.
Proof.
move=> Hw H; have Ha : agree d0 E [::] [::] [::] by [].
by apply/(@relm_agree S d0 E ps fs fo base Fc Pc (guardP_spec d0 base _) [::] [::] [::] g Hw Ha).
Qed.

(* The end of the route over several types (ts-vm-close,
   nanocheck/nanoi-sorts-rebuild.elpi): the goal is [gty] (the facts as
   premises) applied to the facts by [f], [gty] is the conclusion [concl]
   of [p] (nanois_sound), and [h], the rebuilt proof of the guarded
   formula, proves the last premise of [p]; the first one, that the
   formula is well sorted, is left as a goal (computed by nanoi_check).
   The two conversions, of [concl] with [gty] and of the type of [h]
   with the last premise of [p], are left to the kernel's virtual
   machine at Qed ([vm_cast_no_check]): the default conversion unfolds
   the readings in the sum slowly. *)
Ltac nanoi_vm_close gty f concl p h :=
  let g := fresh "g" in
  enough (g : gty) by exact (f g);
  let c := fresh "c" in
  enough (c : concl) by vm_cast_no_check c;
  refine (p _ _); [ | vm_cast_no_check h ].

(* ------------------------------------------------------------------ tactic *)

(* nanoi, the translation toicheck, the reification of the goal, the
   rebuild and the code shared by the tactics, one file built by make
   (nanoi-core.elpi, nanoi.elpi, toicheck.elpi, nanocheck/nanoi-reify.elpi,
   nanocheck/nanoi-rebuild.elpi, nanocheck/rocq-terms.elpi). *)
From Meson.nanocheck Extra Dependency "nanoi_rocq.elpi" as nanoi_rocq.

Elpi Tactic nanoi.
Elpi Accumulate Db prep.hooks.
Elpi Accumulate File nanoi_rocq.
Elpi Accumulate lp:{{

% The prefix of the error messages of the reification (rocq-terms.elpi).
rq-who "nanoi:".

% ------------------------------------------------------- Rocq terms

pred ni-gstr list (list bool) -> term.
ni-gstr G T :- rq-list {{ seq bool }} rq-pos G T.

pred ni-binding pair (list bool) (list (list bool)) -> term.
ni-binding (pr Q G) {{ (lp:P, lp:H) }} :- rq-pos Q P, ni-gstr G H.

pred ni-form rform -> term.
ni-form (fatom K) {{ FAtom lp:N }} :- rq-nat K N.
ni-form ftop {{ FTop }}.
ni-form fbot {{ FBot }}.
ni-form (fand A B) {{ FAnd lp:X lp:Y }} :- ni-form A X, ni-form B Y.
ni-form (for A B) {{ FOr lp:X lp:Y }} :- ni-form A X, ni-form B Y.
ni-form (fimp A B) {{ FImp lp:X lp:Y }} :- ni-form A X, ni-form B Y.

pred ni-icert icert -> term.
ni-icert itrue {{ ITrue }}.
ni-icert ilem {{ ILem }}.
ni-icert (ialpha D T) {{ IAlpha lp:B lp:C }} :- rq-bool D B, ni-icert T C.
ni-icert (ibeta G T0 T1) {{ IBeta lp:V lp:C0 lp:C1 }} :-
  ni-gstr G V, ni-icert T0 C0, ni-icert T1 C1.
ni-icert (ibetar G T0 T1) {{ IBetaR lp:V lp:C0 lp:C1 }} :-
  ni-gstr G V, ni-icert T0 C0, ni-icert T1 C1.
ni-icert (ibetaf _ G T0 T1) {{ IBetaF lp:V lp:C0 lp:C1 }} :-
  ni-gstr G V, ni-icert T0 C0, ni-icert T1 C1.
ni-icert (ibetas _ G T0 T1) {{ IBetaS lp:V lp:C0 lp:C1 }} :-
  ni-gstr G V, ni-icert T0 C0, ni-icert T1 C1.
ni-icert (iconn G Y SY Ts) {{ IConn lp:V lp:P lp:S lp:L }} :-
  ni-gstr G V, rq-pos Y P, rq-list {{ (pos * gstr)%type }} ni-binding SY S, ni-icerts Ts L.
ni-icert (iconnl G Y SY Ts) {{ IConnL lp:V lp:P lp:S lp:L }} :-
  ni-gstr G V, rq-pos Y P, rq-list {{ (pos * gstr)%type }} ni-binding SY S, ni-icerts Ts L.

pred ni-icerts list icert -> term.
ni-icerts [] {{ IDone }}.
ni-icerts [inth I T|Ts] {{ INth lp:N lp:C lp:L }} :- !,
  rq-nat I N, ni-icert T C, ni-icerts Ts L.
ni-icerts [T|Ts] {{ INext lp:C lp:L }} :- ni-icert T C, ni-icerts Ts L.

% [ni-env As Ps Env]: Env is the Rocq list of the propositions of the
% atoms As (in toicheck's order), Ps the predicate symbols of rq-rf (an
% atom of a propositional goal is a symbol without argument).
pred ni-env list form, list rsym -> term.
ni-env As Syms Env :-
  std.map As (a\ p\ sigma K\ a = pa K [], std.nth K Syms (rsym p 0)) Ps,
  rq-list {{ Prop }} (x\ y\ y = x) Ps Env.

% ------------------------------------------------------- the tactic

% nanoi calls the preprocessor (prep/) here: its slices, each a goal Ty1
% (convertible to Ty: the proof term built for Ty1 is checked against
% Ty), facts Hs (instances of the facts with type parameters, helper
% facts, equations of definitions) and their statements As, tried in
% order (prep-first-slice); also in the guards of the reification (rq-rf,
% rocq-terms.elpi) and, for several types, in ni-fo
% (nanocheck/nanoi-sorts.elpi, nanoi-sorts-rebuild.elpi).
solve (goal Ctx _ Ty _ Args0 as G) GL :-
  rb-stage Args0 Args Sets, std.map Args (a\ h\ a = trm h) Hs0,
  prep-ctx-facts Ctx Hs0 Hs1, prep-problems "nanoi:" Ty Hs1 Slices,
  Sets => prep-first-slice Slices (s\ sigma Ty1 Hs As\
    s = prep-slice Ty1 Hs As, ni-solve Ctx Ty1 Hs As G GL).

% [ni-solve Ctx Ty Hs As G GL]: the goal Ty, the facts Hs of statements As
% (joined into one premise: rb-premises, nanocheck/nanoi-reify.elpi).
pred ni-solve goal-ctx, term, list term, list term, goal -> list sealed-goal.
ni-solve Ctx Ty Hs0 As G GL :-
  rb-premises As Hs0 Ty Form Hs,
  if (rb-find-domain Form _) (ni-fo Ctx Ty As Hs0 Form Hs G GL) (ni-prop Form Hs G GL).

% Propositional goals (no quantifier): the reification of the tactics
% (rq-rf), then icheckp (with the positions of the IBetaS of the
% certificate), no axiom.
pred ni-prop term, list term, goal -> list sealed-goal.
ni-prop Form Hs G GL :-
  rq-rf Form (rsyms [] []) F (rsyms Tab _),
  rb-attempt "nanoi:" F C,
  std.assert! (icert F C T, atoms F [] Ats, reify Ats F R)
    "nanoi: the certificate is not translated",
  std.assert! (ni-form R RF, ni-icert T CT, ni-env Ats Tab Env,
               rq-list {{ pos }} rq-pos {ibetas-positions T} RS) "nanoi: internal error",
  coq.mk-app {{ @nanoi_propp_sound lp:Env lp:RF lp:RS lp:CT _ }} Hs P,
  refine P G GL.

% First-order goals: the proof term rebuilt from the certificate, no axiom
% (nanocheck/nanoi-rebuild.elpi).  [ni-fo Ctx Ty As Hs0 Form Hs G GL]: the
% goal Ty with the facts As (proofs Hs0), Form and Hs as in rb-premises.
pred ni-fo goal-ctx, term, list term, list term, term, list term, goal -> list sealed-goal.
% Several types, or one type without an element in the context: the
% guarded reading in the sum of the types (nanocheck/nanoi-sorts-rebuild.elpi),
% with the equality and typing axioms joined to the facts.
ni-fo Ctx Ty As Hs0 Form _ G GL :- ts-sorted-goal Ctx Form Ds, !,
  ts-nanoi-fo Ctx Ty As Hs0 Ds G GL.
ni-fo Ctx _ _ _ Form Hs G GL :-
  rb-prove Ctx Form 20 P0, coq.mk-app P0 Hs P,
  refine P G GL.

}}.

(* [nanoi] and [nanoi [h1; ..; hn]] (the facts h1 .. hn): the certificate
   of nanoi is checked by [vm_compute]. *)
Ltac nanoi_check := vm_compute; reflexivity.
Tactic Notation "nanoi" := elpi nanoi; nanoi_check.
Tactic Notation "nanoi" "[" ne_constr_list_sep(ls, ";") "]" :=
  elpi nanoi ltac_term_list:(ls); nanoi_check.
(* [nanoi stage "S"]: nanoi with the settings of the stage S of Otten's
   schedule (as nanobench/benchi.elpi), no path limit. *)
Tactic Notation "nanoi" "stage" string(s) := elpi nanoi ltac_string:(s); nanoi_check.

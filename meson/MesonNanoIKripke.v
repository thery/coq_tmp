(* The tactic [nanoi_kripke]: nanoi's search (Otten's nanoCoP-i 2.0 in
   λProlog, nano/nanoi.elpi) on an intuitionistic first-order Rocq goal,
   its certificate checked by reflection with the Kripke checker
   [ficheck] (MesonFICheck.v).

   The goal (with the facts given to the tactic as premises) is reified
   as for the tactic nanoi (nanocheck/nanoi-reify.elpi: one domain [D],
   the type of the quantified variables, an element [d0] of [D] in the
   context; a symbol is a head with its arguments outside [D], applied
   to its arguments in [D]) into a formula [g] of [xform] (MesonPrep.v)
   and tables [F] and [P] of the function and predicate symbols, so that
   the goal is [xholds d0 F P [::] g] up to conversion.  A goal without
   quantifier is read with [D := unit].  nanoi's certificate is
   translated by nano/toficheck.elpi into a certificate of [ficheck] (a
   table of objects: prefix constants, Skolem terms and applications,
   ground terms shared as DAG nodes; the walk of the formula tree), and
   the goal is refined with [nanoik_sound]: [ficheck] accepts the
   certificate for [fixf g] (nanoi's reading of [g]), so [fixf g] is
   forced in every Kripke model with cumulative domains
   ([ficheck_sound]), so it holds in [Prop] (the one-world model,
   [ficheck_holds]), and so does [g].

   What the kernel checks: the conversion of the goal with
   [xholds d0 F P [::] g], [ficheck] (by [vm_compute]), the proofs of
   [nanoik_sound], [ficheck_sound] and [ficheck_holds].  Axiom:
   [classic] (in [ficheck_sound], to decide whether an object needs a
   witness).  Nothing of the Elpi side is trusted: the reification,
   nanoi's search and the translation only propose the certificate.

   The tactic nanoi (MesonNanoI.v) proves the same first-order goals
   without axiom, by rebuilding a proof term from the certificate; this
   one checks the certificate itself, with a size linear in the
   certificate and its table (the values of nanoi's terms can be
   exponential as trees: SYJ018+1).

   Several types: the reading in the sum of the sorts of the tactic nanoi
   (prep/elpi/types.elpi, nanocheck/nanoi-sorts.elpi), [nanoiks_sound].

   [nanoi_kripke stage "S"] runs nanoi with the settings of the stage S
   of Otten's schedule (as nanobench/benchi.elpi) and without the path
   limit 12. *)

From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Meson Require Import MesonFTerm MesonFCheck MesonFICheck MesonPrep MesonXRead.
From Prep Require Export Prep PrepMathcomp.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* nanoi's reading of a formula, as nano/toficheck.elpi reifies it: ⊤ and
   ⊥ are [QTop] and [QBot]. *)
Definition fixf := xread QTop QBot.

(* nanoi's reading has the same meaning. *)
Lemma fixf_holds D d0 F P g e :
  holds d0 F P e (fixf g) <-> @xholds D d0 F P e g.
Proof. by apply: xread_holds => e1 /=. Qed.

(* A certificate that ficheck accepts for nanoi's reading of [g] proves
   [g] in every interpretation (axiom: classic, in ficheck_sound). *)
Theorem nanoik_sound g c : ficheck (fixf g) c ->
  forall (D : Type) (d0 : D) (F : nat -> seq D -> D) (P : nat -> seq D -> Prop),
  xholds d0 F P [::] g.
Proof. by move=> Hc D d0 F P; apply/(fixf_holds d0 F P); exact: (ficheck_holds Hc). Qed.

(* Several types (sorts): a certificate that ficheck accepts for [relm E
   base g] (MesonPrep.v: the guards of the sorts with an element in [E]
   dropped, the symbols reading their arguments through [cast]), [g] well
   sorted, proves the many-sorted meaning of [g] (axiom: classic, in
   ficheck_sound; [relm_agree] has none). *)
Theorem nanoiks_sound base g c (S : nat -> Type) (d0 : {j & S j}) (E : seq {j & S j})
    ps fs fo (Fc : nat -> seq {j & S j} -> {j & S j}) (Pc : nat -> seq {j & S j} -> Prop) :
  wsf E ps fs fo base [::] g && ficheck (fixf (relm E base g)) c ->
  sholds d0 (Fw d0 E fs fo Fc) (guardP d0 base (Pw d0 E ps Pc)) [::] g.
Proof.
case/andP=> Hw Hc; have Ha : agree d0 E [::] [::] [::] by [].
apply/(@relm_agree S d0 E ps fs fo base Fc Pc (guardP_spec d0 base _) [::] [::] [::] g Hw Ha).
exact: (nanoik_sound Hc d0).
Qed.

(* ------------------------------------------------------------------ tactic *)

(* nanoi, the translation toficheck, the reification of the goal and the
   code shared by the tactics, one file built by make (nanoi-core.elpi,
   nanoi.elpi, toficheck.elpi, nanocheck/nanoi-reify.elpi,
   nanocheck/rocq-terms.elpi, nanocheck/rocq-xform.elpi). *)
From Meson.nanocheck Extra Dependency "nanoi_kripke_rocq.elpi" as nanoi_kripke_rocq.

Elpi Tactic nanoi_kripke.
Elpi Accumulate Db prep.hooks.
Elpi Accumulate File nanoi_kripke_rocq.
Elpi Accumulate lp:{{

% ------------------------------------------------------- symbol names

% toficheck numbers the symbols by their names (sym-app): the predicate K
% of the reification (pa K Ts) is "p:K", the function K (fa K Ts) "f:K".
:before "sym-app-constant"
sym-app T H Ts :- not (var T), T = pa K Ts, !, H is "p:" ^ {std.any->string K}.
:before "sym-app-constant"
sym-app T H Ts :- not (var T), unfa T K Ts, !, H is "f:" ^ {std.any->string K}.

% The prefix of the error messages of the reification (rocq-terms.elpi).
rq-who "nanoi_kripke:".

% ------------------------------------------------------- Rocq terms

pred kr-gterm gterm -> term.
kr-gterm gdef {{ GDef }}.
kr-gterm (gobj J) {{ GObj lp:N }} :- rq-nat J N.

pred kr-wref wref -> term.
kr-wref wroot {{ @None nat }}.
kr-wref (wobj J) {{ @Some nat lp:N }} :- rq-nat J N.

pred kr-okey okey -> term.
kr-okey (obj X E W) {{ OSk lp:P lp:L lp:R }} :-
  rq-pos X P, rq-list {{ gterm }} kr-gterm E L, kr-wref W R.
kr-okey (oapp F Gs) {{ OApp lp:N lp:L }} :- rq-nat F N, rq-list {{ gterm }} kr-gterm Gs L.

pred kr-binding binding -> term.
kr-binding (bnd X U W) {{ (lp:P, (lp:G, lp:R)) }} :- rq-pos X P, kr-gterm U G, kr-wref W R.

pred kr-cert ficert -> term.
kr-cert ftrue {{ FITrue }}.
kr-cert (fconn Y SY Ts) {{ FIConn lp:P lp:S lp:L }} :-
  rq-pos Y P, rq-list {{ (pos * (gterm * option nat))%type }} kr-binding SY S, kr-certs Ts L.
kr-cert (falpha D T) {{ FIAlpha lp:B lp:C }} :- rq-bool D B, kr-cert T C.
kr-cert (fbeta V T0 T1) {{ FIBeta lp:R lp:C0 lp:C1 }} :- kr-wref V R, kr-cert T0 C0, kr-cert T1 C1.
kr-cert (fgamma U V T) {{ FIGamma lp:G lp:R lp:C }} :- kr-gterm U G, kr-wref V R, kr-cert T C.
kr-cert (fdelta T) {{ FIDelta lp:C }} :- kr-cert T C.

pred kr-certs list ficert -> term.
kr-certs [] {{ FIDone }}.
kr-certs [T|Ts] {{ FINext lp:C lp:L }} :- kr-cert T C, kr-certs Ts L.

% ------------------------------------------------------- the tactic

% The preprocessor (prep/): its slices, each a goal Ty1 (convertible to
% Ty: the proof term built for Ty1 is checked against Ty), facts Hs
% (instances of the facts with type parameters, helper facts, equations
% of definitions) and their statements As, tried in order
% (prep-first-slice).
solve (goal Ctx _ Ty _ Args0 as G) GL :-
  rb-stage Args0 Args Sets, std.map Args (a\ h\ a = trm h) Hs0,
  prep-ctx-facts Ctx Hs0 Hs1, prep-problems "nanoi_kripke:" Ty Hs1 Slices,
  Sets => prep-first-slice Slices (s\ sigma Ty1 Hs As\
    s = prep-slice Ty1 Hs As, kr-solve Ctx Ty1 Hs As G GL).

% [kr-solve Ctx Ty Hs As G GL]: the goal Ty with the facts Hs of
% statements As (joined into one premise: rb-premises,
% nanocheck/nanoi-reify.elpi): one sort with an element in the context,
% kr-prove, otherwise kr-prove-sorted.
pred kr-solve goal-ctx, term, list term, list term, goal -> list sealed-goal.
kr-solve Ctx Ty Hs0 As G GL :-
  rb-premises As Hs0 Ty Form Hs,
  if (ts-sorted-goal Ctx Form Ds0) (kr-prove-sorted Ctx Ty As Hs0 Ds0 G GL)
                                  (kr-prove Ctx Form Hs G GL).

% [kr-search F Ps Fs OT CT]: nanoi proves F; (OT, CT) its certificate for
% ficheck (the table, the walk), Ps and Fs the names of the predicate and
% function symbols.
pred kr-search form -> list string, list string, term, term.
kr-search F Ps Fs OT CT :-
  rb-attempt "nanoi_kripke:" F C,
  std.assert! (fi-cert F C _ Objs T) "nanoi_kripke: the certificate is not translated",
  collect F [] [] Fs Ps,
  std.assert! (rq-list {{ oent }} kr-okey Objs OT, kr-cert T CT)
    "nanoi_kripke: internal error (kr-cert)".

% [kr-prove Ctx Form Hs G GL]: the goal G (Form, the facts Hs as
% premises) proved over its only type D, with an element of the context
% (a goal without quantifier: D is unit), by nanoik_sound.
pred kr-prove goal-ctx, term, list term, goal -> list sealed-goal.
kr-prove Ctx Form Hs G GL :-
  rb-domain Ctx Form D D0,
  (rq-domain D => rq-rf Form (rsyms [] []) F (rsyms PSyms FSyms)),
  kr-search F Ps Fs OT CT,
  std.assert! (rq-x [] F Ps Fs X) "nanoi_kripke: internal error (rq-x)",
  std.assert! (rq-table D D0 {{ Prop }} {{ fun _ : seq lp:D => True }} PSyms "p:" Ps PT,
    rq-table D D0 D {{ fun _ : seq lp:D => lp:D0 }} FSyms "f:" Fs FT)
    "nanoi_kripke: internal error (rq-table)",
  coq.mk-app {{ @nanoik_sound lp:X (lp:OT, lp:CT) _ lp:D lp:D0 lp:FT lp:PT }} Hs P,
  ts-report F P, refine P G GL.

% ------------------------------------------------------ the preprocessor

% nanoi_kripke calls the preprocessor (prep/) in [solve] (the slices), in
% the guards of the reification (rq-rf, rocq-terms.elpi) and here, through
% nanocheck/nanoi-sorts.elpi (shared with nanoi).

% [kr-prove-sorted Ctx Ty As Hs Ds0 G GL]: the goal Ty with the facts As
% (proofs Hs) over the types Ds0 (several types, or one without an element
% in the context): the guarded reading in the sum of the types
% (nanocheck/nanoi-sorts.elpi, the equality and typing axioms joined to
% the facts), by nanoiks_sound.
pred kr-prove-sorted goal-ctx, term, list term, list term, list term, goal -> list sealed-goal.
kr-prove-sorted Ctx Ty As Hs Ds0 G GL :-
  ts-reify Ctx Ty As Hs Ds0 R, R = ts-reified _ Sm _ D0 M F GF _ _ TAHs _,
  kr-search F Ps Fs OT CT,
  std.length Ps B, rq-nat B NB,
  std.assert! (ts-xrs M B [] GF Ps Fs X, ts-tables R Ps Fs PT FT PS FS FO E)
    "nanoi_kripke: internal error (ts-xrs, ts-tables)",
  coq.mk-app {{ @nanoiks_sound lp:NB lp:X (lp:OT, lp:CT) lp:Sm lp:D0 lp:E lp:PS lp:FS lp:FO lp:FT lp:PT _ }}
    TAHs P,
  ts-report F P, refine P G GL.

}}.

(* [nanoi_kripke] and [nanoi_kripke [h1; ..; hn]] (the facts h1 .. hn):
   the certificate is checked by [vm_compute]. *)
Ltac nanoi_kripke_check := vm_compute; reflexivity.
Tactic Notation "nanoi_kripke" := elpi nanoi_kripke; nanoi_kripke_check.
Tactic Notation "nanoi_kripke" "[" ne_constr_list_sep(ls, ";") "]" :=
  elpi nanoi_kripke ltac_term_list:(ls); nanoi_kripke_check.
(* [nanoi_kripke stage "S"]: nanoi with the settings of the stage S of
   Otten's schedule (as nanobench/benchi.elpi), no path limit. *)
Tactic Notation "nanoi_kripke" "stage" string(s) :=
  elpi nanoi_kripke ltac_string:(s); nanoi_kripke_check.

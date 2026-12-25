(* The tactic [nanoi_kripke]: nanoi's search (Otten's nanoCoP-i 2.0 in
   λProlog, nano/nanoi.elpi) on an intuitionistic first-order Rocq goal,
   its certificate checked by reflection with the Kripke checker
   [ficheck] (MesonFICheck.v).

   The goal (with the facts given to the tactic as premises) is reified
   as for the tactic nanoi (nanocheck/nanoi-reify.elpi: one domain [D],
   the type of the quantified variables, an element [d0] of [D] in the
   context; a symbol is a head with its arguments outside [D], applied
   to its arguments in [D]) into a formula [g] of [xform] (MesonNano.v)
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

   [nanoi_kripke stage "S"] runs nanoi with the settings of the stage S
   of Otten's schedule (as nanobench/benchi.elpi) and without the path
   limit 12. *)

From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Meson Require Import MesonFTerm MesonFCheck MesonFICheck MesonNano.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* nanoi's reading of a formula, as nano/toficheck.elpi reifies it: ¬A is
   A ⇒ ⊥, A ⇔ B is (A ⇒ B) ∧ (B ⇒ A). *)
Fixpoint fixf g :=
  match g with
  | XAtom k ts => QAtom k ts
  | XTop => QTop
  | XBot => QBot
  | XNot a => QImp (fixf a) QBot
  | XAnd a b => QAnd (fixf a) (fixf b)
  | XOr a b => QOr (fixf a) (fixf b)
  | XImp a b => QImp (fixf a) (fixf b)
  | XIff a b => QAnd (QImp (fixf a) (fixf b)) (QImp (fixf b) (fixf a))
  | XAll _ a => QAll (fixf a)
  | XEx _ a => QEx (fixf a)
  end.

(* nanoi's reading has the same meaning. *)
Lemma fixf_holds D d0 F P g e :
  holds d0 F P e (fixf g) <-> @xholds D d0 F P e g.
Proof.
elim: g e => [k ts|||a IH|a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa b IHb|i a IH|i a IH] e /=.
- by [].
- by [].
- by [].
- by rewrite IH.
- by rewrite IHa IHb.
- by rewrite IHa IHb.
- by rewrite IHa IHb.
- by rewrite IHa IHb; split=> [[]|[]]; split.
- by split=> H d; apply/IH.
- by split=> -[d H]; exists d; apply/IH.
Qed.

(* A certificate that ficheck accepts for nanoi's reading of [g] proves
   [g] in every interpretation (axiom: classic, in ficheck_sound). *)
Theorem nanoik_sound g c : ficheck (fixf g) c ->
  forall (D : Type) (d0 : D) (F : nat -> seq D -> D) (P : nat -> seq D -> Prop),
  xholds d0 F P [::] g.
Proof. by move=> Hc D d0 F P; apply/(fixf_holds d0 F P); exact: (ficheck_holds Hc). Qed.

(* ------------------------------------------------------------------ tactic *)

(* nanoi, the translation toficheck and the reification of the goal, one
   file built by make (nanoi-core.elpi, nanoi.elpi, toficheck.elpi,
   nanocheck/nanoi-reify.elpi). *)
From Meson Extra Dependency "nanocheck/nanoi-kripke-rocq.elpi" as nanoi_kripke_rocq.

Elpi Tactic nanoi_kripke.
Elpi Accumulate File nanoi_kripke_rocq.
Elpi Accumulate lp:{{

% ------------------------------------------------------- symbol names

% toficheck numbers the symbols by their names (sym-app): the predicate K
% of the reification (pa K Ts) is "p:K", the function K (fa K Ts) "f:K".
:before "sym-app-constant"
sym-app T H Ts :- not (var T), T = pa K Ts, !, H is "p:" ^ {std.any->string K}.
:before "sym-app-constant"
sym-app T H Ts :- not (var T), unfa T K Ts, !, H is "f:" ^ {std.any->string K}.

% ------------------------------------------------------- Rocq terms

pred kr-nat int -> term.
kr-nat 0 {{ O }} :- !.
kr-nat N {{ S lp:M }} :- N1 is N - 1, kr-nat N1 M.

pred kr-bool bool -> term.
kr-bool ff {{ false }}.
kr-bool tt {{ true }}.

pred kr-list term, (pred A -> term), list A -> term.
kr-list T _ [] {{ @nil lp:T }}.
kr-list T P [X|Xs] {{ @cons lp:T lp:Y lp:Ys }} :- P X Y, kr-list T P Xs Ys.

pred kr-pos list bool -> term.
kr-pos X T :- kr-list {{ bool }} kr-bool X T.

pred kr-gterm gterm -> term.
kr-gterm gdef {{ GDef }}.
kr-gterm (gobj J) {{ GObj lp:N }} :- kr-nat J N.

pred kr-wref wref -> term.
kr-wref wroot {{ @None nat }}.
kr-wref (wobj J) {{ @Some nat lp:N }} :- kr-nat J N.

pred kr-okey okey -> term.
kr-okey (obj X E W) {{ OSk lp:P lp:L lp:R }} :-
  kr-pos X P, kr-list {{ gterm }} kr-gterm E L, kr-wref W R.
kr-okey (oapp F Gs) {{ OApp lp:N lp:L }} :- kr-nat F N, kr-list {{ gterm }} kr-gterm Gs L.

pred kr-binding binding -> term.
kr-binding (bnd X U W) {{ (lp:P, (lp:G, lp:R)) }} :- kr-pos X P, kr-gterm U G, kr-wref W R.

pred kr-cert ficert -> term.
kr-cert ftrue {{ FITrue }}.
kr-cert (fconn Y SY Ts) {{ FIConn lp:P lp:S lp:L }} :-
  kr-pos Y P, kr-list {{ (pos * (gterm * option nat))%type }} kr-binding SY S, kr-certs Ts L.
kr-cert (falpha D T) {{ FIAlpha lp:B lp:C }} :- kr-bool D B, kr-cert T C.
kr-cert (fbeta V T0 T1) {{ FIBeta lp:R lp:C0 lp:C1 }} :- kr-wref V R, kr-cert T0 C0, kr-cert T1 C1.
kr-cert (fgamma U V T) {{ FIGamma lp:G lp:R lp:C }} :- kr-gterm U G, kr-wref V R, kr-cert T C.
kr-cert (fdelta T) {{ FIDelta lp:C }} :- kr-cert T C.

pred kr-certs list ficert -> term.
kr-certs [] {{ FIDone }}.
kr-certs [T|Ts] {{ FINext lp:C lp:L }} :- kr-cert T C, kr-certs Ts L.

% [kr-x C F Ps Fs X]: X the xform of nanoi's formula F (C: the bound
% variables, innermost first), symbols numbered by the name tables Ps, Fs
% of toficheck.
pred kr-x list ind, form, list string, list string -> term.
kr-x _ top _ _ {{ XTop }}.
kr-x _ bot _ _ {{ XBot }}.
kr-x C (neg A) Ps Fs {{ XNot lp:X }} :- kr-x C A Ps Fs X.
kr-x C (and A B) Ps Fs {{ XAnd lp:X lp:Y }} :- kr-x C A Ps Fs X, kr-x C B Ps Fs Y.
kr-x C (or A B) Ps Fs {{ XOr lp:X lp:Y }} :- kr-x C A Ps Fs X, kr-x C B Ps Fs Y.
kr-x C (imp A B) Ps Fs {{ XImp lp:X lp:Y }} :- kr-x C A Ps Fs X, kr-x C B Ps Fs Y.
kr-x C (iff A B) Ps Fs {{ XIff lp:X lp:Y }} :- kr-x C A Ps Fs X, kr-x C B Ps Fs Y.
kr-x C (all B) Ps Fs {{ XAll 0 lp:X }} :- pi x\ kr-x [x|C] (B x) Ps Fs X.
kr-x C (ex B) Ps Fs {{ XEx 0 lp:X }} :- pi x\ kr-x [x|C] (B x) Ps Fs X.
kr-x C (pa K Ts) Ps Fs {{ XAtom lp:N lp:L }} :-
  index-of Ps {calc ("p:" ^ {std.any->string K})} I, kr-nat I N,
  std.map Ts (kr-t C Fs) Us, kr-list {{ term }} (x\y\ y = x) Us L.

pred kr-t list ind, list string, ind -> term.
kr-t C _ X {{ TVar lp:N }} :- name X, !, var-index C X 0 I, kr-nat I N.
kr-t C Fs T {{ TFun lp:N lp:L }} :- unfa T K Ts,
  index-of Fs {calc ("f:" ^ {std.any->string K})} I, kr-nat I N,
  std.map Ts (kr-t C Fs) Us, kr-list {{ term }} (x\y\ y = x) Us L.

% ------------------------------------------------------- interpretation

% [kr-table D D0 Ty Def Syms Pre Names Tab]: Tab the table of the symbols
% Names, as [fun k => nth Def [:: ..] k] (functions of [seq D] to Ty): the
% name Pre^K is the element K of Syms, applied to the elements of the
% list; Def for the other indices (the constant of the variables left
% free by the search, after the function symbols).
pred kr-table term, term, term, term, list rsym, string, list string -> term.
kr-table D D0 Ty Def Syms Pre Names {{ fun k : nat => nth lp:Def lp:L k }} :-
  std.map Names (kr-sym D D0 Syms Pre) Es, kr-list {{ seq lp:D -> lp:Ty }} (x\y\ y = x) Es L.

pred kr-sym term, term, list rsym, string, string -> term.
kr-sym D D0 Syms Pre Name (fun `ds` {{ seq lp:D }} B) :-
  P is size Pre, size Name > P, Pre is substring Name 0 P, !,
  K is string_to_int (substring Name P (size Name - P)),
  std.nth K Syms (rsym Hd N),
  pi ds\ kr-args D0 ds N 0 (As ds), coq.mk-app Hd (As ds) (B ds).

pred kr-args term, term, int, int -> list term.
kr-args _ _ N N [] :- !.
kr-args D0 Ds N I [{{ nth lp:D0 lp:Ds lp:J }}|As] :-
  kr-nat I J, I1 is I + 1, kr-args D0 Ds N I1 As.

pred kr-premises list term, term -> term.
kr-premises [] G G.
kr-premises [A|As] G (prod `_` A (_\ R)) :- kr-premises As G R.

% ------------------------------------------------------- the tactic

solve (goal Ctx _ Ty _ Args0 as G) GL :-
  (Args0 = [str Stage|Args], !,
   std.assert! (rb-schedule Stage Set) "nanoi_kripke: unknown stage", Sets = [rb-set Set]
  ; Args = Args0, Sets = []),
  Sets => kr-solve Ctx Ty Args G GL.

% [kr-solve Ctx Ty Args G GL]: the goal Ty, the facts Args.
pred kr-solve goal-ctx, term, list argument, goal -> list sealed-goal.
kr-solve Ctx Ty Args G GL :-
  std.map Args (a\ h\ a = trm h) Hs,
  std.map Hs (h\ a\ coq.typecheck h a ok) As,
  kr-premises As Ty Form,
  (rb-find-domain Form D, !, rb-element Ctx D D0 ; D = {{ unit }}, D0 = {{ tt }}),
  (rb-domain D => rb-rf Form (rsyms [] []) F (rsyms PSyms FSyms)),
  std.assert! (rb-search F C) "nanoi_kripke: no proof found",
  std.assert! (fi-cert F C _ Objs T) "nanoi_kripke: the certificate is not translated",
  collect F [] [] Fs Ps,
  std.assert! (kr-x [] F Ps Fs X, kr-list {{ oent }} kr-okey Objs OT, kr-cert T CT)
    "nanoi_kripke: internal error (kr-x, kr-cert)",
  std.assert! (kr-table D D0 {{ Prop }} {{ fun _ : seq lp:D => True }} PSyms "p:" Ps PT,
    kr-table D D0 D {{ fun _ : seq lp:D => lp:D0 }} FSyms "f:" Fs FT)
    "nanoi_kripke: internal error (kr-table)",
  coq.mk-app {{ @nanoik_sound lp:X (lp:OT, lp:CT) _ lp:D lp:D0 lp:FT lp:PT }} Hs P,
  refine P G GL.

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

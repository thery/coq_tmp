(* The tactic [nano]: nano's search (Otten's nanoCoP 2.0 in λProlog,
   branch meson-nanofaith) on a first-order Rocq goal, its certificate
   checked by Rocq with [fcheck] (MesonFCheck.v).  Step 3 of FO-CHECK.md.

   The goal (with the facts given to the tactic as premises) is reified
   into a formula [g] of [xform] (the connectives of Rocq: also ¬, ⇔, ⊤,
   ⊥) and an interpretation: a domain [D] (the type of the quantified
   variables), an element [d0] (a variable of type [D] of the context),
   tables [F] and [P] of the function and predicate symbols.  The goal is
   [xholds d0 F P [::] g] up to conversion.  [nanof] reads [g] as nano
   reads its input (¬A is A ⇒ ⊥, A ⇔ B is (A ⇒ B) ∧ (B ⇒ A), ⊤ and ⊥ are
   formulas over two atoms [kt], [kf]); [nanof_sound] gives [g] from a
   certificate that [fcheck] accepts for [nanof kt kf g].

   What the kernel checks: the conversion of the goal with
   [xholds d0 F P [::] g], [fcheck] (by [vm_compute]), the proofs of
   [nanof_sound] and [fcheck_sound].  Axiom: [classic] (in
   [fcheck_sound]).  Nothing of the Elpi side is trusted: the reification,
   nano's search and the translation of its certificate only propose the
   proof term. *)

From elpi Require Import elpi.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Meson Require Import MesonFTerm MesonFCheck.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* First-order formulas with the connectives of the goals. *)
Inductive xform :=
| XAtom of nat & seq term
| XTop
| XBot
| XNot of xform
| XAnd of xform & xform
| XOr of xform & xform
| XImp of xform & xform
| XIff of xform & xform
| XAll of xform
| XEx of xform.

Section XHolds.

Variables (D : Type) (d0 : D) (F : nat -> seq D -> D) (P : nat -> seq D -> Prop).

(* The meaning of a formula, the variable [i] being the element [i] of [e]. *)
Fixpoint xholds (e : seq D) g : Prop :=
  match g with
  | XAtom k ts => P k (map (teval d0 F e) ts)
  | XTop => True
  | XBot => False
  | XNot a => ~ xholds e a
  | XAnd a b => xholds e a /\ xholds e b
  | XOr a b => xholds e a \/ xholds e b
  | XImp a b => xholds e a -> xholds e b
  | XIff a b => xholds e a <-> xholds e b
  | XAll a => forall d, xholds (d :: e) a
  | XEx a => exists d, xholds (d :: e) a
  end.

End XHolds.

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
  | XAll a => QAll (nanof kt kf a)
  | XEx a => QEx (nanof kt kf a)
  end.

(* nano's reading has the same meaning, whatever [kt] and [kf]. *)
Lemma nanof_holds D d0 F P kt kf g e :
  holds d0 F P e (nanof kt kf g) <-> @xholds D d0 F P e g.
Proof.
elim: g e => [k ts|||a IH|a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa b IHb|a IH|a IH] e /=.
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

(* ------------------------------------------------------------------ tactic *)

(* nano and the translation, one file built by make from nano's sources
   (nano-core.elpi, nano.elpi) and nanocheck/tofcheck.elpi. *)
From Meson Extra Dependency "nanocheck/nano-rocq.elpi" as nano_rocq.

Elpi Tactic nano.
Elpi Accumulate File nano_rocq.
Elpi Accumulate lp:{{

% ----------------------------------------------------------- reification

% A symbol: a Rocq term (a head with the arguments that are not in the
% domain) and its number of arguments in the domain.
data sym.
symb sym : term -> int -> sym.

% The symbol tables, by number: predicates, functions.
data syms.
symb syms : list sym -> list sym -> syms.

% The domain (the type of the quantified variables).
pred domain -> term.

% [bnd X Y]: the Rocq variable X is the nano variable Y.
pred bnd -> term, ind.

pred is-prop term.
is-prop A :- coq.typecheck A (sort prop) ok.

% [find-domain A T]: T is the type of a quantified variable of A.
pred find-domain term -> term.
find-domain {{ ~ lp:A }} T :- !, find-domain A T.
find-domain {{ lp:A /\ lp:B }} T :- !, (find-domain A T ; find-domain B T).
find-domain {{ lp:A \/ lp:B }} T :- !, (find-domain A T ; find-domain B T).
find-domain {{ lp:A <-> lp:B }} T :- !, (find-domain A T ; find-domain B T).
find-domain {{ @ex lp:T _ }} T :- !.
find-domain (prod N A B) T :- is-prop A, !,
  (find-domain A T ; @pi-decl N A x\ find-domain (B x) T).
find-domain (prod _ T _) T.

% [rf A S0 F S]: F is the nano formula of the Rocq formula A, S0 and S
% the symbol tables before and after.
pred rf term, syms -> form, syms.
rf {{ True }} S top S :- !.
rf {{ False }} S bot S :- !.
rf {{ ~ lp:A }} S0 (neg F) S :- !, rf A S0 F S.
rf {{ lp:A /\ lp:B }} S0 (and FA FB) S :- !, rf A S0 FA S1, rf B S1 FB S.
rf {{ lp:A \/ lp:B }} S0 (or FA FB) S :- !, rf A S0 FA S1, rf B S1 FB S.
rf {{ lp:A <-> lp:B }} S0 (iff FA FB) S :- !, rf A S0 FA S1, rf B S1 FB S.
rf {{ @ex lp:T lp:P }} S0 (ex F) S :- !, in-domain T,
  (P = fun _ _ B, ! ; B = x\ app [P, x]),
  @pi-decl `x` T x\ pi y\ bnd x y ==> rf (B x) S0 (F y) S.
rf (prod N A (_\ B)) S0 (imp FA FB) S :- is-prop A, !, rf A S0 FA S1, rf B S1 FB S.
rf (prod N T B) S0 (all F) S :- !, in-domain T,
  @pi-decl N T x\ pi y\ bnd x y ==> rf (B x) S0 (F y) S.
rf A (syms Ps0 Fs0) (pa K Ts) (syms Ps Fs) :-
  sym-of A Hd As, !, std.length As N, add-sym (sym Hd N) Ps0 K Ps,
  rts As Fs0 Ts Fs.
rf A _ _ _ :- coq.error "nano: not a first-order formula:" {coq.term->string A}.

pred in-domain term.
in-domain T :- domain D, coq.unify-eq T D ok, !.
in-domain T :- coq.error "nano: a quantifier over" {coq.term->string T} "(one domain only)".

% [sym-of A Hd As]: A is Hd applied to As: As the arguments of A in the
% domain, Hd the function of them that gives A (the other arguments and
% the head of A must not have bound variables).
pred sym-of term -> term, list term.
sym-of (app [H|Args]) Hd As :- no-bound H, !, abstract H [] Args Hd As.
sym-of A A [] :- no-bound A.

% [abstract H Done Args Hd As]: Hd is the function of the arguments in the
% domain of [H Done Args] (Done reversed).
pred abstract term, list term, list term -> term, list term.
abstract H Done [] Hd [] :- std.rev Done L, coq.mk-app H L Hd.
abstract H Done [A|Args] (fun `x` D F) [A|As] :- domain D, coq.typecheck A D ok, !,
  @pi-decl `x` D x\ abstract H [x|Done] Args (F x) As.
abstract H Done [A|Args] Hd As :- no-bound A, abstract H [A|Done] Args Hd As.

pred no-bound term.
no-bound A :- not (bnd X _, occurs X A).

% [add-sym S L K L1]: S is the element K of L1, L extended if needed.
pred add-sym sym, list sym -> int, list sym.
add-sym S L K L :- index-of L S 0 K, !.
add-sym S L K L1 :- std.length L K, std.append L [S] L1.

pred index-of list A, A, int -> int.
index-of [X|_] X N N :- !.
index-of [_|L] X N K :- N1 is N + 1, index-of L X N1 K.

pred rts list term, list sym -> list ind, list sym.
rts [] F [] F.
rts [A|As] F0 [T|Ts] F :- rt A F0 T F1, rts As F1 Ts F.

% [rt A Fs0 T Fs]: T is the nano term of the Rocq term A.
pred rt term, list sym -> ind, list sym.
rt X F Y F :- bnd X Y, !.
rt A F0 (fa K Ts) F :- sym-of A Hd As, !, std.length As N,
  add-sym (sym Hd N) F0 K F1, rts As F1 Ts F.
rt A _ _ _ :- coq.error "nano: not a first-order term:" {coq.term->string A}.

% ------------------------------------------------------- Rocq terms

pred nat int -> term.
nat 0 {{ O }} :- !.
nat N {{ S lp:M }} :- N1 is N - 1, nat N1 M.

pred rbool bool -> term.
rbool ff {{ false }}.
rbool tt {{ true }}.

pred rlist term, (pred A -> term), list A -> term.
rlist T _ [] {{ @nil lp:T }}.
rlist T P [X|Xs] {{ @cons lp:T lp:Y lp:Ys }} :- P X Y, rlist T P Xs Ys.

pred rpos list bool -> term.
rpos X T :- rlist {{ bool }} rbool X T.

pred rrterm rterm -> term.
rrterm (tvar I) {{ TVar lp:N }} :- nat I N.
rrterm (tfun F Ts) {{ TFun lp:N lp:L }} :- nat F N, rlist {{ term }} rrterm Ts L.
rrterm (tsk Q Ts) {{ TSk lp:P lp:L }} :- rpos Q P, rlist {{ term }} rrterm Ts L.

pred rbinding pair (list bool) rterm -> term.
rbinding (pr Q T) {{ (lp:P, lp:U) }} :- rpos Q P, rrterm T U.

pred rcert fcert -> term.
rcert ftrue {{ FTrue }}.
rcert (fconn Y SY Ts) {{ FConn lp:P lp:S lp:L }} :-
  rpos Y P, rlist {{ (pos * term)%type }} rbinding SY S, rcerts Ts L.
rcert (falpha D T) {{ FAlpha lp:B lp:C }} :- rbool D B, rcert T C.
rcert (fbeta T0 T1) {{ FBeta lp:C0 lp:C1 }} :- rcert T0 C0, rcert T1 C1.
rcert (fbetaone D T) {{ FBetaOne lp:B lp:C }} :- rbool D B, rcert T C.
rcert (fgamma G T) {{ FGamma lp:U lp:C }} :- rrterm G U, rcert T C.
rcert (fdelta T) {{ FDelta lp:C }} :- rcert T C.
rcert (flem I J Z) {{ FLem lp:NI lp:NJ lp:P }} :- nat I NI, nat J NJ, rpos Z P.

pred rcerts list fcert -> term.
rcerts [] {{ FDone }}.
rcerts [T|Ts] {{ FNext lp:C lp:L }} :- rcert T C, rcerts Ts L.

% [xr C F Ps Fs X]: X the xform of the nano formula F (C: the bound
% variables, innermost first), symbols numbered by the tables Ps, Fs of
% the translation.
pred xr list ind, form, list string, list string -> term.
xr _ top _ _ {{ XTop }}.
xr _ bot _ _ {{ XBot }}.
xr C (neg A) Ps Fs {{ XNot lp:X }} :- xr C A Ps Fs X.
xr C (and A B) Ps Fs {{ XAnd lp:X lp:Y }} :- xr C A Ps Fs X, xr C B Ps Fs Y.
xr C (or A B) Ps Fs {{ XOr lp:X lp:Y }} :- xr C A Ps Fs X, xr C B Ps Fs Y.
xr C (imp A B) Ps Fs {{ XImp lp:X lp:Y }} :- xr C A Ps Fs X, xr C B Ps Fs Y.
xr C (iff A B) Ps Fs {{ XIff lp:X lp:Y }} :- xr C A Ps Fs X, xr C B Ps Fs Y.
xr C (all B) Ps Fs {{ XAll lp:X }} :- pi x\ xr [x|C] (B x) Ps Fs X.
xr C (ex B) Ps Fs {{ XEx lp:X }} :- pi x\ xr [x|C] (B x) Ps Fs X.
xr C (pa K Ts) Ps Fs {{ XAtom lp:N lp:L }} :-
  index-of Ps {pname K} 0 I, nat I N, std.map Ts (xt C Fs) Us, rlist {{ term }} (x\y\ y = x) Us L.

pred xt list ind, list string, ind -> term.
xt C _ X {{ TVar lp:N }} :- name X, !, index-of C X 0 I, nat I N.
xt C Fs (fa K Ts) {{ TFun lp:N lp:L }} :-
  index-of Fs {fname K} 0 I, nat I N, std.map Ts (xt C Fs) Us, rlist {{ term }} (x\y\ y = x) Us L.

% ------------------------------------------------------- interpretation

% [rtable D D0 Ty Def Syms Pre Names Tab]: Tab the table of the symbols
% Names, as [fun k => nth Def [:: ..] k] (functions of [seq D] to Ty): the
% name Pre^K is the element K of Syms, applied to the elements of the
% list; the other names (nano's true___, false___, the default term) give
% Def.
pred rtable term, term, term, term, list sym, string, list string -> term.
rtable D D0 Ty Def Syms Pre Names {{ fun k : nat => nth lp:Def lp:L k }} :-
  std.map Names (rsym D D0 Def Syms Pre) Es, rlist {{ seq lp:D -> lp:Ty }} (x\y\ y = x) Es L.

pred rsym term, term, term, list sym, string, string -> term.
rsym D D0 _ Syms Pre Name (fun `ds` {{ seq lp:D }} B) :-
  sym-named Syms Pre Name 0 (sym Hd N), !,
  pi ds\ sargs D0 ds N 0 (As ds), coq.mk-app Hd (As ds) (B ds).
rsym _ _ Def _ _ _ Def.

pred sym-named list sym, string, string, int -> sym.
sym-named [S|_] Pre Name K S :- Name is Pre ^ {std.any->string K}, !.
sym-named [_|L] Pre Name K S :- K1 is K + 1, sym-named L Pre Name K1 S.

pred sargs term, term, int, int -> list term.
sargs _ _ N N [] :- !.
sargs D0 Ds N I [{{ nth lp:D0 lp:Ds lp:J }}|As] :-
  nat I J, I1 is I + 1, sargs D0 Ds N I1 As.

pred kindex list string, string -> term.
kindex Ps S K :- index-of Ps S 0 I, !, nat I K.
kindex _ _ {{ O }}.

% [element Ctx D X]: X is a variable of type D of the context (or of the
% section).
pred element goal-ctx, term -> term.
element _ {{ unit }} {{ tt }} :- !.
element Ctx D X :- std.mem Ctx (decl X _ T), coq.unify-eq T D ok, !.
element _ D (global (const C)) :- coq.env.section-variables Vs, std.mem Vs C,
  coq.env.typeof (const C) T, coq.unify-eq T D ok, !.
element _ D _ :- coq.error "nano: no element of" {coq.term->string D} "in the context".

pred premises list term, term -> term.
premises [] G G.
premises [A|As] G (prod `_` A (_\ R)) :- premises As G R.

% ------------------------------------------------------- the tactic

solve (goal Ctx _ Ty _ Args as G) GL :-
  std.map Args (a\ h\ a = trm h) Hs,
  std.map Hs (h\ a\ coq.typecheck h a ok) As,
  premises As Ty Form,
  (find-domain Form D, ! ; D = {{ unit }}),
  element Ctx D D0,
  (domain D => rf Form (syms [] []) F (syms PSyms FSyms)),
  std.assert! (nano F C) "nano: no proof found",
  std.assert! (fcert-syms F C _ O T Fs Ps) "nano: the certificate is not translated",
  std.assert! (xr [] F Ps Fs X, rlist {{ pos }} rpos O OT, rcert T CT) "nano: internal error (xr, rcert)",
  kindex Ps "true___" KT, kindex Ps "false___" KF,
  std.assert! (rtable D D0 {{ Prop }} {{ fun _ : seq lp:D => True }} PSyms "p:" Ps PT,
    rtable D D0 D {{ fun _ : seq lp:D => lp:D0 }} FSyms "f:" Fs FT) "nano: internal error (rtable)",
  coq.mk-app {{ @nanof_sound lp:KT lp:KF lp:X lp:OT lp:CT _ lp:D lp:D0 lp:FT lp:PT }} Hs P,
  refine P G GL.

}}.

(* [nano] and [nano [h1; ..; hn]] (the facts h1 .. hn): the certificate
   of nano is checked by [vm_compute]. *)
Ltac nano_check := vm_compute; reflexivity.
Tactic Notation "nano" := elpi nano; nano_check.
Tactic Notation "nano" "[" ne_constr_list_sep(ls, ";") "]" :=
  elpi nano ltac_term_list:(ls); nano_check.

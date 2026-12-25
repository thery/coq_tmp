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

   Several types (sorts) [S i]: the domain is [{i & S i}], each
   quantifier over [S i] guarded by the predicate "of sort i" ([relf]);
   [nanos_sound] gives the many-sorted meaning [sholds] of [g] from a
   certificate for its relativisation; the typing axioms of the function
   symbols are premises, proved by [erefl].  The same reading is used
   when no element of the only type is known (the sort [unit] is added).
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* First-order formulas with the connectives of the goals; a quantifier
   carries the number of the type of its variable (its sort), which only
   the many-sorted reading [sholds] uses. *)
Inductive xform :=
| XAtom of nat & seq term
| XTop
| XBot
| XNot of xform
| XAnd of xform & xform
| XOr of xform & xform
| XImp of xform & xform
| XIff of xform & xform
| XAll of nat & xform
| XEx of nat & xform.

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
  | XAll _ a => forall d, xholds (d :: e) a
  | XEx _ a => exists d, xholds (d :: e) a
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

(* --------------------------------------------------------- several types *)

(* Goals over several types (sorts) are read in one domain, the sum
   [{i & S i}] of the sorts [S i], where each quantifier is relativised to
   its sort by a guard: the predicate [base + i], "of sort i". *)
Fixpoint relf base g :=
  match g with
  | XAtom k ts => XAtom k ts
  | XTop => XTop
  | XBot => XBot
  | XNot a => XNot (relf base a)
  | XAnd a b => XAnd (relf base a) (relf base b)
  | XOr a b => XOr (relf base a) (relf base b)
  | XImp a b => XImp (relf base a) (relf base b)
  | XIff a b => XIff (relf base a) (relf base b)
  | XAll i a => XAll 0 (XImp (XAtom (base + i) [:: TVar 0]) (relf base a))
  | XEx i a => XEx 0 (XAnd (XAtom (base + i) [:: TVar 0]) (relf base a))
  end.

(* [nat_eq i j]: a proof of [i = j] if they are equal; on numerals it
   computes to [erefl]. *)
Fixpoint nat_eq (i j : nat) : option (i = j) :=
  match i as i0, j as j0 return option (i0 = j0) with
  | 0, 0 => Some erefl
  | i1.+1, j1.+1 => if nat_eq i1 j1 is Some e then Some (f_equal succn e) else None
  | _, _ => None
  end.

Section Sorted.

Variable S : nat -> Type.

(* [sbind i d k z] is [k x] if [d] is the element [x] of the sort [i],
   [z] otherwise: the tables of the symbols read their arguments with it. *)
Definition sbind (R : Type) i (d : {j & S j}) (k : S i -> R) (z : R) : R :=
  let: existT j x := d in if nat_eq j i is Some e then k (eq_rect j S x i e) else z.

Variables (d0 : {j & S j}) (F : nat -> seq {j & S j} -> {j & S j}).

(* The predicate table with the guards: [base + i] is "of sort i". *)
Definition guardP base (P0 : nat -> seq {j & S j} -> Prop) k ds :=
  if base <= k then projT1 (nth d0 ds 0) = k - base else P0 k ds.

(* The guard [base + i] holds of the elements of the sort [i]. *)
Lemma guardP_spec base P0 i d : guardP base P0 (base + i) [:: d] <-> projT1 d = i.
Proof. by rewrite /guardP leq_addr addKn. Qed.

Variable P : nat -> seq {j & S j} -> Prop.

(* The many-sorted meaning of a formula: [XAll i] ranges over [S i]. *)
Fixpoint sholds (e : seq {j & S j}) g : Prop :=
  match g with
  | XAtom k ts => P k (map (teval d0 F e) ts)
  | XTop => True
  | XBot => False
  | XNot a => ~ sholds e a
  | XAnd a b => sholds e a /\ sholds e b
  | XOr a b => sholds e a \/ sholds e b
  | XImp a b => sholds e a -> sholds e b
  | XIff a b => sholds e a <-> sholds e b
  | XAll i a => forall x : S i, sholds (existT S i x :: e) a
  | XEx i a => exists x : S i, sholds (existT S i x :: e) a
  end.

(* When the predicate [base + i] is "of sort i", the many-sorted meaning
   of [g] is the one-sorted meaning of its relativisation. *)
Lemma relf_holds base (HP : forall i d, P (base + i) [:: d] <-> projT1 d = i) e g :
  sholds e g <-> xholds d0 F P e (relf base g).
Proof.
elim: g e => [k ts|||a IH|a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa b IHb|i a IH|i a IH] e /=.
- by [].
- by [].
- by [].
- by rewrite IH.
- by rewrite IHa IHb.
- by rewrite IHa IHb.
- by rewrite IHa IHb.
- by rewrite IHa IHb.
- split=> [H [j x] /HP /= Eji|H x]; last by apply/IH; apply: H; exact/HP.
  by subst j; apply/IH; exact: H.
- split=> [[x Hx]|[[j x] [/HP /= Eji Hx]]].
    by exists (existT S i x); split; [exact/HP | exact/IH].
  by subst j; exists x; exact/IH.
Qed.

End Sorted.

(* A certificate that fcheck accepts for nano's reading of the
   relativisation of [g] proves [g] in every many-sorted interpretation. *)
Theorem nanos_sound kt kf base g o c : fcheck (nanof kt kf (relf base g)) o c ->
  forall (S : nat -> Type) (d0 : {j & S j}) (F : nat -> seq {j & S j} -> {j & S j})
    (P0 : nat -> seq {j & S j} -> Prop),
  sholds d0 F (guardP d0 base P0) [::] g.
Proof.
move=> Hc S d0 F P0; apply/(relf_holds d0 F (guardP_spec d0 base P0)).
exact: (nanof_sound Hc d0 F).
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

pred is-prop term.
is-prop A :- coq.typecheck A (sort prop) ok.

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
  (@pi-decl `x` T x\ pi y\ rq-bnd x y ==> rf (B x) S0 (F y) S), guard-ex T F G.
rf (prod N A (_\ B)) S0 (imp FA FB) S :- is-prop A, !, rf A S0 FA S1, rf B S1 FB S.
rf (prod N T B) S0 (all G) S :- !, in-domain T,
  (@pi-decl N T x\ pi y\ rq-bnd x y ==> rf (B x) S0 (F y) S), guard-all T F G.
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
element _ D _ X :- constant-constructor D X.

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
  beta Hd Args L, (pi z\ sigma As\ replace-nth J z Args As, beta Hd As (Lz z)),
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

% [beta H As R]: R is H applied to As, beta-reduced.
pred beta term, list term -> term.
beta (fun _ _ F) [A|As] R :- !, beta (F A) As R.
beta T [] T :- !.
beta T As R :- coq.mk-app T As R.

pred replace-nth int, term, list term -> list term.
replace-nth 0 Z [_|Xs] [Z|Xs] :- !.
replace-nth J Z [X|Xs] [X|Ys] :- J1 is J - 1, replace-nth J1 Z Xs Ys.

% ---------------------------------------------------------- several types

% [domains-of A Ds0 Ds]: Ds is Ds0 with the types of the quantified
% variables and of the equalities of A (the sorts), in order of
% appearance, and the types of the arguments of its atoms that have a
% bound variable and are not one ([[:: s]], [mem s] for a bound s: an
% instance of a polymorphic fact, prep/mono.elpi, may have them).
pred domains-of term, list term -> list term.
domains-of A L0 L :- domains-in [] A L0 L.

% [domains-in Bs A Ds0 Ds]: the same, Bs the variables bound in A.
pred domains-in list term, term, list term -> list term.
domains-in Bs {{ @eq lp:T lp:X lp:Y }} L0 L :- !, add-domain T L0 L1, arg-domains Bs [X, Y] L1 L.
domains-in Bs {{ ~ lp:A }} L0 L :- !, domains-in Bs A L0 L.
domains-in Bs {{ lp:A /\ lp:B }} L0 L :- !, domains-in Bs A L0 L1, domains-in Bs B L1 L.
domains-in Bs {{ lp:A \/ lp:B }} L0 L :- !, domains-in Bs A L0 L1, domains-in Bs B L1 L.
domains-in Bs {{ lp:A <-> lp:B }} L0 L :- !, domains-in Bs A L0 L1, domains-in Bs B L1 L.
domains-in Bs {{ @ex lp:T lp:P }} L0 L :- !, add-domain T L0 L1,
  (P = fun N _ B, ! ; N = `x`, B = x\ app [P, x]),
  @pi-decl N T x\ domains-in [x|Bs] (B x) L1 L.
domains-in Bs (prod N A B) L0 L :- (is-prop A ; sort? A), !,
  domains-in Bs A L0 L1, @pi-decl N A x\ domains-in Bs (B x) L1 L.
domains-in Bs (prod N T B) L0 L :- !, add-domain T L0 L1,
  @pi-decl N T x\ domains-in [x|Bs] (B x) L1 L.
domains-in Bs (app [_|As]) L0 L :- !, arg-domains Bs As L0 L.
domains-in _ _ L L.

% [arg-domains Bs As Ds0 Ds]: Ds0 with the types of the arguments As (and
% of their arguments) that have a variable of Bs and are not one.
pred arg-domains list term, list term, list term -> list term.
arg-domains Bs As L0 L :- std.fold As L0 (arg-domain Bs) L.

pred arg-domain list term, term, list term -> list term.
arg-domain Bs A L L :- not (std.exists Bs (b\ occurs b A)), !.
arg-domain Bs (app [_|As] as A) L0 L :- coq.typecheck A T ok,
  not (is-prop T ; coq.reduction.lazy.whd T (prod _ _ _)),
  not (std.exists Bs (b\ occurs b T)), !,
  add-domain T L0 L1, arg-domains Bs As L1 L.
arg-domain _ _ L L.

pred add-domain term, list term -> list term.
add-domain T L L :- sort? T, !.
add-domain T L L :- std.exists L (d\ coq.unify-eq T d ok), !.
add-domain T L L1 :- std.append L [T] L1.

% [sort-idx Ds T I]: T is the sort I of Ds.
pred sort-idx list term, term -> int.
sort-idx Ds T I :- index-of-by Ds T 0 I.

pred index-of-by list term, term, int -> int.
index-of-by [D|_] T N N :- coq.unify-eq T D ok, !.
index-of-by [_|L] T N K :- N1 is N + 1, index-of-by L T N1 K.

% With several sorts ([sorts Ds] assumed), the reification of a
% quantifier over the sort I adds the guard [pa I [x]] (I: the number of
% the guard predicate, the first predicates of the table): [forall x : T,
% A] is [all x\ imp (pa I [x]) A], [exists x : T, A] is [ex x\ and (pa I
% [x]) A].
pred sorts -> list term.

pred guard-all term, (ind -> form) -> (ind -> form).
guard-all T F (x\ imp (pa I [x]) (F x)) :- sorts Ds, !, sort-idx Ds T I.
guard-all _ F F.

pred guard-ex term, (ind -> form) -> (ind -> form).
guard-ex T F (x\ and (pa I [x]) (F x)) :- sorts Ds, !, sort-idx Ds T I.
guard-ex _ F F.

% [typing-axiom Ds K S A P]: A (nano's formula) and P (its Rocq proof) of
% the typing axiom of the function symbol S, number K: [forall x1 : S
% s1, .., forall xn : S sn, guard o (f x1 .. xn)], o the sort of its
% value; Sm the Rocq table of the sorts.
pred typing-axiom list term, term, int, rsym -> pair form term.
typing-axiom Ds Sm K (rsym Hd N) (pr A P) :-
  hd-types Hd N Tys, std.map Tys (sort-idx Ds) Ss,
  coq.typecheck Hd Ty ok, out-type Ty N R, sort-idx Ds R O,
  typing-form Ss [] K O A, rq-nat O NO, typing-proof Sm Ss {{ @Logic.eq_refl nat lp:NO }} P.

pred out-type term, int -> term.
out-type R 0 R :- !.
out-type Ty N R :- coq.reduction.lazy.whd Ty (prod _ _ F), N1 is N - 1,
  pi x\ out-type (F x) N1 R.

pred typing-form list int, list ind, int, int -> form.
typing-form [] Xs K O (pa O [fa K Args]) :- std.rev Xs Args.
typing-form [S|Ss] Xs K O (all x\ imp (pa S [x]) (F x)) :-
  pi x\ typing-form Ss [x|Xs] K O (F x).

pred typing-proof term, list int, term -> term.
typing-proof _ [] P P.
typing-proof Sm [S|Ss] P (fun `x` (app [Sm, NS]) _\ Q) :- rq-nat S NS, typing-proof Sm Ss P Q.

pred imps list form, form -> form.
imps [] F F.
imps [A|As] F (imp A G) :- imps As F G.

% [xrs M B C F Ps Fs X]: X the many-sorted xform of the nano formula F
% (as [rq-x]): the guards (the predicates below M) of the quantifiers give
% the sorts, the other guards are the predicates [B + I].
pred xrs int, int, list ind, form, list string, list string -> term.
xrs M B C (all (x\ imp (pa I [x]) (A x))) Ps Fs {{ XAll lp:NI lp:X }} :- I < M, !,
  rq-nat I NI, pi x\ xrs M B [x|C] (A x) Ps Fs X.
xrs M B C (ex (x\ and (pa I [x]) (A x))) Ps Fs {{ XEx lp:NI lp:X }} :- I < M, !,
  rq-nat I NI, pi x\ xrs M B [x|C] (A x) Ps Fs X.
xrs M B C (pa I Ts) _ Fs {{ XAtom lp:N lp:L }} :- I < M, !,
  K is B + I, rq-nat K N, std.map Ts (rq-t C Fs) Us, rq-list {{ term }} (x\y\ y = x) Us L.
xrs M B C (neg A) Ps Fs {{ XNot lp:X }} :- !, xrs M B C A Ps Fs X.
xrs M B C (and A1 A2) Ps Fs {{ XAnd lp:X lp:Y }} :- !, xrs M B C A1 Ps Fs X, xrs M B C A2 Ps Fs Y.
xrs M B C (or A1 A2) Ps Fs {{ XOr lp:X lp:Y }} :- !, xrs M B C A1 Ps Fs X, xrs M B C A2 Ps Fs Y.
xrs M B C (imp A1 A2) Ps Fs {{ XImp lp:X lp:Y }} :- !, xrs M B C A1 Ps Fs X, xrs M B C A2 Ps Fs Y.
xrs M B C (iff A1 A2) Ps Fs {{ XIff lp:X lp:Y }} :- !, xrs M B C A1 Ps Fs X, xrs M B C A2 Ps Fs Y.
xrs _ _ C A Ps Fs X :- rq-x C A Ps Fs X.

% [rtable-s Sm D D0 Ty Def Syms G Pre Names Tab]: the table of the symbols
% Names for several sorts (as [rq-table]): a symbol reads its arguments in
% their sorts with [sbind], Def if one is not; the guards (the first G
% symbols) and the other names give Def.
pred rtable-s term, list term, term, term, term, term, list rsym, int, string, list string -> term.
rtable-s Sm Ds D D0 Ty Def Syms G Pre Names {{ fun k : nat => nth lp:Def lp:L k }} :-
  std.map Names (rsym-s Sm Ds D D0 Ty Def Syms G Pre) Es,
  rq-list {{ seq lp:D -> lp:Ty }} (x\y\ y = x) Es L.

pred rsym-s term, list term, term, term, term, term, list rsym, int, string, string -> term.
rsym-s Sm Ds D D0 Ty Def Syms G Pre Name (fun `ds` {{ seq lp:D }} B) :-
  rq-sym-named Syms Pre Name 0 (rsym Hd N), rq-index Syms (rsym Hd N) 0 K, K >= G, !,
  hd-types Hd N Tys, std.map Tys (sort-idx Ds) Ss,
  if (Ty = {{ Prop }}) (Z = {{ False }}, Mk = (x\ y\ y = x))
     (coq.typecheck Hd HTy ok, out-type HTy N R, sort-idx Ds R O, rq-nat O NO,
      Z = D0, Mk = (x\ y\ y = {{ @existT nat lp:Sm lp:NO lp:x }})),
  pi ds\ sbinds Sm D0 ds Ty Z Ss 0 Hd [] Mk (B ds).
rsym-s _ _ _ _ _ Def _ _ _ _ Def.

% [sbinds Sm D0 Ds Ty Z Ss J Hd Xs Mk B]: B reads the arguments J.. of the
% list Ds in the sorts Ss, then gives Mk of Hd applied to them (Z if one
% is not in its sort).
pred sbinds term, term, term, term, term, list int, int, term, list term, (term -> term -> prop) -> term.
sbinds _ _ _ _ _ [] _ Hd Xs Mk B :- std.rev Xs Args, beta Hd Args A, Mk A B.
sbinds Sm D0 Ds Ty Z [S|Ss] J Hd Xs Mk
    {{ @sbind lp:Sm lp:Ty lp:NS (nth lp:D0 lp:Ds lp:NJ) lp:K lp:Z }} :-
  rq-nat S NS, rq-nat J NJ, J1 is J + 1,
  K = fun `x` (app [Sm, NS]) Kb,
  pi x\ sbinds Sm D0 Ds Ty Z Ss J1 Hd [x|Xs] Mk (Kb x).

% [sorted-element Ctx Ds Fs I X]: X an element of the sort I.
pred sorted-element goal-ctx, list term, list rsym -> int, term.
sorted-element Ctx Ds _ I X :- std.mem Ctx (decl X _ T), sort-idx Ds T I, !.
sorted-element _ Ds _ I (global (const C)) :- coq.env.section-variables Vs, std.mem Vs C,
  coq.env.typeof (const C) T, sort-idx Ds T I, !.
sorted-element _ Ds Fs I X :- std.mem Fs (rsym X 0), coq.typecheck X T ok, sort-idx Ds T I, !.
sorted-element _ Ds _ I X :- std.mem Ds T, constant-constructor T X, !, sort-idx Ds T I.

% [constant-constructor T X]: X is a constructor of the inductive type T
% without argument (O, true, nil): an element of T.
pred constant-constructor term -> term.
constant-constructor T X :-
  coq.safe-dest-app {coq.reduction.lazy.whd T} (global (indt Ind)) Ps,
  coq.env.indt Ind _ _ _ _ Ks _, std.mem Ks K,
  coq.mk-app (global (indc K)) Ps X, coq.typecheck X T ok, !.

% ------------------------------------------------------- the tactic

% [nano-no-instance H]: the fact H has type parameters and no instance
% (prep/mono.elpi): an error naming its first parameter.
pred nano-no-instance term.
nano-no-instance H :- coq.typecheck H S ok, prep-mono-first-param S N T,
  coq.error "nano: no instance found for the parameter" {coq.name->id N} ":" {coq.term->string T}
    "of the fact" {coq.term->string H} "(no type of the goal or of the other facts matches it)".

% [nano-inner-param Who S]: S (the goal or a fact, described by Who) has no
% type parameter left (a [forall T : Type] or a structure under a
% connective or after a binder): an error naming it otherwise.
pred nano-inner-param string, term.
nano-inner-param Who S :- prep-mono-inner-param S N T, !,
  coq.error "nano:" Who "quantifies over" {coq.name->id N} ":" {coq.term->string T}
    "(a type parameter, not a first-order quantifier); only the type parameters at the head of a fact are instantiated".
nano-inner-param _ _.

pred nano-inner-param-fact term, term.
nano-inner-param-fact H A :- coq.term->string H SH, nano-inner-param {calc ("the fact " ^ SH)} A.

% A goal [forall x : S, A] with S a sort ([forall p : Prop, ..], [forall
% T : Type, ..]) is not first order: x is introduced first.
pred intro-solve term, goal -> list sealed-goal.
intro-solve A (goal _ _ _ _ Args as G) GL :-
  refine {{ fun _ : lp:A => _ }} G [G1],
  coq.ltac.set-goal-arguments Args G G1 G2,
  coq.ltac.open solve G2 GL.

pred sort? term.
sort? A :- coq.reduction.lazy.whd A (sort _).

pred domain-clauses list term -> list prop.
domain-clauses Ds Cs :- std.map Ds (d\ c\ c = rq-domain d) Cs.

% One type with an element: nano-prove; several types, or one type with
% no element known: nano-prove-sorted, the many-sorted reading, where a
% sort may be empty (if no sort has an element known, the sort unit is
% added for the element d0 of the domain).
solve (goal _ _ Ty _ _ as G) GL :-
  coq.reduction.lazy.whd Ty (prod _ A _), sort? A, !, intro-solve A G GL.
solve (goal Ctx _ Ty _ Args as G) GL :-
  std.map Args (a\ h\ a = trm h) Hs00,
  % the facts with type parameters replaced by their instances (prep/mono.elpi)
  prep-mono Ty Hs00 Hs0 Ms, std.forall Ms nano-no-instance,
  std.map Hs0 (h\ a\ coq.typecheck h a ok) As0,
  nano-inner-param "the goal" Ty, std.forall2 Hs0 As0 nano-inner-param-fact,
  rq-premises As0 Ty Form0,
  domains-of Form0 [] Ds0,
  (Ds0 = [] , Ds = [{{ unit }}] ; Ds = Ds0), !,
  domain-clauses Ds Cs,
  (Cs => rf Form0 (rsyms [] []) _ (rsyms PSyms0 FSyms0)),
  % the equality axioms, when the goal or the facts have [@eq D]
  all-eq-axioms Ds PSyms0 FSyms0 Axs,
  std.map Axs (p\ h\ p = pr h _) EHs, std.map Axs (p\ a\ p = pr _ a) EAs,
  std.append Hs0 EHs Hs, std.append As0 EAs As,
  if (Ds = [D], element Ctx D FSyms0 D0) (nano-prove G D D0 Hs As GL)
  (if (sorted-element Ctx Ds FSyms0 I X0) (nano-prove-sorted G Ds I X0 Hs As GL)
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
  std.assert! (nano F C) "nano: no proof found",
  std.assert! (fcert-syms F C _ O Objs T Fs Ps) "nano: the certificate is not translated",
  std.assert! (rq-x [] F Ps Fs X, rq-list {{ pos }} rq-pos O OT, rfc Objs T CT) "nano: internal error (rq-x, rcert)",
  kindex Ps "true___" KT, kindex Ps "false___" KF,
  std.assert! (rq-table D D0 {{ Prop }} {{ fun _ : seq lp:D => True }} PSyms "p:" Ps PT,
    rq-table D D0 D {{ fun _ : seq lp:D => lp:D0 }} FSyms "f:" Fs FT) "nano: internal error (rq-table)",
  coq.mk-app {{ @nanof_sound lp:KT lp:KF lp:X lp:OT lp:CT _ lp:D lp:D0 lp:FT lp:PT }} Hs P,
  nano-refine P G GL.

% [nano-prove-sorted G Ds I X0 Hs As GL]: the same over the sorts Ds (X0
% an element of the sort I): the domain is [{i & Sm i}], Sm the table of
% the sorts; nano proves the relativised formula, with the typing axioms
% of the function symbols as premises (nanos_sound).
pred nano-prove-sorted goal, list term, int, term, list term, list term -> list sealed-goal.
nano-prove-sorted (goal _ _ Ty _ _ as G) Ds I X0 Hs As GL :-
  rq-premises As Ty Form,
  std.length Ds M, std.map {std.iota M} (i\ s\ sigma N\ rq-nat i N, s = rsym N 1) GSyms,
  coq.univ.new U, TyU = sort (typ U), rq-list TyU (x\y\ y = x) Ds LDs,
  Sm = {{ fun i : nat => @nth lp:TyU unit lp:LDs i }},
  D = {{ @sigT nat lp:Sm }},
  rq-nat I NI, D0 = {{ @existT nat lp:Sm lp:NI lp:X0 }},
  domain-clauses Ds Cs,
  (sorts Ds => Cs => rf Form (rsyms GSyms []) F0 (rsyms PSyms FSyms)),
  std.length FSyms NF,
  std.assert! (std.map2 {std.iota NF} FSyms (k\ s\ t\ typing-axiom Ds Sm k s t) TAs) "nano: internal error (typing axioms)",
  std.map TAs (p\ a\ p = pr a _) TAFs, std.map TAs (p\ h\ p = pr _ h) TAHs,
  imps TAFs F0 F,
  std.assert! (nano F C) "nano: no proof found",
  std.assert! (fcert-syms F C _ O Objs T Fs Ps) "nano: the certificate is not translated",
  std.length Ps B, rq-nat B NB,
  std.assert! (xrs M B [] F Ps Fs X, rq-list {{ pos }} rq-pos O OT, rfc Objs T CT) "nano: internal error (xrs, rcert)",
  kindex Ps "true___" KT, kindex Ps "false___" KF,
  std.assert! (rtable-s Sm Ds D D0 {{ Prop }} {{ fun _ : seq lp:D => True }} PSyms M "p:" Ps PT,
    rtable-s Sm Ds D D0 D {{ fun _ : seq lp:D => lp:D0 }} FSyms 0 "f:" Fs FT) "nano: internal error (rtable-s)",
  std.append TAHs Hs Hs1,
  coq.mk-app {{ @nanos_sound lp:KT lp:KF lp:NB lp:X lp:OT lp:CT _ lp:Sm lp:D0 lp:FT lp:PT }} Hs1 P,
  nano-refine P G GL.

}}.

(* [nano] and [nano [h1; ..; hn]] (the facts h1 .. hn): the certificate
   of nano is checked by [vm_compute]. *)
Ltac nano_check := vm_compute; reflexivity.
Tactic Notation "nano" := elpi nano; nano_check.
Tactic Notation "nano" "[" ne_constr_list_sep(ls, ";") "]" :=
  elpi nano ltac_term_list:(ls); nano_check.

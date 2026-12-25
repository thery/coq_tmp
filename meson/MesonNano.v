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

(* ----------------------------------------- several types, light guards *)

(* The sorts with an element in the list [E] (the monotone sorts:
   prep/types.elpi) are read without guard: their quantifiers range over
   the whole sum, and the symbols read their arguments through [cast s],
   which sends an element of another sort to the element of [E] of the
   sort s.  The other sorts keep their guards.  For a well-sorted formula
   ([wsf], computed) the two readings agree ([relm_agree]). *)
Section Mono.

Variable S : nat -> Type.
Variables (d0 : {j & S j}) (E : seq {j & S j}).

Definition mono s := has (fun x => projT1 x == s) E.

Definition cast s (d : {j & S j}) :=
  if mono s then (if projT1 d == s then d else nth d0 E (find (fun x => projT1 x == s) E))
  else d.

Lemma cast_mono s d : mono s -> projT1 (cast s d) = s.
Proof.
rewrite /cast => Hm; rewrite Hm; case: eqP => // _.
by have /eqP := nth_find d0 Hm.
Qed.

Lemma cast_id s d : projT1 d = s -> cast s d = d.
Proof. by rewrite /cast => ->; rewrite eqxx; case: ifP. Qed.

Lemma cast_nmono s d : ~~ mono s -> cast s d = d.
Proof. by rewrite /cast => /negbTE ->. Qed.

Lemma sig_of s (d : {j & S j}) : projT1 d = s -> exists x, d = existT S s x.
Proof. by case: d => j x /= <-; exists x. Qed.

Variables (ps fs : seq (seq nat)) (fo : seq nat).

(* The sort of a term in a context of sorts. *)
Fixpoint tsort (G : seq nat) t : option nat :=
  match t with
  | TVar v => if v < size G then Some (nth 0 G v) else None
  | TFun k ts =>
      let fix args ts ss :=
        match ts, ss with
        | [::], [::] => true
        | u :: us, s :: ss => (tsort G u == Some s) && args us ss
        | _, _ => false
        end in
      if args ts (nth [::] fs k) then Some (nth 0 fo k) else None
  end.

Definition tsorts G ts ss := all2 (fun t s => tsort G t == Some s) ts ss.

Lemma tsortE G k ts : tsort G (TFun k ts) =
  if tsorts G ts (nth [::] fs k) then Some (nth 0 fo k) else None.
Proof.
rewrite /= /tsorts; congr (if _ then _ else _).
Qed.

Variable base : nat.

(* Well-sorted formulas: the guard atoms (base + o) are on a term of the
   sort o, a sort that is not monotone. *)
Fixpoint wsf G g :=
  match g with
  | XAtom k ts =>
      if k < base then tsorts G ts (nth [::] ps k)
      else if ts is [:: t] then (tsort G t == Some (k - base)) && ~~ mono (k - base)
      else false
  | XTop | XBot => true
  | XNot a => wsf G a
  | XAnd a b | XOr a b | XImp a b | XIff a b => wsf G a && wsf G b
  | XAll i a | XEx i a => wsf (i :: G) a
  end.

(* The relativisation with the guards of the sorts that are not monotone only. *)
Fixpoint relm g :=
  match g with
  | XAtom k ts => XAtom k ts
  | XTop => XTop
  | XBot => XBot
  | XNot a => XNot (relm a)
  | XAnd a b => XAnd (relm a) (relm b)
  | XOr a b => XOr (relm a) (relm b)
  | XImp a b => XImp (relm a) (relm b)
  | XIff a b => XIff (relm a) (relm b)
  | XAll i a => if mono i then XAll 0 (relm a)
                else XAll 0 (XImp (XAtom (base + i) [:: TVar 0]) (relm a))
  | XEx i a => if mono i then XEx 0 (relm a)
               else XEx 0 (XAnd (XAtom (base + i) [:: TVar 0]) (relm a))
  end.

Definition castl ss (ds : seq {j & S j}) := [seq cast sd.1 sd.2 | sd <- zip ss ds].

Variables (Fc : nat -> seq {j & S j} -> {j & S j}) (Pc : nat -> seq {j & S j} -> Prop).

Definition Fw k ds := cast (nth 0 fo k) (Fc k (castl (nth [::] fs k) ds)).
Definition Pw k ds := Pc k (castl (nth [::] ps k) ds).

Definition agree G (e' e : seq {j & S j}) :=
  forall v, v < size G -> cast (nth 0 G v) (nth d0 e' v) = cast (nth 0 G v) (nth d0 e v).

(* A well-sorted term has, read through the cast to its sort, the same
   value in two environments that agree on the sorts. *)
Lemma teval_agree G e' e t s : agree G e' e -> tsort G t = Some s ->
  cast s (teval d0 Fw e' t) = cast s (teval d0 Fw e t).
Proof.
move=> Ha; elim/term_ind': t s => [v|k ts IH] s.
  by rewrite /=; case: ifP => // Hv [<-]; exact: Ha.
rewrite tsortE; case: ifP => // Hts [<-] /=; rewrite /Fw; congr (cast _ (cast _ (Fc _ _))).
rewrite /castl; elim: ts (nth [::] fs k) IH Hts => [|t ts IHl] [|s' ss] //= [Ht Hts'] /andP [/eqP Hs Hr].
by rewrite (Ht _ Hs) (IHl _ Hts' Hr).
Qed.

Lemma castl_agree G e' e ts ss : agree G e' e -> tsorts G ts ss ->
  castl ss (map (teval d0 Fw e') ts) = castl ss (map (teval d0 Fw e) ts).
Proof.
move=> Ha; rewrite /castl; elim: ts ss => [|t ts IH] [|s ss] //= /andP [/eqP Hs Hr].
by rewrite (teval_agree Ha Hs) (IH _ Hr).
Qed.

Lemma agree_cons G i d' d e' e : cast i d' = cast i d -> agree G e' e ->
  agree (i :: G) (d' :: e') (d :: e).
Proof. by move=> H Ha [|v] //= Hv; exact: Ha. Qed.

Hypothesis HP : forall i d, guardP d0 base Pw (base + i) [:: d] <-> projT1 d = i.

(* The many-sorted meaning of a well-sorted formula is the meaning in the
   sum of its relativisation [relm], in agreeing environments. *)
Lemma relm_agree G e' e g : wsf G g -> agree G e' e ->
  sholds d0 Fw (guardP d0 base Pw) e g <-> xholds d0 Fw (guardP d0 base Pw) e' (relm g).
Proof.
elim: g G e' e => [k ts|||a IH|a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa b IHb|i a IH|i a IH]
  G e' e /=.
- move=> Hw Ha; rewrite /guardP; case: ifP => Hk.
    move: Hw; rewrite ltnNge Hk /=; case: ts => [|t [|]] //= /andP [/eqP Ht Hm].
    have := teval_agree Ha Ht; rewrite !cast_nmono // => ->; by [].
  move: Hw; rewrite ltnNge Hk /= => Hts.
  by rewrite /Pw (castl_agree Ha Hts).
- by [].
- by [].
- by move=> Hw Ha; rewrite (IH _ _ _ Hw Ha).
- by move=> /andP [Ha' Hb'] Ha; rewrite (IHa _ _ _ Ha' Ha) (IHb _ _ _ Hb' Ha).
- by move=> /andP [Ha' Hb'] Ha; rewrite (IHa _ _ _ Ha' Ha) (IHb _ _ _ Hb' Ha).
- by move=> /andP [Ha' Hb'] Ha; rewrite (IHa _ _ _ Ha' Ha) (IHb _ _ _ Hb' Ha).
- by move=> /andP [Ha' Hb'] Ha; rewrite (IHa _ _ _ Ha' Ha) (IHb _ _ _ Hb' Ha).
- move=> Hw Ha.
  have IHc d' d (Hd : cast i d' = cast i d) := IH (i :: G) (d' :: e') (d :: e) Hw (agree_cons Hd Ha).
  case: ifP => Hm /=; split=> H.
  + move=> d; have [x Hx] := sig_of (cast_mono d Hm).
    by apply/(IHc d (existT S i x) _).1; [rewrite Hx cast_id | exact: H].
  + by move=> x; apply/(IHc _ _ (erefl _)).2; exact: H.
  + move=> d /HP Hd; have [x Hx] := sig_of Hd; subst d.
    by apply/(IHc _ _ (erefl _)).1; exact: H.
  + by move=> x; apply/(IHc _ _ (erefl _)).2; apply: H; exact/HP.
- move=> Hw Ha.
  have IHc d' d (Hd : cast i d' = cast i d) := IH (i :: G) (d' :: e') (d :: e) Hw (agree_cons Hd Ha).
  case: ifP => Hm /=; split.
  + by case=> x Hx; exists (existT S i x); apply/(IHc _ _ (erefl _)).1.
  + case=> d Hd; have [y Hy] := sig_of (cast_mono d Hm); exists y.
    by apply/(IHc d (existT S i y) _).2; [rewrite Hy cast_id | exact: Hd].
  + case=> x Hx; exists (existT S i x); split; first exact/HP.
    exact/(IHc _ _ (erefl _)).1.
  + case=> d [/HP Hd Hx]; have [y Hy] := sig_of Hd; subst d.
    by exists y; apply/(IHc _ _ (erefl _)).2.
Qed.

End Mono.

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
  (@pi-decl `x` T x\ pi y\ rq-bnd x y ==> rf (B x) S0 (F y) S), ts-guard-ex T F G.
rf (prod N A (_\ B)) S0 (imp FA FB) S :- is-prop A, !, rf A S0 FA S1, rf B S1 FB S.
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

% The reading in the sum of the sorts is in prep/types.elpi (the
% preprocessor shared with nanoi); nano gives it its terms.
ts-mk-term K Ts (fa K Ts).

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
  coq.reduction.lazy.whd Ty (prod _ A _), ts-sort? A, !, intro-solve A G GL.
solve (goal Ctx _ Ty _ Args as G) GL :-
  std.map Args (a\ h\ a = trm h) Hs0,
  std.map Hs0 (h\ a\ coq.typecheck h a ok) As0,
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
  refine P G GL.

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
  std.assert! (nano F C) "nano: no proof found",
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
  refine P G GL.

}}.

(* [nano] and [nano [h1; ..; hn]] (the facts h1 .. hn): the certificate
   of nano is checked by [vm_compute]. *)
Ltac nano_check := vm_compute; reflexivity.
Tactic Notation "nano" := elpi nano; nano_check.
Tactic Notation "nano" "[" ne_constr_list_sep(ls, ";") "]" :=
  elpi nano ltac_term_list:(ls); nano_check.

(* The meaning of the goals read by the type encoding (prep/types.elpi),
   shared by the tactics nano (MesonNano.v), nanoi (MesonNanoI.v) and
   nanoi_kripke (MesonNanoIKripke.v), without their checkers, so that
   nanoi does not load nano's.

   [xform]: first-order formulas with the connectives of the goals, a
   quantifier carrying the number of its sort; [xholds]: their meaning in
   one domain.  Several types (sorts) [S i]: the domain is [{i & S i}];
   [sholds] is the many-sorted meaning.  [relf]: every quantifier guarded
   by "of sort i" ([relf_holds], used by nanoi); [relm]: only the sorts
   without element in [E] guarded, the symbols reading their arguments
   through [cast] ([relm_agree], for well-sorted formulas, [wsf]; used by
   nano).  No axiom. *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Stdlib Require Import Setoid.
From Meson Require Import MesonFTerm.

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

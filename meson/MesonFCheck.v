(* Classical first-order non-clausal connection proofs, checked by
   reflection (step 2 of FO-CHECK.md).

   The walk of MesonNC.v on the formula tree, with first-order formulas
   (de Bruijn variables) and two more kinds of nodes: γ (∀ with polarity
   1, ∃ with polarity 0) and δ (∀ with polarity 0, ∃ with polarity 1),
   each with one child, at direction [false].

   Ground terms are shared: a certificate is a table of entries and a
   walk.  An entry is a Skolem term [OSk q e] (the δ node at [q], the
   values [e] of the quantifiers above it, innermost first) or an
   application [OApp g us] of a function symbol to ground terms; a ground
   term ([gterm]) is an entry [GObj j] or the default [GDef], and the
   entries refer only to earlier ones.  A ground term is so a DAG node of
   constant size: terms are compared by index and no check walks a term
   as a tree (nano's terms can be DAGs whose trees are exponential).

   A clause element is an instance [(x, s)]: a position and a
   substitution [s] that gives a ground term to the γ nodes above, by
   position.  The environment of a node in an instance ([genv]) is the
   list of the values of the quantifiers above it: [look s q] for a γ
   node at [q], the entry [OSk q e] for a δ node at [q] with the values
   [e] above it.  The rules:
   - [FTrue]: the element is [True] (polarity 0) or [False] (polarity 1);
   - [FAlpha d], [FBeta]: as in MesonNC.v;
   - [FBetaOne d]: the element is a beta node and a literal of the path
     lies in its child [d] with the same environment: the path goes
     there, only that child is proved (nanoCoP's step into a one-clause
     matrix that is not a whole child of the beta node);
   - [FGamma u]: the element is a γ node, its child gets the value [u];
   - [FDelta]: the element is a δ node, its child gets its Skolem term;
   - [FConn y sy]: the element is a literal, [(y, sy)] an instance of a
     complementary literal whose atom, after substitution, is the same
     ground atom (no unification: the checker compares the entries found
     in the table).  The new clause is computed by [isibs]: walking from
     the root to [y], at each beta node the sibling of the direction
     towards [y] in the instance [sy], except when a literal of the path
     lies in that direction with the same environment (covered), and only
     that sibling when a literal of the path lies in the sibling (the
     path goes there: nanoCoP's extension step into the clause of a
     one-clause matrix);
   - [FLem i j z]: the element is a literal, the same (same polarity, same
     ground atom) as the literal at [z] in the instance of the entry [i]
     of the path (the element itself for [0]); at the beta node [b] at
     depth [j] of [z], [z] lies on the side that the path prefers and the
     entry on the other side, and from that side down to [z] there are
     only beta nodes, δ nodes and negations (nano's lemmas: the literal
     closed before in the clause).  The certificate comes with the list
     [o] of the beta nodes where the path prefers the second child.

   Soundness (classical, Tarski semantics in Prop): for an interpretation
   that refutes the formula, the entries of the table get values, one
   after the other (lemma [witness] of MesonFTerm.v, with [classic] to
   decide if a Skolem witness is needed); at each beta node the path goes
   to the preferred child (the second one for the nodes of [o]) when it
   is realised (true for polarity 1, false for polarity 0) in the
   environment of the node, to the other one otherwise; all literals of
   the path are realised, and a derivation shows that none of the
   elements it proves is on the path.  A lemma is sound because an entry
   of the path on the other side of [b] means that the preferred side, so
   the literal at [z], is not realised.  The start rule proves the
   root. *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From HB Require Import structures.
From Stdlib Require Import Classical_Prop.
From Meson Require Import MesonFTerm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* First-order formulas: atoms are a predicate symbol applied to terms,
   the variables are de Bruijn indices. *)
Inductive fform :=
| QAtom of nat & seq term
| QTop
| QBot
| QAnd of fform & fform
| QOr of fform & fform
| QImp of fform & fform
| QAll of fform
| QEx of fform.

(* No Skolem term in a formula: they only come from the δ nodes. *)
Fixpoint tskfree t :=
  match t with
  | TVar _ => true
  | TFun _ ts => all tskfree ts
  | TSk _ _ => false
  end.

Fixpoint fskfree f :=
  match f with
  | QAtom _ ts => all tskfree ts
  | QAnd a b | QOr a b | QImp a b => fskfree a && fskfree b
  | QAll a | QEx a => fskfree a
  | _ => true
  end.

(* A node: a polarity (true for 1, a hypothesis) and a subformula. *)
Definition node := (bool * fform)%type.

Inductive kind :=
| KLit of bool & nat & seq term   (* a literal *)
| KTrue                           (* True with polarity 0, False with 1 *)
| KNone
| KAlpha of node & node
| KBeta of node & node
| KGamma of node
| KDelta of node.

Definition kind_of (m : node) : kind :=
  match m with
  | (p, QAtom k ts) => KLit p k ts
  | (false, QTop) | (true, QBot) => KTrue
  | (false, QAnd a b) => KBeta (false, a) (false, b)
  | (true, QAnd a b) => KAlpha (true, a) (true, b)
  | (false, QOr a b) => KAlpha (false, a) (false, b)
  | (true, QOr a b) => KBeta (true, a) (true, b)
  | (false, QImp a b) => KAlpha (true, a) (false, b)
  | (true, QImp a b) => KBeta (false, a) (true, b)
  | (true, QAll a) => KGamma (true, a)
  | (false, QEx a) => KGamma (false, a)
  | (false, QAll a) => KDelta (false, a)
  | (true, QEx a) => KDelta (true, a)
  | _ => KNone
  end.

Definition child (k : kind) (d : bool) : option node :=
  match k with
  | KAlpha c0 c1 | KBeta c0 c1 => Some (if d then c1 else c0)
  | KGamma c | KDelta c => if d then None else Some c
  | _ => None
  end.

(* The node at position [x] below [m]. *)
Fixpoint sub (m : node) (x : pos) : option node :=
  if x is d :: x then obind (sub^~ x) (child (kind_of m) d) else Some m.

Definition kind_at n x := if sub n x is Some m then kind_of m else KNone.

(* [q] is a prefix of [p]. *)
Definition pref (q p : pos) := take (size q) p == q.

(* Ground terms: the default element or an entry of the table. *)
Inductive gterm :=
| GDef
| GObj of nat.

Definition genc t := if t is GObj j then Some j else None.

Lemma genc_inj : injective genc.
Proof. by case=> [|i] [|j] //= [->]. Qed.

HB.instance Definition _ := Equality.copy gterm (inj_type genc_inj).

(* An entry of the table: the Skolem term of the δ node at [q] with the
   values [e] of the quantifiers above it, or the function symbol [g]
   applied to [us]. *)
Inductive oent :=
| OSk of pos & seq gterm
| OApp of nat & seq gterm.

Definition oenc k :=
  match k with
  | OSk q e => inl (q, e)
  | OApp g us => inr (g, us)
  end.

Lemma oenc_inj : injective oenc.
Proof. by case=> [q e|g us] [q' e'|g' us'] //= [->] => [->|->]. Qed.

HB.instance Definition _ := Equality.copy oent (inj_type oenc_inj).

(* A ground substitution: the values of the γ nodes, by position. *)
Definition subst := seq (pos * gterm).

Definition look (s : subst) (q : pos) : gterm :=
  if [seq e <- s | e.1 == q] is e :: _ then e.2 else GDef.

(* [oseq us]: the values of the options [us], if they all have one. *)
Fixpoint oseq (us : seq (option gterm)) : option (seq gterm) :=
  if us is u :: us then
    if u is Some v then omap (cons v) (oseq us) else None
  else Some [::].

Section Table.

Variable objs : seq oent.

Definition key j : oent := nth (OApp 0 [::]) objs j.

(* An entry is well formed when it refers to earlier entries. *)
Definition oref j (u : gterm) := if u is GObj i then i < j else true.

Definition wf_obj j :=
  match key j with
  | OSk _ e => all (oref j) e
  | OApp _ us => all (oref j) us
  end.

(* A ground term of the table. *)
Definition gok (u : gterm) := if u is GObj j then j < size objs else true.

(* [gsubst e t]: the ground term of [t], the variable [i] replaced by the
   element [i] of [e]; an application is looked up in the table, [None]
   if it is not there. *)
Fixpoint gsubst (e : seq gterm) t : option gterm :=
  match t with
  | TVar i => Some (nth GDef e i)
  | TFun g ts =>
      if oseq (map (gsubst e) ts) is Some us then
        let j := index (OApp g us) objs in
        if j < size objs then Some (GObj j) else None
      else None
  | TSk _ _ => None
  end.

(* The same ground atom: all the terms are in the table and equal. *)
Definition gsame e us e' vs :=
  (map (gsubst e) us == map (gsubst e') vs) && all isSome (map (gsubst e) us).

End Table.

Section Tree.

Variables (objs : seq oent) (n : node).

(* The environment below the node at [x]: the values of the quantifiers
   above it, the innermost first. *)
Definition estep (s : subst) (x : pos) (e : seq gterm) :=
  match kind_at n x with
  | KGamma _ => look s x :: e
  | KDelta _ => GObj (index (OSk x e) objs) :: e
  | _ => e
  end.

Fixpoint envw s pre x e := if x is d :: x then envw s (rcons pre d) x (estep s pre e) else e.

Definition genv s x := envw s [::] x [::].

(* A literal [e] of the path lies in the direction [d] from [pre], with
   the environment of the instance [sy] at [pre]. *)
Definition cov (sy : subst) (pre : pos) (d : bool) (e : pos * subst) :=
  pref (rcons pre d) e.1 && (genv e.2 pre == genv sy pre).

(* The extension clause of a connection to the instance [(y, sy)]. *)
Fixpoint isibs (path : seq (pos * subst)) (sy : subst) (pre y : pos) :=
  if y is d :: y then
    let rest := isibs path sy (rcons pre d) y in
    if kind_at n pre is KBeta _ _ then
      if has (cov sy pre d) path then rest
      else if has (cov sy pre (~~ d)) path then [:: (rcons pre (~~ d), sy)]
      else (rcons pre (~~ d), sy) :: rest
    else rest
  else [::].

End Tree.

Section Up.

Variable n : node.

(* [upw w r]: from the node at [w] down the way [r], every step goes
   from a node that is realised as soon as the child taken is: a beta
   node, a δ node, a negation [A ⇒ ⊥] towards [A]. *)
Definition upstep (m : node) (d : bool) :=
  match m with
  | (_, QImp _ QBot) => ~~ d
  | _ => match kind_of m with KBeta _ _ => true | KDelta _ => ~~ d | _ => false end
  end.

Fixpoint upw (w r : pos) :=
  if r is d :: r then (if sub n w is Some m then upstep m d else false) && upw (rcons w d) r
  else true.

End Up.

Inductive fcert :=
| FTrue
| FConn of pos & subst & fcerts
| FAlpha of bool & fcert
| FBeta of fcert & fcert
| FBetaOne of bool & fcert
| FGamma of gterm & fcert
| FDelta of fcert
| FLem of nat & nat & pos
with fcerts := FDone | FNext of fcert & fcerts.

Scheme fcert_ind2 := Induction for fcert Sort Prop
  with fcerts_ind2 := Induction for fcerts Sort Prop.
Combined Scheme fcert_fcerts_ind from fcert_ind2, fcerts_ind2.

Section Check.

Variable objs : seq oent.

(* [lemok n o e x s j z]: the literal at [x] of the instance [s] is a
   lemma, the same literal as the one at [z] in the instance [e.2]: the
   beta node [b] at depth [j] of [z] has [z] on the side [b \in o] (the
   side the path prefers, see [stepF] below), [e.1] on the other side, and
   the way from that side to [z] goes up ([upw]).  When [e] is on the
   path, the path at [b] avoids the preferred side, so that side and the
   literal at [z] are not realised. *)
Definition lemok n (o : seq pos) (e : pos * subst) x s j z :=
  if kind_at n x is KLit p k us then
    if kind_at n z is KLit q l vs then
      let b := take j z in
      (q == p) && (l == k) &&
      gsame objs (genv objs n s x) us (genv objs n e.2 z) vs &&
      (if kind_at n b is KBeta _ _ then true else false) &&
      (nth false z j == (b \in o)) && pref (rcons b (~~ (b \in o))) e.1 &&
      upw n (rcons b (b \in o)) (drop j.+1 z)
    else false
  else false.

(* [fcheck_el n o path x s t]: [t] proves the instance [(x, s)] with the
   path [path]; [o] lists the beta nodes where the path prefers the
   second child. *)
Fixpoint fcheck_el n o path (x : pos) (s : subst) (t : fcert) : bool :=
  match t with
  | FTrue => if kind_at n x is KTrue then true else false
  | FConn y sy ts =>
      if kind_at n x is KLit p k us then
        if kind_at n y is KLit q l vs then
          (q == ~~ p) && (l == k) &&
          gsame objs (genv objs n s x) us (genv objs n sy y) vs &&
          fcheck_all n o ((x, s) :: path) (isibs objs n ((x, s) :: path) sy [::] y) ts
        else false
      else false
  | FAlpha d t =>
      if kind_at n x is KAlpha _ _ then fcheck_el n o path (rcons x d) s t else false
  | FBeta t0 t1 =>
      if kind_at n x is KBeta _ _ then
        fcheck_el n o path (rcons x false) s t0 && fcheck_el n o path (rcons x true) s t1
      else false
  | FBetaOne d t =>
      if kind_at n x is KBeta _ _ then
        has (cov objs n s x d) path && fcheck_el n o path (rcons x d) s t
      else false
  | FGamma u t =>
      if kind_at n x is KGamma _ then fcheck_el n o path (rcons x false) ((x, u) :: s) t
      else false
  | FDelta t =>
      if kind_at n x is KDelta _ then fcheck_el n o path (rcons x false) s t else false
  | FLem i j z =>
      if drop i ((x, s) :: path) is e :: _ then lemok n o e x s j z else false
  end
with fcheck_all n o path (xs : seq (pos * subst)) (ts : fcerts) : bool :=
  match xs, ts with
  | [::], FDone => true
  | (x, s) :: xs, FNext t ts => fcheck_el n o path x s t && fcheck_all n o path xs ts
  | _, _ => false
  end.

(* The environments met by a derivation: their Skolem terms must be in
   the table. *)
Fixpoint fsk_el n path (x : pos) (s : subst) (t : fcert) : seq gterm :=
  match t with
  | FTrue | FLem _ _ _ => genv objs n s x
  | FConn y sy ts =>
      genv objs n s x ++ genv objs n sy y ++
      fsk_all n ((x, s) :: path) (isibs objs n ((x, s) :: path) sy [::] y) ts
  | FAlpha d t | FBetaOne d t => fsk_el n path (rcons x d) s t
  | FBeta t0 t1 => fsk_el n path (rcons x false) s t0 ++ fsk_el n path (rcons x true) s t1
  | FGamma u t => fsk_el n path (rcons x false) ((x, u) :: s) t
  | FDelta t => fsk_el n path (rcons x false) s t
  end
with fsk_all n path (xs : seq (pos * subst)) (ts : fcerts) : seq gterm :=
  match xs, ts with
  | (x, s) :: xs, FNext t ts => fsk_el n path x s t ++ fsk_all n path xs ts
  | _, _ => [::]
  end.

End Check.

(* Start rule: prove the root, with polarity 0; the table is well formed
   and holds the Skolem terms of the environments met. *)
Definition fcheck f o (c : seq oent * fcert) :=
  let: (objs, t) := c in
  fskfree f && all (wf_obj objs) (iota 0 (size objs)) &&
  all (gok objs) (fsk_el objs (false, f) [::] [::] [::] t) &&
  fcheck_el objs (false, f) o [::] [::] [::] t.

(* Positions and environments. *)

Lemma sub_cat m x y : sub m (x ++ y) = obind (sub^~ y) (sub m x).
Proof. by elim: x m => //= d x IH m; case: (child _ d). Qed.

Lemma sub_rcons m x d :
  sub m (rcons x d) = obind (fun m => child (kind_of m) d) (sub m x).
Proof.
by rewrite -cats1 sub_cat; case: (sub m x) => //= m'; case: (child _ d).
Qed.

Lemma look_cons s q t r : size r < size q -> look ((q, t) :: s) r = look s r.
Proof. by move=> Hr; rewrite /look /=; case: eqP => // Eq; move: Hr; rewrite Eq ltnn. Qed.

Section Env.

Variables (objs : seq oent) (n : node).

Lemma envw_rcons s pre x d e :
  envw objs n s pre (rcons x d) e = estep objs n s (pre ++ x) (envw objs n s pre x e).
Proof. by elim: x pre e => [|c x IH] pre e /=; rewrite ?cats0 // IH -cat_rcons. Qed.

Lemma genv_rcons_eq s x d : genv objs n s (rcons x d) = estep objs n s x (genv objs n s x).
Proof. by rewrite /genv envw_rcons. Qed.

(* An environment only reads the values of the positions above. *)
Lemma envw_ext s s' pre x e :
  (forall r, size r < size (pre ++ x) -> look s r = look s' r) ->
  envw objs n s pre x e = envw objs n s' pre x e.
Proof.
elim: x pre e => //= d x IH pre e Hs; rewrite -cat_rcons in Hs; rewrite IH //.
by congr envw; rewrite /estep Hs // size_cat size_rcons addSn ltnS leq_addr.
Qed.

Lemma genv_ext s s' x :
  (forall r, size r < size x -> look s r = look s' r) -> genv objs n s x = genv objs n s' x.
Proof. by move=> H; apply: envw_ext => r; apply: H. Qed.

Lemma genv_rcons s x d : {subset genv objs n s x <= genv objs n s (rcons x d)}.
Proof.
move=> u; rewrite genv_rcons_eq /estep.
by case: (kind_at n x) => [p k us|||c0 c1|c0 c1|c|c] //= Hu; rewrite inE Hu orbT.
Qed.

End Env.

(* Tarski semantics, in Prop. *)
Section Sem.

Variables (D : Type) (d0 : D) (F : nat -> seq D -> D) (P : nat -> seq D -> Prop).

Fixpoint teval (e : seq D) t :=
  match t with
  | TVar i => nth d0 e i
  | TFun f ts => F f (map (teval e) ts)
  | TSk _ _ => d0
  end.

Fixpoint holds (e : seq D) f : Prop :=
  match f with
  | QAtom k ts => P k (map (teval e) ts)
  | QTop => True
  | QBot => False
  | QAnd a b => holds e a /\ holds e b
  | QOr a b => holds e a \/ holds e b
  | QImp a b => holds e a -> holds e b
  | QAll a => forall d, holds (d :: e) a
  | QEx a => exists d, holds (d :: e) a
  end.

(* A node is realised when its formula is true (polarity 1) or false
   (polarity 0). *)
Definition realised (m : node) e : Prop := if m.1 then holds e m.2 else ~ holds e m.2.

(* Ground terms: the entries read by [f]. *)
Definition geval (f : nat -> D) u := if u is GObj j then f j else d0.

Variables (objs : seq oent) (n : node).

Definition evf f s x := map (geval f) (genv objs n s x).

(* The value of an entry: the application of its function symbol, or a
   witness of its δ node (the child is realised when the δ node is). *)
Definition Wobj (f : nat -> D) (j : nat) : Prop :=
  wf_obj objs j ->
  match key objs j with
  | OSk q e => forall m c, sub n q = Some m -> kind_of m = KDelta c ->
      realised m (map (geval f) e) -> realised c (f j :: map (geval f) e)
  | OApp g us => f j = F g (map (geval f) us)
  end.

Lemma geval_local f g j u : (forall i, i < j -> f i = g i) -> oref j u ->
  geval f u = geval g u.
Proof. by case: u => //= i H /H. Qed.

(* [Wobj f j] only reads [f] at [j] and below. *)
Lemma Wobj_local f g j :
  (forall i, i < j -> f i = g i) -> f j = g j -> Wobj f j -> Wobj g j.
Proof.
move=> H Hj HW Hwf; move: (HW Hwf); move: Hwf; rewrite /wf_obj.
case: (key objs j) => [q e|h us] /allP Hall.
  have -> : map (geval g) e = map (geval f) e.
    by apply/eq_in_map => u /Hall /(geval_local H) ->.
  by rewrite -Hj.
have -> : map (geval g) us = map (geval f) us.
  by apply/eq_in_map => u /Hall /(geval_local H) ->.
by rewrite -Hj.
Qed.

(* Each entry can be given a value (classically, for a Skolem term). *)
Lemma Wobj_ex f j : exists d, Wobj (fun i => if i == j then d else f i) j.
Proof.
set g := fun d i => if i == j then d else f i.
have Hg d : forall i, i < j -> g d i = f i.
  by move=> i Hi; rewrite /g; case: eqP => // Ei; move: Hi; rewrite Ei ltnn.
have He d e : all (oref j) e -> map (geval (g d)) e = map (geval f) e.
  by move=> /allP Hall; apply/eq_in_map => u /Hall /(geval_local (Hg d)) ->.
rewrite /Wobj /wf_obj; case: (key objs j) => [q e|h us].
  have [[m [c [Hm [Hc Hr]]]]|Hno] := classic (exists m c,
      sub n q = Some m /\ kind_of m = KDelta c /\ realised m (map (geval f) e)).
    have [d Hd] : exists d, realised c (d :: map (geval f) e).
      case: m Hm Hc Hr => [[] [||||||a|a]] // Hm [<-] /=.
        by case=> d Hd; exists d.
      move=> Hr; apply: NNPP => Hn; apply: Hr => d; apply: NNPP => Hd.
      by apply: Hn; exists d.
    exists d => /(He d) -> m' c' Hm' Hc' _; rewrite eqxx.
    by move: Hm'; rewrite Hm => -[Em]; move: Hc'; rewrite -Em Hc => -[<-].
  exists d0 => /(He d0) -> m c Hm Hc Hr.
  by case: Hno; exists m, c.
by exists (F h (map (geval f) us)) => /(He _) ->; rewrite eqxx.
Qed.

End Sem.

(* The path and its invariant. *)
Section Path.

Variables (D : Type) (d0 : D) (F : nat -> seq D -> D) (P : nat -> seq D -> Prop).
Variables (objs : seq oent) (n : node) (o : seq pos) (f : nat -> D) (L : seq gterm).
Hypothesis HW : forall j, j < size objs -> Wobj d0 F P objs n f j.
Hypothesis Hwf : forall j, j < size objs -> wf_obj objs j.
Hypothesis HL : forall u, u \in L -> gok objs u.
Hypothesis n_skfree : fskfree n.2.
Hypothesis root_realised : realised d0 F P n [::].

Local Notation realised := (realised d0 F P).
Local Notation holds := (holds d0 F P).
Local Notation ev := (evf d0 objs n f).
Local Notation genv := (genv objs n).
Local Notation geval := (geval d0 f).

(* The step from the node at [x] in direction [d] stays on the path: at
   a beta node, the preferred child ([x \in o]: the second) when it is
   realised, the other one otherwise. *)
Definition stepF s x d : Prop :=
  match kind_at n x with
  | KAlpha _ _ => True
  | KGamma _ | KDelta _ => d = false
  | KBeta c0 c1 =>
      let c := if x \in o then c1 else c0 in
      if d == (x \in o) then realised c (ev s x) else ~ realised c (ev s x)
  | _ => False
  end.

Fixpoint onw s pre x : Prop :=
  if x is d :: x then stepF s pre d /\ onw s (rcons pre d) x else True.

Definition onF s x := onw s [::] x.

Lemma onw_rcons s pre x d : onw s pre (rcons x d) <-> onw s pre x /\ stepF s (pre ++ x) d.
Proof.
elim: x pre => [|e x IH] pre /=; first by rewrite cats0; tauto.
by rewrite IH -cat_rcons; tauto.
Qed.

Lemma onF_rcons s x d : onF s (rcons x d) <-> onF s x /\ stepF s x d.
Proof. exact: onw_rcons. Qed.

Lemma onw_cat s pre x y : onw s pre (x ++ y) -> onw s pre x.
Proof.
by elim: x pre => //= d x IH pre [H /IH]; split.
Qed.

Lemma stepF_ext s s' x d : genv s x = genv s' x -> stepF s x d <-> stepF s' x d.
Proof. by rewrite /stepF /evf => ->. Qed.

Lemma onF_ext s s' x :
  (forall r, size r < size x -> look s r = look s' r) -> onF s x <-> onF s' x.
Proof.
rewrite /onF; elim/last_ind: x => [//|x d IH] Hs; rewrite !onw_rcons /=.
have Hx r : size r < size x -> look s r = look s' r.
  by move=> Hr; apply: Hs; rewrite size_rcons ltnS ltnW.
by rewrite IH // (@stepF_ext s s') // (@genv_ext _ _ s s').
Qed.

(* Giving a value to the γ node at [x] does not move [x]. *)
Lemma onF_cons s x u : onF ((x, u) :: s) x <-> onF s x.
Proof. by apply: onF_ext => r Hr; apply: look_cons. Qed.

Lemma skfree_sub x m : sub n x = Some m -> fskfree m.2.
Proof.
elim/last_ind: x m => [|x d IH] m; first by case=> <-.
rewrite sub_rcons; case: (sub n x) (IH) => //= m' /(_ m' erefl).
by case: m' => [[] [k ts||| a b| a b| a b| a| a]] //=; case: d => //= H [<-] //; case/andP: H.
Qed.

(* A realised beta node has a realised child (classically). *)
Lemma beta_other m c0 c1 e : kind_of m = KBeta c0 c1 -> realised m e ->
  (~ realised c0 e -> realised c1 e) /\ (~ realised c1 e -> realised c0 e).
Proof.
case: m => [[] [k ts||| a b| a b| a b| a| a]] //= [<- <-] /= Hr.
all: rewrite /realised /= in Hr *.
- by split=> Hn; case: Hr => // H; case: Hn.
- split=> [Hn|Hn Ha]; last by apply: Hn; apply: Hr.
  by apply: NNPP => Hn'; apply: Hn => Ha; apply: NNPP => Hb; apply: Hn'; apply: Hr.
- by split=> Hn Hb; apply: Hr; split => //; apply: NNPP.
Qed.

(* The children of a realised node on the path are realised. *)
Lemma realised_child s x m d : sub n x = Some m -> realised m (ev s x) ->
  {subset genv s (rcons x d) <= L} -> stepF s x d ->
  exists2 m', sub n (rcons x d) = Some m' & realised m' (ev s (rcons x d)).
Proof.
move=> Hm Hr HLx; rewrite /stepF /kind_at sub_rcons Hm /=.
have Hg : ev s (rcons x d) = map geval (estep objs n s x (genv s x)).
  by rewrite /evf genv_rcons_eq.
rewrite Hg /estep /kind_at Hm.
case Ek: (kind_of m) => [p k ts||| c0 c1| c0 c1| c| c] //.
- move=> _; eexists; first by [].
  change [seq geval i | i <- genv s x] with (ev s x).
  case: m Hm Hr Ek => [[] [k' ts'||| a b| a b| a b| a| a]] Hm //= Hr [<- <-] /=.
  + by case: (d) Hr => -[].
  + by case: (d) => /= H; apply: Hr; [right|left].
  + case: (d) => /=; first by move=> Hb; apply: Hr.
    by apply: NNPP => Ha; apply: Hr => Ha'; case: (Ha Ha').
- move=> Hd; eexists; first by [].
  change [seq geval i | i <- genv s x] with (ev s x).
  have [H0 H1] := beta_other Ek Hr.
  by case: (x \in o) Hd; case: (d) => /= Hd; [exact: Hd|exact: H1|exact: H0|exact: Hd].
- move=> ->; eexists; first by [].
  rewrite /= -/(ev s x).
  case: m Hm Hr Ek => [[] [k' ts'||| a b| a b| a b| a| a]] Hm //= Hr [<-] /=; first exact: Hr.
  by move=> Ha; apply: Hr; eexists; apply: Ha.
- move=> Ed; subst d; eexists; first by [].
  set j := index (OSk x (genv s x)) objs.
  have Hin : GObj j \in genv s (rcons x false).
    by rewrite genv_rcons_eq /estep /kind_at Hm Ek inE eqxx.
  have Hj : j < size objs by move: (HL (HLx _ Hin)).
  have Hk : key objs j = OSk x (genv s x) by rewrite /key nth_index // -index_mem.
  move: (HW Hj (Hwf Hj)); rewrite Hk => /(_ m c Hm Ek Hr).
  by rewrite /= -/(ev s x).
Qed.

(* The nodes on the path are realised. *)
Lemma onF_realised s x : onF s x -> {subset genv s x <= L} ->
  exists2 m, sub n x = Some m & realised m (ev s x).
Proof.
elim/last_ind: x => [_ _|x d IH]; first by exists n.
move=> /onF_rcons [Hx Hd] HLx.
have HL' : {subset genv s x <= L} by move=> u Hu; apply: HLx; apply: genv_rcons.
have [m Hm Hr] := IH Hx HL'.
exact: realised_child Hm Hr HLx Hd.
Qed.

(* A ground term found by [gsubst] has the value of the term. *)
Lemma gsubst_eval e t u : gsubst objs e t = Some u -> tskfree t ->
  geval u = teval d0 F (map geval e) t.
Proof.
elim/term_ind': t u => [i|g ts IH|//] u /=.
  move=> [<-] _; case: (ltnP i (size e)) => Hi; first by rewrite (nth_map GDef).
  by rewrite !nth_default ?size_map.
case Hs: (oseq _) => [us|//]; case: ifP => // Hj [<-] Hts.
have Hk : key objs (index (OApp g us) objs) = OApp g us.
  by rewrite /key nth_index // -index_mem.
move: (HW Hj (Hwf Hj)); rewrite Hk /= => ->; congr F.
elim: ts us IH Hs Hts {Hk Hj} => [|t ts IHts] us /=; first by move=> _ [<-].
case Ht: (gsubst objs e t) => [v|] //= [Hv Hvs].
case Hs: (oseq _) => [vs|] //= [<-] /andP[Ht' Hts] /=.
by rewrite (Hv _ erefl Ht') (IHts _ Hvs Hs Hts).
Qed.

(* The same ground atom has the same value. *)
Lemma gsame_eval e us e' vs : gsame objs e us e' vs -> all tskfree us -> all tskfree vs ->
  map (teval d0 F (map geval e)) us = map (teval d0 F (map geval e')) vs.
Proof.
move=> /andP[/eqP]; elim: us vs => [|u us IH] [|v vs] //= [Huv Huvs] /andP[Hu Hus].
move=> /andP[Hu' Hus'] /andP[Hv' Hvs']; rewrite (IH vs) //; congr cons.
case Hg: (gsubst objs e u) Hu Huv => [g|] // _ Hg'.
by rewrite -(gsubst_eval Hg Hu') -(gsubst_eval (esym Hg') Hv').
Qed.

(* The terms of a literal have no Skolem term. *)
Lemma lit_skfree x p k us : kind_at n x = KLit p k us -> all tskfree us.
Proof.
rewrite /kind_at; case Hx: (sub n x) => [m|] //; move: (skfree_sub Hx).
by case: m Hx => [[] [k' ts||| a b| a b| a b| a| a]] //= _ H [_ _ <-].
Qed.

(* A literal on the path is realised. *)
Lemma onF_lit s x p k us : onF s x -> {subset genv s x <= L} ->
  kind_at n x = KLit p k us ->
  let A := map (teval d0 F (ev s x)) us in
  if p then P k A else ~ P k A.
Proof.
move=> Hx HLx; have [m Hm Hr] := onF_realised Hx HLx.
rewrite /kind_at Hm.
by case: m Hm Hr => [[] [k' ts||| a b| a b| a b| a| a]] //= Hm Hr [<- <- <-].
Qed.

(* A literal whose atom has the value of its polarity is realised. *)
Lemma lit_realised s z p k us : kind_at n z = KLit p k us ->
  let A := map (teval d0 F (ev s z)) us in
  (if p then P k A else ~ P k A) ->
  exists2 m, sub n z = Some m & realised m (ev s z).
Proof.
rewrite /kind_at; case Hm: (sub n z) => [m|] //.
case: m Hm => [[] [k' ts||| a b| a b| a b| a| a]] //= Hm [<- <- <-] /= H.
all: by eexists; first by [].
Qed.

(* One step up: a node that [upstep] allows is realised when its child
   is. *)
Lemma upstep_realised s w d m m' : sub n w = Some m -> upstep m d ->
  sub n (rcons w d) = Some m' -> realised m' (ev s (rcons w d)) -> realised m (ev s w).
Proof.
move=> Hm Hu; rewrite sub_rcons Hm /=.
have Hg : ev s (rcons w d) = map geval (estep objs n s w (genv s w)).
  by rewrite /evf genv_rcons_eq.
rewrite Hg /estep /kind_at Hm {Hg}.
case: m Hm Hu => [[] [k ts||| a b| a b| a b| a| a]] //= Hm.
all: rewrite /realised /evf /=.
- by move=> _; case: d => -[<-] /= H; [right|left].
- by move=> _; case: d => -[<-] /= H Ha //; case: H.
- by case: d => //= _ [<-] /= Ha; eexists; apply: Ha.
- by move=> _; case: d => -[<-] /= H [Ha Hb].
- by clear Hm; case: b => //; case: d => //= _ [<-] /= Ha Hab; apply: Hab.
- by case: d => //= _ [<-] /= Ha Hall; apply: Ha.
Qed.

(* Up a way that [upw] allows, a node is realised when the node at the
   end of the way is. *)
Lemma upw_realised s w r m : sub n w = Some m -> upw n w r ->
  (exists2 m', sub n (w ++ r) = Some m' & realised m' (ev s (w ++ r))) ->
  realised m (ev s w).
Proof.
elim: r w m => [|d r IH] w m Hm; first by rewrite cats0 Hm => _ [m' [<-]].
rewrite /= -cat_rcons Hm => /andP[Hu Hr] Hend.
have [m1 Hm1] : exists m1, sub n (rcons w d) = Some m1.
  by case: Hend => m'; rewrite sub_cat; case: (sub n (rcons w d)) => [m1 _ _|//]; exists m1.
exact: (upstep_realised Hm Hu Hm1 (IH _ _ Hm1 Hr Hend)).
Qed.

(* A literal of the path covers the direction it lies in. *)
Lemma onF_cov path sy pre d :
  {in path, forall e, onF e.2 e.1} -> has (cov objs n sy pre d) path -> stepF sy pre d.
Proof.
move=> Hpath /hasP[[p sp] /Hpath /= Hp /andP[/eqP Hpre /eqP Hg]].
move: Hp; rewrite /onF -(cat_take_drop (size (rcons pre d)) p) Hpre.
by move=> /onw_cat /onw_rcons [_]; rewrite (@stepF_ext _ sy).
Qed.

(* A lemma is sound: when the instance [(x, s)] and the entry [e] are
   on the path, [lemok] cannot hold. *)
Lemma lemok_onF e x s j z : lemok objs n o e x s j z -> onF s x ->
  {subset genv s x <= L} -> onF e.2 e.1 -> False.
Proof.
rewrite /lemok; case Ex: (kind_at n x) => [p k us||||||] //.
case Ez: (kind_at n z) => [q l vs||||||] //.
set b := take j z; set ob := b \in o.
case Eb: (kind_at n b) => [||||c0 c1||]; rewrite ?andbF ?andFb //=.
move=> /andP[/andP[/andP[/andP[/andP[/andP[/eqP Hq /eqP Hl] Hxz] _] /eqP Hdir] Hpref] Hup].
move=> Hx HLx He.
have Hxz' := gsame_eval Hxz (lit_skfree Ex) (lit_skfree Ez).
have Hlit := onF_lit Hx HLx Ex; rewrite /= /evf Hxz' -Hl -Hq in Hlit.
have [mz Hmz Hrz] := lit_realised Ez Hlit.
have Hj : j < size z.
  by rewrite ltnNge; apply/negP => Hj; move: Eb; rewrite /b take_oversize // Ez.
have Ez' : z = rcons b ob ++ drop j.+1 z.
  by rewrite -Hdir /b cat_rcons -drop_nth // cat_take_drop.
have [mb Hmb Ekb] : exists2 mb, sub n b = Some mb & kind_of mb = KBeta c0 c1.
  by move: Eb; rewrite /kind_at; case: (sub n b) => // mb Hk; exists mb.
set co := if ob then c1 else c0.
have Hco : sub n (rcons b ob) = Some co by rewrite sub_rcons Hmb /= Ekb /co; case: (ob).
have Hrco : realised co (ev e.2 (rcons b ob)).
  by apply: (upw_realised Hco Hup); rewrite -Ez'; exists mz.
have Hev : ev e.2 (rcons b ob) = ev e.2 b.
  by rewrite /evf genv_rcons_eq /estep Eb.
move: He; rewrite /onF -(cat_take_drop (size (rcons b (~~ ob))) e.1) (eqP Hpref).
move=> /onw_cat /onw_rcons [_] /=; rewrite /stepF Eb -/ob.
have -> : (~~ ob == ob) = false by case: (ob).
by rewrite -Hev -/co => /(_ Hrco).
Qed.

(* At a beta node, the path goes in one direction. *)
Lemma stepF_beta s x d c0 c1 : kind_at n x = KBeta c0 c1 ->
  ~ stepF s x d -> stepF s x (~~ d).
Proof. by rewrite /stepF => ->; case: (x \in o); case: d => //= H; exact: NNPP. Qed.

(* Walking to the instance [(pre ++ y, sy)], the path reaches it or one
   of the siblings collected. *)
Lemma isibs_on path sy pre y :
  sub n (pre ++ y) -> onF sy pre -> {in path, forall e, onF e.2 e.1} ->
  onF sy (pre ++ y) \/ exists2 e, e \in isibs objs n path sy pre y & onF e.2 e.1.
Proof.
elim: y pre => [|d y IH] pre; first by rewrite cats0; left.
rewrite -cat_rcons => Hsub Hpre Hpath /=.
have Hd : child (kind_at n pre) d.
  move: Hsub; rewrite sub_cat sub_rcons /kind_at.
  by case: (sub n pre) => //= m; case: (child _ d).
have Hstep : stepF sy pre d -> onF sy (rcons pre d) by move=> H; apply/onF_rcons.
have Hnext : onF sy (rcons pre d) -> onF sy (rcons pre d ++ y) \/
    exists2 e, e \in isibs objs n path sy (rcons pre d) y & onF e.2 e.1.
  by move=> H; apply: IH.
case E: (kind_at n pre) Hd Hstep => [||| c0 c1 | c0 c1 | c | c] //= Hd Hstep.
- by apply: Hnext; apply: Hstep; rewrite /stepF E.
- have [Hcov|Hncov] := boolP (has _ path).
    by apply: Hnext; apply: Hstep; apply: onF_cov Hcov.
  have Hsib : stepF sy pre (~~ d) -> onF sy (rcons pre (~~ d)).
    by move=> H; apply/onF_rcons.
  case: ifP => [Hcov'|_].
    right; exists (rcons pre (~~ d), sy); first by rewrite inE eqxx.
    by apply: Hsib; apply: onF_cov Hcov'.
  have [Hon|Hoff] := classic (stepF sy pre d).
    case: (Hnext (Hstep Hon)) => [|[e ein He]]; first by left.
    by right; exists e; rewrite // inE ein orbT.
  right; exists (rcons pre (~~ d), sy); first by rewrite inE eqxx.
  by apply: Hsib; apply: stepF_beta E Hoff.
- by apply: Hnext; apply: Hstep; rewrite /stepF E; case: (d) Hd.
- by apply: Hnext; apply: Hstep; rewrite /stepF E; case: (d) Hd.
Qed.

(* The invariant: a derivation of an instance has no element on the
   path, when the path is on the path. *)
Lemma fcheck_onF :
  (forall t path x s, fcheck_el objs n o path x s t ->
     {subset fsk_el objs n path x s t <= L} ->
     {in path, forall e, onF e.2 e.1} -> ~ onF s x) /\
  (forall ts path xs, fcheck_all objs n o path xs ts ->
     {subset fsk_all objs n path xs ts <= L} ->
     {in path, forall e, onF e.2 e.1} -> ~ exists2 e, e \in xs & onF e.2 e.1).
Proof.
apply: fcert_fcerts_ind =>
  [|y sy ts IH|d t IH|t0 IH0 t1 IH1|d t IH|u t IH|t IH|i j z||t IHt ts IHts] path /=.
- move=> x s Hk HLt _ /onF_realised /(_ HLt) [m Hm Hr]; move: Hk.
  rewrite /kind_at Hm; case: m {Hm} Hr => [[] [k ts||| a b| a b| a b| a| a]] //=.
  by move=> H _; apply: H.
- move=> x s; case Ex: (kind_at n x) => [p k us||||||] //.
  case Ey: (kind_at n y) => [q l vs||||||] //.
  move=> /andP[/andP[/andP[/eqP Hq /eqP Hl] Hxy] Hts] HLt Hpath Hx.
  have HLx : {subset genv s x <= L} by move=> v Hv; apply: HLt; rewrite mem_cat Hv.
  have HLy : {subset genv sy y <= L}.
    by move=> v Hv; apply: HLt; rewrite mem_cat orbC mem_cat Hv.
  have HLts : {subset fsk_all objs n ((x, s) :: path)
      (isibs objs n ((x, s) :: path) sy [::] y) ts <= L}.
    by move=> v Hv; apply: HLt; rewrite !mem_cat Hv !orbT.
  have Hpath' : {in (x, s) :: path, forall e, onF e.2 e.1}.
    by move=> e; rewrite inE => /orP[/eqP->|/Hpath].
  have Hsub : sub n ([::] ++ y) by move: Ey; rewrite /kind_at; case: (sub n y).
  case: (isibs_on Hsub (I : onF sy [::]) Hpath') => [/= Hy|]; last exact: IH Hts HLts Hpath'.
  have Hxy' := gsame_eval Hxy (lit_skfree Ex) (lit_skfree Ey).
  move: (onF_lit Hx HLx Ex) (onF_lit Hy HLy Ey); rewrite /= /evf Hxy' Hq Hl.
  by case: (p) => /= H1 H2; [apply: H2|apply: H1].
- move=> x s; case Ex: (kind_at n x) => [||| c0 c1 | c0 c1 | c | c] // Ht HLt Hpath Hx.
  by apply: IH Ht HLt Hpath _; apply/onF_rcons; rewrite /stepF Ex.
- move=> x s; case Ex: (kind_at n x) => [|||| c0 c1 | c | c] // /andP[Ht0 Ht1] HLt Hpath Hx.
  have HL0 : {subset fsk_el objs n path (rcons x false) s t0 <= L}.
    by move=> v Hv; apply: HLt; rewrite mem_cat Hv.
  have HL1 : {subset fsk_el objs n path (rcons x true) s t1 <= L}.
    by move=> v Hv; apply: HLt; rewrite mem_cat Hv orbT.
  have [Hd|Hd] := classic (stepF s x false).
    by apply: IH0 Ht0 HL0 Hpath _; apply/onF_rcons.
  by apply: IH1 Ht1 HL1 Hpath _; apply/onF_rcons; split => //; apply: stepF_beta Ex Hd.
- move=> x s; case Ex: (kind_at n x) => [|||| c0 c1 | c | c] // /andP[Hcov Ht] HLt Hpath Hx.
  have Hd := onF_cov Hpath Hcov.
  by apply: IH Ht HLt Hpath _; apply/onF_rcons.
- move=> x s; case Ex: (kind_at n x) => [||||| c | c] // Ht HLt Hpath Hx.
  apply: IH Ht HLt Hpath _; apply/onF_rcons; split; first by apply/onF_cons.
  by rewrite /stepF Ex.
- move=> x s; case Ex: (kind_at n x) => [|||||| c] // Ht HLt Hpath Hx.
  by apply: IH Ht HLt Hpath _; apply/onF_rcons; rewrite /stepF Ex.
- move=> x s; case Ee: (drop i ((x, s) :: path)) => [//|e es] Hl HLt Hpath Hx.
  have He : onF e.2 e.1.
    have : e \in (x, s) :: path.
      by rewrite -(cat_take_drop i ((x, s) :: path)) Ee mem_cat inE eqxx orbT.
    by rewrite inE => /orP[/eqP->|/Hpath].
  exact: lemok_onF Hl Hx HLt He.
- by case=> [|[]] // _ _ _ [].
- case=> //= -[x s] xs /andP[Ht Hts] HLt Hpath [e].
  have HLt' : {subset fsk_el objs n path x s t <= L}.
    by move=> v Hv; apply: HLt; rewrite mem_cat Hv.
  have HLts : {subset fsk_all objs n path xs ts <= L}.
    by move=> v Hv; apply: HLt; rewrite mem_cat Hv orbT.
  rewrite inE => /orP[/eqP->|ein] He; first exact: IHt Ht HLt' Hpath He.
  by apply: IHts Hts HLts Hpath _; exists e.
Qed.

End Path.

(* A checked first-order connection proof of [f] is true in every
   interpretation (any inhabited domain, any functions and predicates). *)
Theorem fcheck_sound f o c : fcheck f o c ->
  forall (D : Type) (d0 : D) (F : nat -> seq D -> D) (P : nat -> seq D -> Prop),
  holds d0 F P [::] f.
Proof.
case: c => objs t /andP[/andP[/andP[Hf Hwf] HL] Ht] D d0 F P; apply: NNPP => Hn.
set n := (false, f).
have [g Hg] := @witness nat D id (Wobj d0 F P objs n) (@Wobj_local D d0 F P objs n)
  (@Wobj_ex D d0 F P objs n) (fun=> d0) (iota 0 (size objs)).
have HW j : j < size objs -> Wobj d0 F P objs n g j.
  by move=> Hj; apply: Hg; rewrite mem_iota.
have Hwf' j : j < size objs -> wf_obj objs j.
  by move=> Hj; apply: (allP Hwf); rewrite mem_iota.
have HL' u : u \in fsk_el objs n [::] [::] [::] t -> gok objs u by move/(allP HL).
have Hroot : realised d0 F P n [::] by [].
have [H _] := fcheck_onF o HW Hwf' HL' Hf Hroot.
by apply: (H t [::] [::] [::] Ht).
Qed.

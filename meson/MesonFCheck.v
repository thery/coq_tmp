(* Classical first-order non-clausal connection proofs, checked by
   reflection (step 2 of FO-CHECK.md).

   The walk of MesonNC.v on the formula tree, with first-order formulas
   (de Bruijn variables) and two more kinds of nodes: γ (∀ with polarity
   1, ∃ with polarity 0) and δ (∀ with polarity 0, ∃ with polarity 1),
   each with one child, at direction [false].  A clause element is an
   instance [(x, s)]: a position and a substitution [s] that gives a
   ground term to the γ nodes above, by position.  The environment of a
   node in an instance ([envs]) is the list of the values of the
   quantifiers above it: [look s q] for a γ node at [q], the Skolem term
   [TSk q gs] for a δ node at [q], [gs] the values of the γ nodes above
   [q].  The rules:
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
     ground atom (no unification: the checker compares).  The new clause
     is computed by [isibs]: walking from the root to [y], at each beta
     node the sibling of the direction towards [y] in the instance [sy],
     except when a literal of the path lies in that direction with the
     same environment (covered), and only that sibling when a literal of
     the path lies in the sibling (the path goes there: nanoCoP's
     extension step into the clause of a one-clause matrix);
   - [FLem i j z]: the element is a literal, the same (same polarity, same
     ground atom) as the literal at [z] in the instance of the entry [i]
     of the path (the element itself for [0]); at the beta node [b] at
     depth [j] of [z], [z] lies on the side that the path prefers and the
     entry on the other side, and from that side down to [z] there are
     only beta nodes, δ nodes and negations (nano's lemmas: the literal
     closed before in the clause).  The certificate comes with the list
     [o] of the beta nodes where the path prefers the second child.

   Soundness (classical, Tarski semantics in Prop): for an interpretation
   that refutes the formula, the Skolem terms of the certificate get
   witnesses (lemma [witness] of MesonFTerm.v, with [classic] to decide if
   a witness is needed); at each beta node the path goes to the preferred
   child (the second one for the nodes of [o]) when it is realised (true
   for polarity 1, false for polarity 0) in the environment of the node,
   to the other one otherwise; all literals of the path are realised,
   and a derivation shows that none of the elements it proves is on the
   path.  A lemma is sound because an entry of the path on the other side
   of [b] means that the preferred side, so the literal at [z], is not
   realised.  The start rule proves the root. *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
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

(* [tsubst e t]: the variable [i] of [t] replaced by the element [i] of [e]. *)
Fixpoint tsubst (e : seq term) t :=
  match t with
  | TVar i => nth (TVar 0) e i
  | TFun f ts => TFun f (map (tsubst e) ts)
  | TSk _ _ => t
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

(* A ground substitution: the values of the γ nodes, by position. *)
Definition subst := seq (pos * term).

Definition look (s : subst) (q : pos) : term :=
  if [seq e <- s | e.1 == q] is e :: _ then e.2 else TVar 0.

Section Tree.

Variable n : node.

(* The environment below the node at [x]: the values of the γ nodes above
   (first component) and of all the quantifiers above (second), the
   innermost first. *)
Definition estep (s : subst) (x : pos) (ge : seq term * seq term) :=
  match kind_at n x with
  | KGamma _ => (look s x :: ge.1, look s x :: ge.2)
  | KDelta _ => (ge.1, TSk x ge.1 :: ge.2)
  | _ => ge
  end.

Fixpoint envw s pre x ge := if x is d :: x then envw s (rcons pre d) x (estep s pre ge) else ge.

Definition envs s x := envw s [::] x ([::], [::]).

Definition genv s x := (envs s x).2.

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

End Tree.

Inductive fcert :=
| FTrue
| FConn of pos & subst & fcerts
| FAlpha of bool & fcert
| FBeta of fcert & fcert
| FBetaOne of bool & fcert
| FGamma of term & fcert
| FDelta of fcert
| FLem of nat & nat & pos
with fcerts := FDone | FNext of fcert & fcerts.

Scheme fcert_ind2 := Induction for fcert Sort Prop
  with fcerts_ind2 := Induction for fcerts Sort Prop.
Combined Scheme fcert_fcerts_ind from fcert_ind2, fcerts_ind2.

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
      (map (tsubst (genv n s x)) us == map (tsubst (genv n e.2 z)) vs) &&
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
          (map (tsubst (genv n s x)) us == map (tsubst (genv n sy y)) vs) &&
          fcheck_all n o ((x, s) :: path) (isibs n ((x, s) :: path) sy [::] y) ts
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
        has (cov n s x d) path && fcheck_el n o path (rcons x d) s t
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

(* Start rule: prove the root, with polarity 0. *)
Definition fcheck f o t := fskfree f && fcheck_el (false, f) o [::] [::] [::] t.

(* The environments met by a derivation: their Skolem terms need
   witnesses. *)
Fixpoint fsk_el n path (x : pos) (s : subst) (t : fcert) : seq term :=
  match t with
  | FTrue | FLem _ _ _ => genv n s x
  | FConn y sy ts =>
      genv n s x ++ genv n sy y ++
      fsk_all n ((x, s) :: path) (isibs n ((x, s) :: path) sy [::] y) ts
  | FAlpha d t | FBetaOne d t => fsk_el n path (rcons x d) s t
  | FBeta t0 t1 => fsk_el n path (rcons x false) s t0 ++ fsk_el n path (rcons x true) s t1
  | FGamma u t => fsk_el n path (rcons x false) ((x, u) :: s) t
  | FDelta t => fsk_el n path (rcons x false) s t
  end
with fsk_all n path (xs : seq (pos * subst)) (ts : fcerts) : seq term :=
  match xs, ts with
  | (x, s) :: xs, FNext t ts => fsk_el n path x s t ++ fsk_all n path xs ts
  | _, _ => [::]
  end.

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

Variable n : node.

Lemma envw_rcons s pre x d ge :
  envw n s pre (rcons x d) ge = estep n s (pre ++ x) (envw n s pre x ge).
Proof. by elim: x pre ge => [|e x IH] pre ge /=; rewrite ?cats0 // IH -cat_rcons. Qed.

Lemma envs_rcons s x d : envs n s (rcons x d) = estep n s x (envs n s x).
Proof. by rewrite /envs envw_rcons. Qed.

(* An environment only reads the values of the positions above. *)
Lemma envw_ext s s' pre x ge :
  (forall r, size r < size (pre ++ x) -> look s r = look s' r) ->
  envw n s pre x ge = envw n s' pre x ge.
Proof.
elim: x pre ge => //= d x IH pre ge Hs; rewrite -cat_rcons in Hs; rewrite IH //.
by congr envw; rewrite /estep Hs // size_cat size_rcons addSn ltnS leq_addr.
Qed.

Lemma envs_ext s s' x :
  (forall r, size r < size x -> look s r = look s' r) -> envs n s x = envs n s' x.
Proof. by move=> H; apply: envw_ext => r; apply: H. Qed.

(* The first component determines the environment. *)
Lemma envs_det s s' x : (envs n s x).1 = (envs n s' x).1 -> envs n s x = envs n s' x.
Proof.
elim/last_ind: x => [//|x d IH]; rewrite !envs_rcons /estep.
case: (kind_at n x) => [p k us|||c0 c1|c0 c1|c|c] /=; try exact: IH.
- by case=> Hl /IH ->; rewrite Hl.
- by move=> /IH ->.
Qed.

(* The values of an environment are smaller than the Skolem term of a δ
   node with its γ values. *)
Lemma envw_size s pre x ge :
  (forall u, u \in ge.2 -> tsize u <= size pre + sumn (map tsize ge.1)) ->
  forall u, u \in (envw n s pre x ge).2 ->
    tsize u <= size (pre ++ x) + sumn (map tsize (envw n s pre x ge).1).
Proof.
elim: x pre ge => [|d x IH] pre ge Hge /=; first by rewrite cats0.
rewrite -cat_rcons; apply: IH => u; rewrite /estep size_rcons.
case: (kind_at n pre) => [p k us|||c0 c1|c0 c1|c|c] /=.
all: rewrite ?inE; try by move=> /Hge H; rewrite addSn (leq_trans H) ?leqnSn.
- move=> /orP[/eqP->|/Hge H]; first by rewrite addnCA leq_addr.
  by rewrite (leq_trans H) // leq_add ?leq_addl.
- move=> /orP[/eqP->|/Hge H] /=; first by rewrite addSn.
  by rewrite addSn (leq_trans H).
Qed.

Lemma envs_size s x u : u \in genv n s x -> tsize u < tsize (TSk x (envs n s x).1).
Proof.
move=> Hu; have := @envw_size s [::] x ([::], [::]) (fun _ => _) u Hu.
move=> H; have {}H := H (fun t (Ht : t \in [::]) => match notF Ht with end).
by rewrite /= ltnS.
Qed.

Lemma genv_rcons s x d : {subset genv n s x <= genv n s (rcons x d)}.
Proof.
move=> u; rewrite /genv envs_rcons /estep.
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

(* Ground terms, the Skolem terms read by [ski]. *)
Fixpoint geval (ski : term -> D) t :=
  match t with
  | TVar _ => d0
  | TFun f ts => F f (map (geval ski) ts)
  | TSk _ _ => ski t
  end.

Lemma tsubst_eval ski e t :
  tskfree t -> geval ski (tsubst e t) = teval (map (geval ski) e) t.
Proof.
elim/term_ind': t => [i|f ts IH|//] /=.
  case: (ltnP i (size e)) => Hi; first by rewrite (nth_map (TVar 0)).
  by rewrite !nth_default ?size_map.
move=> Hts; congr F; elim: ts IH Hts => //= u ts IHts [Hu Hus] /andP[Hu' Hts].
by rewrite Hu // IHts.
Qed.

(* A ground term only reads [ski] at terms not larger than itself. *)
Lemma geval_local ski ski' t :
  (forall u, tsize u <= tsize t -> ski u = ski' u) -> geval ski t = geval ski' t.
Proof.
elim/term_ind': t => [//|f ts IH|q ts IH] /= H; last by apply: H.
congr F; have {}H : forall u, tsize u <= sumn (map tsize ts) -> ski u = ski' u.
  by move=> u Hu; apply: H; rewrite (leq_trans Hu).
elim: ts IH H => //= u ts IHts [Hu Hus] H.
by rewrite Hu ?IHts // => v Hv; apply: H; rewrite (leq_trans Hv) ?leq_addr ?leq_addl.
Qed.

Variable n : node.

Definition evf (ski : term -> D) s x := map (geval ski) (genv n s x).

(* The witness property of a Skolem term: the child of its δ node is
   realised when the δ node is. *)
Definition Wsk (ski : term -> D) (t : term) : Prop :=
  if t is TSk q ts then
    forall s m c, (envs n s q).1 = ts -> sub n q = Some m -> kind_of m = KDelta c ->
      realised m (evf ski s q) -> realised c (ski t :: evf ski s q)
  else True.

Lemma evf_local ski ski' s q :
  (forall u, tsize u < tsize (TSk q (envs n s q).1) -> ski u = ski' u) ->
  evf ski s q = evf ski' s q.
Proof.
move=> H; apply/eq_in_map => u /envs_size Hu; apply: geval_local => v Hv.
by apply: H; rewrite (leq_ltn_trans Hv).
Qed.

Lemma Wsk_local ski ski' t :
  (forall u, tsize u < tsize t -> ski u = ski' u) -> ski t = ski' t ->
  Wsk ski t -> Wsk ski' t.
Proof.
case: t => // q ts H Ht HW s m c Hs Hm Hc.
have Hev : evf ski s q = evf ski' s q by apply: evf_local; rewrite Hs.
by rewrite -Hev -Ht; apply: HW.
Qed.

Lemma Wsk_ex ski t : exists d, Wsk (fun u => if u == t then d else ski u) t.
Proof.
case: t => [i|f ts|q ts]; try by exists d0.
set t := TSk q ts.
have Hev d s : (envs n s q).1 = ts ->
    evf (fun u => if u == t then d else ski u) s q = evf ski s q.
  move=> Hs; apply: evf_local => u; rewrite Hs => Hu.
  by case: eqP => // Eu; move: Hu; rewrite Eu ltnn.
have [[s [m [c [Hs [Hm [Hc Hr]]]]]]|Hno] := classic (exists s m c,
    (envs n s q).1 = ts /\ sub n q = Some m /\ kind_of m = KDelta c /\ realised m (evf ski s q)).
- have [d Hd] : exists d, realised c (d :: evf ski s q).
    case: m Hm Hc Hr => [[] [||||||a|a]] // Hm [<-] /=.
      by case=> d Hd; exists d.
    move=> Hr; apply: NNPP => Hn; apply: Hr => d; apply: NNPP => Hd.
    by apply: Hn; exists d.
  exists d => s' m' c' Hs' Hm' Hc' _ /=; rewrite eqxx Hev //.
  have Hss : envs n s' q = envs n s q by apply: envs_det; rewrite Hs Hs'.
  move: Hm'; rewrite Hm => -[Em]; move: Hc'; rewrite -Em Hc => -[<-].
  by rewrite /evf /genv Hss.
- exists d0 => s m c Hs Hm Hc; rewrite Hev // => Hr.
  by case: Hno; exists s, m, c.
Qed.

End Sem.

(* The path and its invariant. *)
Section Path.

Variables (D : Type) (d0 : D) (F : nat -> seq D -> D) (P : nat -> seq D -> Prop).
Variables (n : node) (o : seq pos) (ski : term -> D) (L : seq term).
Hypothesis HW : forall u, u \in L -> Wsk d0 F P n ski u.
Hypothesis n_skfree : fskfree n.2.
Hypothesis root_realised : realised d0 F P n [::].

Local Notation realised := (realised d0 F P).
Local Notation holds := (holds d0 F P).
Local Notation ev := (evf d0 F n ski).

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

Lemma stepF_ext s s' x d : genv n s x = genv n s' x -> stepF s x d <-> stepF s' x d.
Proof. by rewrite /stepF /evf => ->. Qed.

Lemma onF_ext s s' x :
  (forall r, size r < size x -> look s r = look s' r) -> onF s x <-> onF s' x.
Proof.
rewrite /onF; elim/last_ind: x => [//|x d IH] Hs; rewrite !onw_rcons /=.
have Hx r : size r < size x -> look s r = look s' r.
  by move=> Hr; apply: Hs; rewrite size_rcons ltnS ltnW.
by rewrite IH // (@stepF_ext s s') // /genv (@envs_ext _ s s').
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
  {subset genv n s (rcons x d) <= L} -> stepF s x d ->
  exists2 m', sub n (rcons x d) = Some m' & realised m' (ev s (rcons x d)).
Proof.
move=> Hm Hr HL; rewrite /stepF /kind_at sub_rcons Hm /=.
have Hg : ev s (rcons x d) = map (geval d0 F ski) (estep n s x (envs n s x)).2.
  by rewrite /evf /genv envs_rcons.
rewrite Hg /estep /kind_at Hm -/(genv n s x) -/(evf d0 F n ski s x).
case Ek: (kind_of m) => [p k ts||| c0 c1| c0 c1| c| c] //.
- move=> _; eexists; first by [].
  change [seq geval d0 F ski i | i <- (envs n s x).2] with (ev s x).
  case: m Hm Hr Ek => [[] [k' ts'||| a b| a b| a b| a| a]] Hm //= Hr [<- <-] /=.
  + by case: (d) Hr => -[].
  + by case: (d) => /= H; apply: Hr; [right|left].
  + case: (d) => /=; first by move=> Hb; apply: Hr.
    by apply: NNPP => Ha; apply: Hr => Ha'; case: (Ha Ha').
- move=> Hd; eexists; first by [].
  change [seq geval d0 F ski i | i <- (envs n s x).2] with (ev s x).
  have [H0 H1] := beta_other Ek Hr.
  by case: (x \in o) Hd; case: (d) => /= Hd; [exact: Hd|exact: H1|exact: H0|exact: Hd].
- move=> ->; eexists; first by [].
  rewrite /= -/(genv n s x) -/(evf d0 F n ski s x).
  case: m Hm Hr Ek => [[] [k' ts'||| a b| a b| a b| a| a]] Hm //= Hr [<-] /=; first exact: Hr.
  by move=> Ha; apply: Hr; eexists; apply: Ha.
- move=> Ed; subst d; eexists; first by [].
  have Hin : TSk x (envs n s x).1 \in genv n s (rcons x false).
    by rewrite /genv envs_rcons /estep /kind_at Hm Ek inE eqxx.
  move: (HW (HL _ Hin)) => /= /(_ s m c erefl Hm Ek Hr).
  by rewrite /= -/(genv n s x) -/(evf d0 F n ski s x).
Qed.

(* The nodes on the path are realised. *)
Lemma onF_realised s x : onF s x -> {subset genv n s x <= L} ->
  exists2 m, sub n x = Some m & realised m (ev s x).
Proof.
elim/last_ind: x => [_ _|x d IH]; first by exists n.
move=> /onF_rcons [Hx Hd] HL.
have HL' : {subset genv n s x <= L} by move=> u Hu; apply: HL; apply: genv_rcons.
have [m Hm Hr] := IH Hx HL'.
exact: realised_child Hm Hr HL Hd.
Qed.

(* A literal on the path is realised. *)
Lemma onF_lit s x p k us : onF s x -> {subset genv n s x <= L} ->
  kind_at n x = KLit p k us ->
  let A := map (geval d0 F ski) (map (tsubst (genv n s x)) us) in
  if p then P k A else ~ P k A.
Proof.
move=> Hx HL; have [m Hm Hr] := onF_realised Hx HL.
rewrite /kind_at Hm; move: (skfree_sub Hm).
case: m Hm Hr => [[] [k' ts||| a b| a b| a b| a| a]] //= Hm Hr Hts [<- <- <-] /=.
all: have Ets : [seq geval d0 F ski i | i <- [seq tsubst (genv n s x) i | i <- ts]] =
                map (teval d0 F (ev s x)) ts.
all: try by rewrite -map_comp; apply/eq_in_map => t /(allP Hts) Ht /=; rewrite tsubst_eval.
all: by rewrite Ets.
Qed.

(* A literal whose atom has the value of its polarity is realised. *)
Lemma lit_realised s z p k us : kind_at n z = KLit p k us ->
  let A := map (geval d0 F ski) (map (tsubst (genv n s z)) us) in
  (if p then P k A else ~ P k A) ->
  exists2 m, sub n z = Some m & realised m (ev s z).
Proof.
rewrite /kind_at; case Hm: (sub n z) => [m|] //; move: (skfree_sub Hm).
case: m Hm => [[] [k' ts||| a b| a b| a b| a| a]] //= Hm Hts [<- <- <-] /= H.
all: eexists; first by []; rewrite /realised /=.
all: have Ets : [seq geval d0 F ski i | i <- [seq tsubst (genv n s z) i | i <- ts]] =
                map (teval d0 F (ev s z)) ts.
all: try by rewrite -map_comp; apply/eq_in_map => t /(allP Hts) Ht /=; rewrite tsubst_eval.
all: by rewrite -Ets.
Qed.

(* One step up: a node that [upstep] allows is realised when its child
   is. *)
Lemma upstep_realised s w d m m' : sub n w = Some m -> upstep m d ->
  sub n (rcons w d) = Some m' -> realised m' (ev s (rcons w d)) -> realised m (ev s w).
Proof.
move=> Hm Hu; rewrite sub_rcons Hm /=.
have Hg : ev s (rcons w d) = map (geval d0 F ski) (estep n s w (envs n s w)).2.
  by rewrite /evf /genv envs_rcons.
rewrite Hg /estep /kind_at Hm -/(genv n s w) -/(evf d0 F n ski s w) {Hg}.
case: m Hm Hu => [[] [k ts||| a b| a b| a b| a| a]] //= Hm.
all: rewrite /realised /evf /genv /=.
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
  {in path, forall e, onF e.2 e.1} -> has (cov n sy pre d) path -> stepF sy pre d.
Proof.
move=> Hpath /hasP[[p sp] /Hpath /= Hp /andP[/eqP Hpre /eqP Hg]].
move: Hp; rewrite /onF -(cat_take_drop (size (rcons pre d)) p) Hpre.
by move=> /onw_cat /onw_rcons [_]; rewrite (@stepF_ext _ sy).
Qed.

(* A lemma is sound: when the instance [(x, s)] and the entry [e] are
   on the path, [lemok] cannot hold. *)
Lemma lemok_onF e x s j z : lemok n o e x s j z -> onF s x ->
  {subset genv n s x <= L} -> onF e.2 e.1 -> False.
Proof.
rewrite /lemok; case Ex: (kind_at n x) => [p k us||||||] //.
case Ez: (kind_at n z) => [q l vs||||||] //.
set b := take j z; set ob := b \in o.
case Eb: (kind_at n b) => [||||c0 c1||]; rewrite ?andbF ?andFb //=.
move=> /andP[/andP[/andP[/andP[/andP[/andP[/eqP Hq /eqP Hl] /eqP Hxz] _] /eqP Hdir] Hpref] Hup].
move=> Hx HLx He.
have Hlit := onF_lit Hx HLx Ex; rewrite /= Hxz -Hl -Hq in Hlit.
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
  by rewrite /evf /genv envs_rcons /estep Eb.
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
  onF sy (pre ++ y) \/ exists2 e, e \in isibs n path sy pre y & onF e.2 e.1.
Proof.
elim: y pre => [|d y IH] pre; first by rewrite cats0; left.
rewrite -cat_rcons => Hsub Hpre Hpath /=.
have Hd : child (kind_at n pre) d.
  move: Hsub; rewrite sub_cat sub_rcons /kind_at.
  by case: (sub n pre) => //= m; case: (child _ d).
have Hstep : stepF sy pre d -> onF sy (rcons pre d) by move=> H; apply/onF_rcons.
have Hnext : onF sy (rcons pre d) -> onF sy (rcons pre d ++ y) \/
    exists2 e, e \in isibs n path sy (rcons pre d) y & onF e.2 e.1.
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
  (forall t path x s, fcheck_el n o path x s t -> {subset fsk_el n path x s t <= L} ->
     {in path, forall e, onF e.2 e.1} -> ~ onF s x) /\
  (forall ts path xs, fcheck_all n o path xs ts -> {subset fsk_all n path xs ts <= L} ->
     {in path, forall e, onF e.2 e.1} -> ~ exists2 e, e \in xs & onF e.2 e.1).
Proof.
apply: fcert_fcerts_ind =>
  [|y sy ts IH|d t IH|t0 IH0 t1 IH1|d t IH|u t IH|t IH|i j z||t IHt ts IHts] path /=.
- move=> x s Hk HL _ /onF_realised /(_ HL) [m Hm Hr]; move: Hk.
  rewrite /kind_at Hm; case: m {Hm} Hr => [[] [k ts||| a b| a b| a b| a| a]] //=.
  by move=> H _; apply: H.
- move=> x s; case Ex: (kind_at n x) => [p k us||||||] //.
  case Ey: (kind_at n y) => [q l vs||||||] //.
  move=> /andP[/andP[/andP[/eqP Hq /eqP Hl] /eqP Hxy] Hts] HL Hpath Hx.
  have HLx : {subset genv n s x <= L} by move=> v Hv; apply: HL; rewrite mem_cat Hv.
  have HLy : {subset genv n sy y <= L}.
    by move=> v Hv; apply: HL; rewrite mem_cat orbC mem_cat Hv.
  have HLts : {subset fsk_all n ((x, s) :: path) (isibs n ((x, s) :: path) sy [::] y) ts <= L}.
    by move=> v Hv; apply: HL; rewrite !mem_cat Hv !orbT.
  have Hpath' : {in (x, s) :: path, forall e, onF e.2 e.1}.
    by move=> e; rewrite inE => /orP[/eqP->|/Hpath].
  have Hsub : sub n ([::] ++ y) by move: Ey; rewrite /kind_at; case: (sub n y).
  case: (isibs_on Hsub (I : onF sy [::]) Hpath') => [/= Hy|]; last exact: IH Hts HLts Hpath'.
  move: (onF_lit Hx HLx Ex) (onF_lit Hy HLy Ey); rewrite /= Hxy Hq Hl.
  by case: (p) => /= H1 H2; [apply: H2|apply: H1].
- move=> x s; case Ex: (kind_at n x) => [||| c0 c1 | c0 c1 | c | c] // Ht HL Hpath Hx.
  by apply: IH Ht HL Hpath _; apply/onF_rcons; rewrite /stepF Ex.
- move=> x s; case Ex: (kind_at n x) => [|||| c0 c1 | c | c] // /andP[Ht0 Ht1] HL Hpath Hx.
  have HL0 : {subset fsk_el n path (rcons x false) s t0 <= L}.
    by move=> v Hv; apply: HL; rewrite mem_cat Hv.
  have HL1 : {subset fsk_el n path (rcons x true) s t1 <= L}.
    by move=> v Hv; apply: HL; rewrite mem_cat Hv orbT.
  have [Hd|Hd] := classic (stepF s x false).
    by apply: IH0 Ht0 HL0 Hpath _; apply/onF_rcons.
  by apply: IH1 Ht1 HL1 Hpath _; apply/onF_rcons; split => //; apply: stepF_beta Ex Hd.
- move=> x s; case Ex: (kind_at n x) => [|||| c0 c1 | c | c] // /andP[Hcov Ht] HL Hpath Hx.
  have Hd := onF_cov Hpath Hcov.
  by apply: IH Ht HL Hpath _; apply/onF_rcons.
- move=> x s; case Ex: (kind_at n x) => [||||| c | c] // Ht HL Hpath Hx.
  apply: IH Ht HL Hpath _; apply/onF_rcons; split; first by apply/onF_cons.
  by rewrite /stepF Ex.
- move=> x s; case Ex: (kind_at n x) => [|||||| c] // Ht HL Hpath Hx.
  by apply: IH Ht HL Hpath _; apply/onF_rcons; rewrite /stepF Ex.
- move=> x s; case Ee: (drop i ((x, s) :: path)) => [//|e es] Hl HL Hpath Hx.
  have He : onF e.2 e.1.
    have : e \in (x, s) :: path by rewrite -(cat_take_drop i ((x, s) :: path)) Ee mem_cat inE eqxx orbT.
    by rewrite inE => /orP[/eqP->|/Hpath].
  exact: lemok_onF Hl Hx HL He.
- by case=> [|[]] // _ _ _ [].
- case=> //= -[x s] xs /andP[Ht Hts] HL Hpath [e].
  have HLt : {subset fsk_el n path x s t <= L} by move=> v Hv; apply: HL; rewrite mem_cat Hv.
  have HLts : {subset fsk_all n path xs ts <= L}.
    by move=> v Hv; apply: HL; rewrite mem_cat Hv orbT.
  rewrite inE => /orP[/eqP->|ein] He; first exact: IHt Ht HLt Hpath He.
  by apply: IHts Hts HLts Hpath _; exists e.
Qed.

End Path.

(* A checked first-order connection proof of [f] is true in every
   interpretation (any inhabited domain, any functions and predicates). *)
Theorem fcheck_sound f o t : fcheck f o t ->
  forall (D : Type) (d0 : D) (F : nat -> seq D -> D) (P : nat -> seq D -> Prop),
  holds d0 F P [::] f.
Proof.
move=> /andP[Hf Ht] D d0 F P; apply: NNPP => Hn.
set n := (false, f).
have [ski Hski] := witness (@Wsk_local D d0 F P n) (@Wsk_ex D d0 F P n) (fun=> d0)
  (fsk_el n [::] [::] [::] t).
have Hroot : realised d0 F P n [::] by [].
have [H _] := fcheck_onF o Hski Hf Hroot.
by apply: (H t [::] [::] [::] Ht).
Qed.

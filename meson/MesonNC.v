(* Classical non-clausal connection proofs checked by reflection.

   The calculus is Otten's non-clausal connection calculus (Otten,
   "A Non-clausal Connection Calculus", TABLEAUX 2011), read on the
   formula tree instead of the nested matrix: a node is a signed
   subformula, its position is the list of the directions from the root.
   With the positive representation, an alpha node (disjunction: two
   clauses of a matrix) is crossed by a path through both children, a
   beta node (conjunction: two elements of a clause) through one child.
   A literal (atom with polarity) is a leaf.

   The rules, on an element [x] of the clause to prove (positions) with
   the active path [path] (positions of literals):
   - [NTrue]: [x] is [True] (empty clause: axiom);
   - [NAlpha d]: [x] is an alpha node, prove its child [d]
     (decomposition: a clause of the matrix [x]);
   - [NBeta]: [x] is a beta node, prove both children (decomposition:
     the elements of the clause [x]);
   - [NConn y]: [x] is a literal, [y] a complementary literal:
     reduction and extension in one rule.  The new clause is the list of
     the siblings, at the beta nodes from the root to [y], of the
     direction towards [y], except where a literal of [x :: path] lies
     on that direction.  It is empty when [y] is on the path (reduction);
     for an extension clause C2 of Otten (Def. 8), it is a subset of the
     beta-clause of C2 with respect to [y]: the beta nodes above C2 are
     covered by a literal of the path.  It is proved with [x] added to
     the path.
   The start rule proves the root.  Copies of clauses are not needed in
   propositional logic (a copy is equal to its original).

   Soundness: for a boolean valuation that refutes the formula, the
   refuted children (one at each beta node) define a path whose literals
   are all false; a derivation shows that no element of its clause is on
   that path.  The start rule then contradicts.

   Interface: the formula tree ([node], [kind_at], [sub], [pref], also
   used by MesonIConn.v), the checker [ncheck] and its
   theorems [nmeson_sound_dec], [nmeson_dec] (used by tests/NonClausal.v). *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Meson Require Import MesonCore MesonLJ.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* A node: a polarity (true for 1, a hypothesis) and a subformula. *)
Definition node := (bool * form)%type.

Inductive kind :=
| KLit of bool & nat          (* a literal *)
| KTrue                       (* True with polarity 0, False with 1 *)
| KNone                       (* False with polarity 0, True with 1, FBool *)
| KAlpha of node & node
| KBeta of node & node.

Definition kind_of (n : node) : kind :=
  match n with
  | (p, FAtom k) => KLit p k
  | (false, FTop) | (true, FBot) => KTrue
  | (false, FAnd a b) => KBeta (false, a) (false, b)
  | (true, FAnd a b) => KAlpha (true, a) (true, b)
  | (false, FOr a b) => KAlpha (false, a) (false, b)
  | (true, FOr a b) => KBeta (true, a) (true, b)
  | (false, FImp a b) => KAlpha (true, a) (false, b)
  | (true, FImp a b) => KBeta (false, a) (true, b)
  | _ => KNone
  end.

Definition child (k : kind) (d : bool) : option node :=
  match k with
  | KAlpha c0 c1 | KBeta c0 c1 => Some (if d then c1 else c0)
  | _ => None
  end.

(* The node at position [x] below [n]. *)
Fixpoint sub (n : node) (x : seq bool) : option node :=
  if x is d :: x then obind (sub^~ x) (child (kind_of n) d) else Some n.

Definition kind_at n x := if sub n x is Some m then kind_of m else KNone.

(* [q] is a prefix of [p]. *)
Definition pref (q p : seq bool) := take (size q) p == q.

(* The extension clause of a connection to [y]: walking from [pre] to
   [pre ++ y], the siblings at the beta nodes not covered by [path]. *)
Fixpoint sibs n (path : seq (seq bool)) (pre y : seq bool) : seq (seq bool) :=
  if y is d :: y then
    let rest := sibs n path (rcons pre d) y in
    if kind_at n pre is KBeta _ _ then
      if has (pref (rcons pre d)) path then rest else rcons pre (~~ d) :: rest
    else rest
  else [::].

Inductive ncert :=
| NTrue
| NConn of seq bool & ncerts
| NAlpha of bool & ncert
| NBeta of ncert & ncert
with ncerts := NDone | NNext of ncert & ncerts.

Scheme ncert_ind2 := Induction for ncert Sort Prop
  with ncerts_ind2 := Induction for ncerts Sort Prop.
Combined Scheme ncert_ncerts_ind from ncert_ind2, ncerts_ind2.

Fixpoint ncheck_el n path (x : seq bool) (t : ncert) : bool :=
  match t with
  | NTrue => if kind_at n x is KTrue then true else false
  | NConn y ts =>
      if kind_at n x is KLit p k then
        if kind_at n y is KLit q l then
          (q == ~~ p) && (l == k) &&
          ncheck_all n (x :: path) (sibs n (x :: path) [::] y) ts
        else false
      else false
  | NAlpha d t =>
      if kind_at n x is KAlpha _ _ then ncheck_el n path (rcons x d) t else false
  | NBeta t0 t1 =>
      if kind_at n x is KBeta _ _ then
        ncheck_el n path (rcons x false) t0 && ncheck_el n path (rcons x true) t1
      else false
  end
with ncheck_all n path (xs : seq (seq bool)) (ts : ncerts) : bool :=
  match xs, ts with
  | [::], NDone => true
  | x :: xs, NNext t ts => ncheck_el n path x t && ncheck_all n path xs ts
  | _, _ => false
  end.

(* Start rule: prove the root, with polarity 0. *)
Definition ncheck f t := ncheck_el (false, f) [::] [::] t.

(* Paths in the formula tree. *)

(* The node at [x ++ y] is the node at [y] below the node at [x]. *)
Lemma sub_cat n x y : sub n (x ++ y) = obind (sub^~ y) (sub n x).
Proof. by elim: x n => //= d x IH n; case: (child _ d). Qed.

(* The node at [rcons x d] is the child [d] of the node at [x]. *)
Lemma sub_rcons n x d :
  sub n (rcons x d) = obind (fun m => child (kind_of m) d) (sub n x).
Proof.
by rewrite -cats1 sub_cat; case: (sub n x) => //= m; case: (child _ d).
Qed.

Section Path.

Variable v : nat -> bool.

Fixpoint beval f :=
  match f with
  | FAtom k => v k
  | FTop => true
  | FBot => false
  | FAnd a b => beval a && beval b
  | FOr a b => beval a || beval b
  | FImp a b => beval a ==> beval b
  | FBool a => beval a
  end.

(* A node is refuted when its formula has the value of its polarity. *)
Definition refuted (n : node) := beval n.2 == n.1.

(* The step from a node in direction [d] stays on the refuted path. *)
Definition step k d :=
  match k with
  | KAlpha _ _ => true
  | KBeta c0 _ => d == ~~ refuted c0
  | _ => false
  end.

(* The position [x] is on the path of [v]: at each beta node it goes to
   the first refuted child. *)
Fixpoint onv n x :=
  if x is d :: x then
    step (kind_of n) d && (if child (kind_of n) d is Some m then onv m x else false)
  else true.

(* Both children of a refuted alpha node are refuted. *)
Lemma refuted_alpha n c0 c1 :
  kind_of n = KAlpha c0 c1 -> refuted n -> refuted c0 && refuted c1.
Proof.
case: n => [[] [k|||a b|a b|a b|a]] //= [<- <-];
  by rewrite /refuted /=; case: (beval a); case: (beval b).
Qed.

(* One child of a refuted beta node is refuted. *)
Lemma refuted_beta n c0 c1 :
  kind_of n = KBeta c0 c1 -> refuted n -> refuted c0 || refuted c1.
Proof.
case: n => [[] [k|||a b|a b|a b|a]] //= [<- <-];
  by rewrite /refuted /=; case: (beval a); case: (beval b).
Qed.

(* The nodes on the path of a refuted node are refuted. *)
Lemma onv_refuted n x : refuted n -> onv n x -> exists2 m, sub n x = Some m & refuted m.
Proof.
elim: x n => [|d x IH] n Hn /=; first by exists n.
case E: (kind_of n) => [||| c0 c1 | c0 c1] //=.
  by apply: IH; case/andP: (refuted_alpha E Hn); case: d.
move=> /andP[Hd]; apply: IH; rewrite (eqP Hd); case: ifP => [/negbTE Hc0|/negbFE //].
by move: (refuted_beta E Hn); rewrite Hc0.
Qed.

(* A prefix of a position on the path of [v] is on it. *)
Lemma onv_cat n x y : onv n (x ++ y) -> onv n x.
Proof.
elim: x n => //= d x IH n /andP[-> /=].
by case: (child _ d) => // m /IH.
Qed.

(* [rcons x d] is on the path of [v] when [x] is and the step [d] from it is. *)
Lemma onv_rcons n x d : onv n (rcons x d) = onv n x && step (kind_at n x) d.
Proof.
elim: x n => [|e x IH] n /=.
  by rewrite /kind_at /=; case: (kind_of n) => //= *; rewrite !andbT.
rewrite /kind_at /= -andbA; congr (_ && _).
by case: (child _ e) => [m|//]; rewrite IH.
Qed.

(* A literal of the path covers the direction it lies in. *)
Lemma onv_pref n path pre d :
  {in path, forall p, onv n p} -> has (pref (rcons pre d)) path ->
  step (kind_at n pre) d.
Proof.
move=> Hpath /hasP[p /Hpath Hp /eqP Hpre].
move: Hp; rewrite -(cat_take_drop (size (rcons pre d)) p) Hpre.
by move=> /onv_cat; rewrite onv_rcons => /andP[].
Qed.

(* Walking from [pre] to [pre ++ y], the path of [v] reaches [pre ++ y]
   or one of the siblings collected. *)
Lemma sibs_on n path pre y :
  sub n (pre ++ y) -> onv n pre -> {in path, forall p, onv n p} ->
  onv n (pre ++ y) \/ exists2 s, s \in sibs n path pre y & onv n s.
Proof.
elim: y pre => [|d y IH] pre; first by rewrite cats0; left.
rewrite -cat_rcons => Hsub Hpre Hpath /=.
have Hd : child (kind_at n pre) d.
  move: Hsub; rewrite sub_cat sub_rcons /kind_at.
  by case: (sub n pre) => //= m; case: (child _ d).
have Hstep : step (kind_at n pre) d -> onv n (rcons pre d).
  by rewrite onv_rcons Hpre.
have Hnext : onv n (rcons pre d) ->
    onv n (rcons pre d ++ y) \/ exists2 s, s \in sibs n path (rcons pre d) y & onv n s.
  by move=> H; apply: IH.
case E: (kind_at n pre) Hd Hstep => [||| c0 c1 | c0 c1] // _ Hstep.
  by apply: Hnext; apply: Hstep.
have [Hcov|Hncov] := boolP (has _ path).
  by apply: Hnext; apply: Hstep; rewrite -E; apply: onv_pref Hcov.
have [Hon|Hoff] := boolP (onv n (rcons pre d)).
  by case: (Hnext Hon) => [|[s sin Hs]]; [left|right; exists s; rewrite // inE sin orbT].
right; exists (rcons pre (~~ d)); first by rewrite inE eqxx.
move: Hoff; rewrite !onv_rcons Hpre E /=.
by case: (refuted c0); case: (d).
Qed.

(* A literal on the path of a refuted node is false. *)
Lemma onv_lit n x p k : refuted n -> onv n x -> kind_at n x = KLit p k -> v k = p.
Proof.
move=> Hn /(onv_refuted Hn) [m Hm]; rewrite /kind_at Hm /refuted.
by case: m {Hm} => [[] [k'|||a b|a b|a b|a]] //= /eqP H [<- <-].
Qed.

(* The invariant: if the root is refuted, a derivation of an element
   (a clause) whose path is on the path of [v] has no element on it. *)
Lemma ncheck_onv n : refuted n ->
  (forall t path x, ncheck_el n path x t ->
     {in path, forall p, onv n p} -> onv n x -> False) /\
  (forall ts path xs, ncheck_all n path xs ts ->
     {in path, forall p, onv n p} -> (exists2 x, x \in xs & onv n x) -> False).
Proof.
move=> Hn; apply: ncert_ncerts_ind => [|y ts IH|d t IH|t0 IH0 t1 IH1||t IHt ts IHts] path x /=.
- move=> Hk _ /(onv_refuted Hn) [m Hm]; move: Hk; rewrite /kind_at Hm.
  by case: m {Hm} => [[] []].
- case Ex: (kind_at n x) => [p k||||] //.
  case Ey: (kind_at n y) => [q l||||] // /andP[/andP[/eqP Hq /eqP Hl] Hts] Hpath Hx.
  have Hpath' : {in x :: path, forall p, onv n p}.
    by move=> s; rewrite inE => /orP[/eqP->|/Hpath].
  have Hsub : sub n ([::] ++ y) by move: Ey; rewrite /kind_at; case: (sub n y).
  case: (sibs_on Hsub isT Hpath') => [/= Hy|]; last exact: IH Hts Hpath'.
  move: (onv_lit Hn Hx Ex) (onv_lit Hn Hy Ey); rewrite Hq Hl => ->.
  by case: (p).
- case Ex: (kind_at n x) => [||| c0 c1 | c0 c1] // Ht Hpath Hx.
  by apply: IH Ht Hpath _; rewrite onv_rcons Hx Ex.
- case Ex: (kind_at n x) => [|||| c0 c1] // /andP[Ht0 Ht1] Hpath Hx.
  have Hon : onv n (rcons x (~~ refuted c0)) by rewrite onv_rcons Hx Ex /=.
  move: Hon; case: (refuted c0) => /= Hon; [exact: IH0 Ht0 Hpath Hon|exact: IH1 Ht1 Hpath Hon].
- by case: x => // _ _ [].
- case: x => //= x xs /andP[Ht Hts] Hpath [s].
  rewrite inE => /orP[/eqP->|sin] Hs; first exact: IHt Ht Hpath Hs.
  by apply: IHts Hts Hpath _; exists s.
Qed.

(* A checked non-clausal proof is valid for every boolean valuation. *)
Lemma ncheck_beval f t : ncheck f t -> beval f.
Proof.
move=> Ht; apply/negPn/negP => Hf.
have Hn : refuted (false, f) by rewrite /refuted /= (negbTE Hf).
by case: (ncheck_onv Hn) => /(_ t [::] [::] Ht) H _; apply: H.
Qed.

End Path.

(* From boolean valuations to propositions. *)

(* One more than the largest atom of a formula. *)
Fixpoint fbound f :=
  match f with
  | FAtom k => k.+1
  | FAnd a b | FOr a b | FImp a b => maxn (fbound a) (fbound b)
  | FBool a => fbound a
  | _ => 0
  end.

Section Transfer.

Variables (env : seq Prop) (benv : seq bool).
Hypothesis atom_dec : forall k, atom env benv k \/ ~ atom env benv k.

Local Notation atom := (atom env benv).

(* Decided atoms below [N] have a boolean valuation. *)
Lemma ex_val N : exists v : nat -> bool, forall k, k < N -> (v k <-> atom k).
Proof.
elim: N => [|N [v Hv]]; first by exists (fun=> false).
have [HN|HN] := atom_dec N.
- exists (fun k => (k == N) || v k) => k; rewrite ltnS leq_eqVlt.
  by case: eqP => [->|_] /= HkN; [split|apply: Hv].
- exists (fun k => (k != N) && v k) => k; rewrite ltnS leq_eqVlt.
  by case: eqP => [->|_] /= HkN; [split|apply: Hv].
Qed.

(* A valuation that agrees with the atoms gives the meaning of a formula. *)
Lemma asem_beval (v : nat -> bool) f : (forall k, k < fbound f -> (v k <-> atom k)) ->
  asem env benv f <-> beval v f.
Proof.
elim: f => [k|||a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa] //= Hv.
  by apply: iff_sym; apply: Hv.
all: have /IHa {}IHa : forall k, k < fbound a -> (v k <-> atom k)
  by move=> k Hk; apply: Hv; rewrite leq_max Hk.
all: have /IHb {}IHb : forall k, k < fbound b -> (v k <-> atom k)
  by move=> k Hk; apply: Hv; rewrite leq_max Hk orbT.
- by split=> [[/IHa-> /IHb->]|/andP[/IHa ? /IHb ?]].
- by split=> [[/IHa->|/IHb->]|/orP[/IHa ?|/IHb ?]]; rewrite ?orbT //; [left|right].
- by split=> [H|/implyP H /IHa /H /IHb //]; apply/implyP => /IHa /H /IHb.
Qed.

End Transfer.

(* The theorems of the tactic take their environments explicitly. *)
Unset Implicit Arguments.

(* Soundness of the non-clausal checker when the atoms are decided. *)
Theorem nmeson_sound_dec env benv
    (atom_dec : forall k, atom env benv k \/ ~ atom env benv k) f t :
  ncheck (flat false f) t = true -> fsem env benv f.
Proof.
move=> /ncheck_beval Hf; have [v Hv] := ex_val atom_dec (fbound (flat false f)).
by apply/fsem_sem/asem_flat/(asem_beval Hv).
Qed.

(* Decided propositions, any booleans: no axiom. *)
Theorem nmeson_dec env benv (Henv : all_dec env) f t :
  ncheck (flat false f) t = true -> fsem env benv f.
Proof. by apply: nmeson_sound_dec; apply: all_dec_atom. Qed.

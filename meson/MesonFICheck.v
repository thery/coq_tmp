(* Intuitionistic first-order non-clausal connection proofs, checked by
   reflection (step 3 of FO-CHECK.md): the checker [ficheck] of the
   certificates of nanoi (Otten's nanoCoP-i), and its soundness for
   Kripke models with cumulative domains.

   The walk is that of MesonFCheck.v (formula tree, γ and δ nodes,
   instances, [isibs] with covering), with the prefixes of MesonIConn.v
   (nanoCoP-i, Otten, ARQNL 2016, Table 1): an implication and a ∀ with
   polarity 0 give a prefix constant, an implication and a ∀ with
   polarity 1 a prefix variable.

   Ground prefixes are named by objects.  The certificate carries a table
   of objects; object [j] is a key [(q, e, w)]: a node [q] (an implication
   or a ∀ with polarity 0: a prefix constant; a ∃ with polarity 1 or a ∀
   with polarity 0: a Skolem term), the values [e] of the quantifiers
   above [q] (innermost first) and the ground prefix [w] at [q] (the
   object of its last constant, [None] for the empty prefix).  A ground
   term ([gterm]) is a function symbol applied to ground terms or an
   object [GObj j] (a Skolem term).  The keys refer to earlier objects
   only, so the table is a DAG and its terms stay small.  A ground prefix
   is an initial part of another ([anc]) when its object is met going
   up the second one's chain of last constants.

   A clause element is an instance [(x, s)]: [s] gives the γ nodes above
   [x] a ground term and the prefix variables above [x] a ground prefix,
   by position.  [state s x] walks from the root to [x]: the values of
   the quantifiers and the ground prefix there, or [None] when the
   instance is not admissible: a prefix variable that does not extend the
   prefix, a γ value outside the domain of its prefix (Otten's domain
   condition: the prefix of each Skolem term in it is an initial part of
   the prefix of the γ node), or an object missing from the table.

   The rules are those of MesonFCheck.v ([FIGamma] also gives the value
   of the prefix variable of a ∀ with polarity 1, [FIBeta] that of an
   implication with polarity 1); a connection needs equal ground atoms
   and the prefix of the literal with polarity 1 an initial part of the
   other one's.  The extension clause has no stop rule (nanoi has no
   step into a one-clause matrix).  nanoi's lemmas are expanded by the
   translation.

   Soundness: in a Kripke model (preorder [le], cumulative non-empty
   domains [dom], functions [F] closed in each domain, monotone
   predicates [P]) whose world [w0] does not force the formula, each
   object gets an element and a world (lemma [witness] of MesonFTerm.v,
   with [classic] to decide if a witness is needed): the witness world of
   the prefix constant and the witness element of the Skolem term, when
   the node is realised at its prefix.  At each beta node the path takes
   the first child that is realised; all the literals of the path are
   realised, and a connection would give a world that forces an atom and
   one above it that does not.  The one-world model gives the meaning of
   the formula in Prop ([ficheck_holds]). *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From HB Require Import structures.
From Stdlib Require Import Classical_Prop.
From Meson Require Import MesonFTerm MesonFCheck.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* Ground terms: the default element (out-of-range variables), a function
   symbol applied to ground terms, an object of the table. *)
Inductive gterm :=
| GDef
| GFun of nat & seq gterm
| GObj of nat.

Section GTermInd.

Variable Pg : gterm -> Prop.

Definition all_Pg (ts : seq gterm) := foldr (fun t A => Pg t /\ A) True ts.

Hypotheses (HD : Pg GDef) (HF : forall f ts, all_Pg ts -> Pg (GFun f ts))
  (HO : forall j, Pg (GObj j)).

Fixpoint gterm_ind' t : Pg t :=
  let fix args ts : all_Pg ts :=
    if ts is u :: us then conj (gterm_ind' u) (args us) else I in
  match t with
  | GDef => HD
  | GFun f ts => HF f (args ts)
  | GObj j => HO j
  end.

End GTermInd.

Fixpoint genc t : GenTree.tree nat :=
  match t with
  | GDef => GenTree.Node 0 [::]
  | GFun f ts => GenTree.Node 1 (GenTree.Leaf f :: map genc ts)
  | GObj j => GenTree.Node 2 [:: GenTree.Leaf j]
  end.

Lemma genc_inj : injective genc.
Proof.
have Hmap ts us : all_Pg (fun t => forall u, genc t = genc u -> t = u) ts ->
    map genc ts = map genc us -> ts = us.
  elim: ts us => [|t ts IH] [|u us] //= [Ht Hts] [] /Ht -> /(IH _ Hts) -> //.
elim/gterm_ind' => [|f ts IH|i] [|g us|j] //=.
- by case=> -> /(Hmap _ _ IH) ->.
- by case=> ->.
Qed.

HB.instance Definition _ := Equality.copy gterm (inj_type genc_inj).

(* The objects of a ground term are below [j]. *)
Fixpoint grefs_lt j t :=
  match t with
  | GDef => true
  | GFun _ ts => all (grefs_lt j) ts
  | GObj i => i < j
  end.

(* [gsubst e t]: the variable [i] of [t] replaced by the element [i] of [e]. *)
Fixpoint gsubst (e : seq gterm) t :=
  match t with
  | TVar i => nth GDef e i
  | TFun f ts => GFun f (map (gsubst e) ts)
  | TSk _ _ => GDef
  end.

(* A key: a node, the values of the quantifiers above it, its ground
   prefix. *)
Definition okey := (pos * seq gterm * option nat)%type.

(* An instance: the values of the γ nodes and of the prefix variables, by
   position. *)
Definition isubst := seq (pos * (gterm * option nat)).

Definition ilook (s : isubst) (q : pos) : gterm * option nat :=
  if [seq e <- s | e.1 == q] is e :: _ then e.2 else (GDef, None).

(* The state at a node: the values of the quantifiers above it, its
   ground prefix. *)
Definition state := option (seq gterm * option nat).

Section Check.

Variables (objs : seq okey) (n : node).

Definition key j : okey := nth ([::], [::], None) objs j.

(* The ground prefix at the node of the object [j]. *)
Definition oprev j := (key j).2.

(* An object is well formed when its key refers to earlier objects. *)
Definition wf_obj j :=
  all (grefs_lt j) (key j).1.2 && (if oprev j is Some i then i < j else true).

(* [anc a b]: the ground prefix [a] is an initial part of [b]. *)
Fixpoint ancf k (a b : option nat) : bool :=
  (b == a) ||
  if k is k.+1 then
    if b is Some j then (j < size objs) && ancf k a (oprev j) else false
  else false.

Definition anc a b := ancf (size objs) a b.

(* The prefix of the domain of a Skolem term: that of its node for a ∃,
   its own constant for a ∀. *)
Definition domref j :=
  if sub n (key j).1.1 is Some (true, QEx _) then oprev j else Some j.

(* Domain condition: a ground term built from Skolem terms whose prefixes
   are initial parts of [w]. *)
Fixpoint dok (w : option nat) (u : gterm) : bool :=
  match u with
  | GDef => false
  | GFun _ us => all (dok w) us
  | GObj j => (j < size objs) && anc (domref j) w
  end.

(* The object of a key, [size objs] if there is none. *)
Definition fobj (k : okey) := index k objs.

(* One step down from the node at [x]. *)
Definition estep (s : isubst) (x : pos) (c : seq gterm * option nat) : state :=
  let: (e, w) := c in
  let j := fobj (x, e, w) in
  match sub n x with
  | Some (true, QAll _) =>
      let: (u, v) := ilook s x in if anc w v && dok v u then Some (u :: e, v) else None
  | Some (false, QEx _) =>
      let u := (ilook s x).1 in if dok w u then Some (u :: e, w) else None
  | Some (true, QEx _) => if j < size objs then Some (GObj j :: e, w) else None
  | Some (false, QAll _) => if j < size objs then Some (GObj j :: e, Some j) else None
  | Some (false, QImp _ _) => if j < size objs then Some (e, Some j) else None
  | Some (true, QImp _ _) =>
      let v := (ilook s x).2 in if anc w v then Some (e, v) else None
  | _ => Some c
  end.

Fixpoint stw s pre x (c : state) : state :=
  if x is d :: x then stw s (rcons pre d) x (obind (estep s pre) c) else c.

Definition stat s x := stw s [::] x (Some ([::], None)).

(* A literal [e] of the path lies in the direction [d] from [pre], with
   the state of the instance [sy] there. *)
Definition icov (sy : isubst) (pre : pos) (d : bool) (e : pos * isubst) :=
  pref (rcons pre d) e.1 && (stat e.2 (rcons pre d) == stat sy (rcons pre d)).

(* The extension clause of a connection to the instance [(y, sy)]. *)
Fixpoint iisibs (path : seq (pos * isubst)) (sy : isubst) (pre y : pos) :=
  if y is d :: y then
    let rest := iisibs path sy (rcons pre d) y in
    if kind_at n pre is KBeta _ _ then
      if has (icov sy pre d) path then rest else (rcons pre (~~ d), sy) :: rest
    else rest
  else [::].

End Check.

Inductive ficert :=
| FITrue
| FIConn of pos & isubst & ficerts
| FIAlpha of bool & ficert
| FIBeta of option nat & ficert & ficert
| FIGamma of gterm & option nat & ficert
| FIDelta of ficert
with ficerts := FIDone | FINext of ficert & ficerts.

Scheme ficert_ind2 := Induction for ficert Sort Prop
  with ficerts_ind2 := Induction for ficerts Sort Prop.
Combined Scheme ficert_ficerts_ind from ficert_ind2, ficerts_ind2.

Section Walk.

Variables (objs : seq okey) (n : node).

(* [fic_el path x s t]: [t] proves the instance [(x, s)] with the path
   [path]. *)
Fixpoint fic_el path (x : pos) (s : isubst) (t : ficert) : bool :=
  match t with
  | FITrue => if kind_at n x is KTrue then stat objs n s x != None else false
  | FIConn y sy ts =>
      if kind_at n x is KLit p k us then
        if kind_at n y is KLit q l vs then
          if stat objs n s x is Some (ex, wx) then
            if stat objs n sy y is Some (ey, wy) then
              (q == ~~ p) && (l == k) &&
              (map (gsubst ex) us == map (gsubst ey) vs) &&
              (if p then anc objs wx wy else anc objs wy wx) &&
              fic_all ((x, s) :: path) (iisibs objs n ((x, s) :: path) sy [::] y) ts
            else false
          else false
        else false
      else false
  | FIAlpha d t =>
      if kind_at n x is KAlpha _ _ then fic_el path (rcons x d) s t else false
  | FIBeta v t0 t1 =>
      if kind_at n x is KBeta _ _ then
        let s' := (x, (GDef, v)) :: s in
        fic_el path (rcons x false) s' t0 && fic_el path (rcons x true) s' t1
      else false
  | FIGamma u v t =>
      if kind_at n x is KGamma _ then fic_el path (rcons x false) ((x, (u, v)) :: s) t
      else false
  | FIDelta t =>
      if kind_at n x is KDelta _ then fic_el path (rcons x false) s t else false
  end
with fic_all path (xs : seq (pos * isubst)) (ts : ficerts) : bool :=
  match xs, ts with
  | [::], FIDone => true
  | (x, s) :: xs, FINext t ts => fic_el path x s t && fic_all path xs ts
  | _, _ => false
  end.

End Walk.

(* Start rule: prove the root, with polarity 0, the empty prefix. *)
Definition ficheck f (c : seq okey * ficert) :=
  fskfree f && all (wf_obj c.1) (iota 0 (size c.1)) &&
  fic_el c.1 (false, f) [::] [::] [::] c.2.

(* States. *)
Section States.

Variables (objs : seq okey) (n : node).

Lemma stw_rcons s pre x d c :
  stw objs n s pre (rcons x d) c = obind (estep objs n s (pre ++ x)) (stw objs n s pre x c).
Proof. by elim: x pre c => [|e x IH] pre c /=; rewrite ?cats0 // IH -cat_rcons. Qed.

Lemma stat_rcons s x d :
  stat objs n s (rcons x d) = obind (estep objs n s x) (stat objs n s x).
Proof. by rewrite /stat stw_rcons. Qed.

Lemma ilook_cons s q v r : size r < size q -> ilook ((q, v) :: s) r = ilook s r.
Proof. by move=> Hr; rewrite /ilook /=; case: eqP => // Eq; move: Hr; rewrite Eq ltnn. Qed.

(* A state only reads the values of the positions above. *)
Lemma stw_ext s s' pre x c :
  (forall r, size r < size (pre ++ x) -> ilook s r = ilook s' r) ->
  stw objs n s pre x c = stw objs n s' pre x c.
Proof.
elim: x pre c => //= d x IH pre c Hs; rewrite -cat_rcons in Hs; rewrite IH //.
congr stw; case: c => // -[e w] /=; rewrite /estep Hs //.
by rewrite size_cat size_rcons addSn ltnS leq_addr.
Qed.

Lemma stat_ext s s' x :
  (forall r, size r < size x -> ilook s r = ilook s' r) -> stat objs n s x = stat objs n s' x.
Proof. by move=> H; apply: stw_ext => r; apply: H. Qed.

(* Giving a value at [x] does not change the state at [x]. *)
Lemma stat_cons s x v : stat objs n ((x, v) :: s) x = stat objs n s x.
Proof. by apply: stat_ext => r Hr; apply: ilook_cons. Qed.

(* A state that exists exists above. *)
Lemma stat_rcons_some s x d :
  stat objs n s (rcons x d) != None -> stat objs n s x != None.
Proof. by rewrite stat_rcons; case: (stat _ _ _ _). Qed.

Lemma stat_cat_some s x y : stat objs n s (x ++ y) != None -> stat objs n s x != None.
Proof.
elim/last_ind: y => [|y d IH]; first by rewrite cats0.
by rewrite -rcons_cat => /stat_rcons_some.
Qed.

(* Both children of a node have the same state. *)
Lemma stat_rcons_neg s x d :
  stat objs n s (rcons x (~~ d)) = stat objs n s (rcons x d).
Proof. by rewrite !stat_rcons. Qed.

End States.

(* Kripke semantics with cumulative domains, in Prop. *)
Section Kripke.

Variables (D : Type) (d0 : D) (F : nat -> seq D -> D).
Variables (W : Type) (le : W -> W -> Prop) (dom : W -> D -> Prop).
Variable (P : nat -> seq D -> W -> Prop).

Fixpoint forces (w : W) (e : seq D) (f : fform) : Prop :=
  match f with
  | QAtom k ts => P k (map (teval d0 F e) ts) w
  | QTop => True
  | QBot => False
  | QAnd a b => forces w e a /\ forces w e b
  | QOr a b => forces w e a \/ forces w e b
  | QImp a b => forall w', le w w' -> forces w' e a -> forces w' e b
  | QAll a => forall w', le w w' -> forall d, dom w' d -> forces w' (d :: e) a
  | QEx a => exists2 d, dom w d & forces w (d :: e) a
  end.

(* The elements of [ds] are in the domain of [w]. *)
Definition all_dom w (ds : seq D) := foldr (fun d A => dom w d /\ A) True ds.

(* A node is realised in a world: forced for polarity 1, not forced for
   polarity 0. *)
Definition realisedK (m : node) w e := if m.1 then forces w e m.2 else ~ forces w e m.2.

Section Model.

Hypotheses (le_refl : forall w, le w w)
  (le_trans : forall w1 w2 w3, le w1 w2 -> le w2 w3 -> le w1 w3)
  (dom_mono : forall w w' d, le w w' -> dom w d -> dom w' d)
  (dom_ne : forall w, exists d, dom w d)
  (F_dom : forall w g ds, all_dom w ds -> dom w (F g ds))
  (P_mono : forall k ds w w', le w w' -> P k ds w -> P k ds w').

Variables (objs : seq okey) (n : node) (w0 : W).

(* An interpretation of the objects: an element and a world each. *)
Definition wd (f : nat -> D * W) (w : option nat) := if w is Some j then (f j).2 else w0.

Fixpoint geval (f : nat -> D * W) t :=
  match t with
  | GDef => d0
  | GFun g ts => F g (map (geval f) ts)
  | GObj j => (f j).1
  end.

(* The world and the values at the node of the object [j]. *)
Definition wkey f j := wd f (oprev objs j).
Definition ekey f j := map (geval f) (key objs j).1.2.

(* The witness property of an object with value [v], its node [m] being
   realised in [w] with the values [E]. *)
Definition Wkind (m : option node) w E (v : D * W) : Prop :=
  match m with
  | Some (false, QImp a b) => ~ forces w E (QImp a b) -> forces v.2 E a /\ ~ forces v.2 E b
  | Some (false, QAll a) => ~ forces w E (QAll a) -> ~ forces v.2 (v.1 :: E) a
  | Some (true, QEx a) => forces w E (QEx a) -> forces w (v.1 :: E) a
  | _ => True
  end.

(* The world of an object is above its prefix, its element in the
   domain of its prefix, and they are witnesses. *)
Definition Wobj (f : nat -> D * W) (j : nat) : Prop :=
  wf_obj objs j ->
  le (wkey f j) (f j).2 /\ dom (wd f (domref objs n j)) (f j).1 /\
  Wkind (sub n (key objs j).1.1) (wkey f j) (ekey f j) (f j).

Lemma geval_local f g j u : (forall i, i < j -> f i = g i) -> grefs_lt j u ->
  geval f u = geval g u.
Proof.
move=> Hfg; elim/gterm_ind': u => [//|h ts IH|i /= /Hfg -> //] /= Hts.
congr F; elim: ts IH Hts => //= u ts IHts [Hu Hus] /andP[Hu' Hts].
by rewrite Hu // IHts.
Qed.

Lemma Wobj_local f g j : (forall i, i < j -> f i = g i) -> f j = g j ->
  Wobj f j -> Wobj g j.
Proof.
move=> Hfg Hj HW Hwf; have /andP[/allP He Hp] := Hwf.
have Hk : wkey f j = wkey g j.
  by rewrite /wkey; case: (oprev objs j) Hp => //= i Hi; rewrite Hfg.
have He' : ekey f j = ekey g j.
  by apply/eq_in_map => u /He; apply: geval_local.
have Hd : wd f (domref objs n j) = wd g (domref objs n j).
  have [->|->] : domref objs n j = oprev objs j \/ domref objs n j = Some j.
  - by rewrite /domref; case: (sub _ _) => [[[] []]|]; auto.
  - exact: Hk.
  - by rewrite /= Hj.
by rewrite -Hk -He' -Hj -Hd; apply: HW.
Qed.

Lemma Wobj_ex f j : exists v, Wobj (fun i => if i == j then v else f i) j.
Proof.
case Hwf: (wf_obj objs j); last by exists (d0, w0); rewrite /Wobj Hwf.
have /andP[/allP He Hp] := Hwf.
set g := fun v i => if i == j then v else f i.
have Hk v : wkey (g v) j = wkey f j.
  by rewrite /wkey /g; case: (oprev objs j) Hp => //= i Hi; rewrite (ltn_eqF Hi).
have Hek v : ekey (g v) j = ekey f j.
  apply/eq_in_map => u /He; apply: geval_local => i Hi.
  by rewrite /g (ltn_eqF Hi).
set w' := wkey f j; set E := ekey f j.
have Hdr v : wd (g v) (domref objs n j) =
    if sub n (key objs j).1.1 is Some (true, QEx _) then w' else v.2.
  rewrite /domref; case: (sub n (key objs j).1.1) => [[[] []]|].
  all: try by move=> *; rewrite /= /g eqxx.
  by move=> _; apply: Hk.
suff [v [H1 [H2 H3]]] : exists v : D * W, le w' v.2 /\
    dom (if sub n (key objs j).1.1 is Some (true, QEx _) then w' else v.2) v.1 /\
    Wkind (sub n (key objs j).1.1) w' E v.
  by exists v => _; rewrite -/(g v) Hk Hek Hdr /g eqxx.
have [d Hd] := dom_ne w'.
case Es: (sub n (key objs j).1.1) => [[p m]|]; last by exists (d, w').
case: p m Es => [] [k ts||| a b| a b| a b| a| a] Es /=; try by exists (d, w').
- (* ∃ with polarity 1: the witness of the ∃ when it is forced *)
  have [[d' Hd' Hf]|Hn] := classic (exists2 d, dom w' d & forces w' (d :: E) a).
    by exists (d', w').
  by exists (d, w'); do 2!split=> //.
- (* ⇒ with polarity 0: a world above that forces [a] and not [b] *)
  have [Hf|Hn] := classic (forall w'', le w' w'' -> forces w'' E a -> forces w'' E b).
    by exists (d, w'); do 2!split=> //.
  have [w'' [Hle [Ha Hb]]] : exists w'', le w' w'' /\ forces w'' E a /\ ~ forces w'' E b.
    apply: NNPP => Hno; apply: Hn => w'' Hle Ha; apply: NNPP => Hb.
    by apply: Hno; exists w''.
  have [d'' Hd''] := dom_ne w''.
  by exists (d'', w'').
- (* ∀ with polarity 0: a world above and an element where [a] fails *)
  have [Hf|Hn] := classic
    (forall w'', le w' w'' -> forall d, dom w'' d -> forces w'' (d :: E) a).
    by exists (d, w'); do 2!split=> //.
  have [w'' [d'' [Hle [Hd'' Ha]]]] :
      exists w'' d'', le w' w'' /\ dom w'' d'' /\ ~ forces w'' (d'' :: E) a.
    apply: NNPP => Hno; apply: Hn => w'' Hle d'' Hd''; apply: NNPP => Ha.
    by apply: Hno; exists w'', d''.
  by exists (d'', w'').
Qed.

(* The path, for an interpretation of the objects with the witness
   property. *)
Section Path.

Variable f : nat -> D * W.
Hypothesis HW : forall j, j < size objs -> Wobj f j.
Hypothesis Hwf : forall j, j < size objs -> wf_obj objs j.
Hypothesis n_skfree : fskfree n.2.
Hypothesis root_realised : realisedK n w0 [::].

Local Notation stat := (stat objs n).
Local Notation wdf := (wd f).

Definition evg (e : seq gterm) := map (geval f) e.

(* An initial part of a ground prefix has a world below. *)
Lemma anc_le a b : anc objs a b -> le (wdf a) (wdf b).
Proof.
rewrite /anc; move: (size objs) => k; elim: k b => [|k IH] b /=.
  by rewrite orbF => /eqP->.
case/orP => [/eqP-> //|]; case: b => // j /andP[Hj /IH Ha].
have [Hle _] := HW Hj (Hwf Hj).
exact: le_trans Ha Hle.
Qed.

(* A ground term that passes the domain condition is in the domain. *)
Lemma dok_dom w u : dok objs n w u -> dom (wdf w) (geval f u).
Proof.
elim/gterm_ind': u => [//|g ts IH|j] /=.
  move=> Hts; apply: F_dom.
  elim: ts IH Hts => //= u ts IHts [Hu Hus] /andP[Hu' Hts].
  by split; [apply: Hu | apply: IHts].
case/andP => Hj /anc_le Hle; have [_ [Hd _]] := HW Hj (Hwf Hj).
exact: dom_mono Hle Hd.
Qed.

Lemma gsubst_eval e t : tskfree t -> geval f (gsubst e t) = teval d0 F (evg e) t.
Proof.
elim/term_ind': t => [i|g ts IH|//] /=.
  case: (ltnP i (size e)) => Hi; first by rewrite (nth_map GDef).
  by rewrite !nth_default ?size_map.
move=> Hts; congr F; elim: ts IH Hts => //= u ts IHts [Hu Hus] /andP[Hu' Hts].
by rewrite Hu // IHts.
Qed.

(* A node is realised in a state: in its world, with its values. *)
Definition realS (m : node) (c : state) : Prop :=
  if c is Some (e, w) then realisedK m (wdf w) (evg e) else False.

(* The step from the node at [x] in direction [d] stays on the path: the
   state below exists and, at a beta node, the first child realised is
   taken. *)
Definition stepF s x d : Prop :=
  stat s (rcons x d) != None /\
  match kind_at n x with
  | KAlpha _ _ => True
  | KGamma _ | KDelta _ => d = false
  | KBeta c0 _ =>
      if d then ~ realS c0 (stat s (rcons x d)) else realS c0 (stat s (rcons x d))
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
Proof. by elim: x pre => //= d x IH pre [H /IH]; split. Qed.

Lemma stepF_ext s s' x d : stat s (rcons x d) = stat s' (rcons x d) ->
  stepF s x d <-> stepF s' x d.
Proof. by rewrite /stepF => ->. Qed.

Lemma onF_ext s s' x :
  (forall r, size r < size x -> ilook s r = ilook s' r) -> onF s x <-> onF s' x.
Proof.
rewrite /onF; elim/last_ind: x => [//|x d IH] Hs; rewrite !onw_rcons /=.
have Hx r : size r < size x -> ilook s r = ilook s' r.
  by move=> Hr; apply: Hs; rewrite size_rcons ltnS ltnW.
by rewrite IH // (@stepF_ext s s') //; apply: stat_ext.
Qed.

(* Giving a value at [x] does not move [x]. *)
Lemma onF_cons s x v : onF ((x, v) :: s) x <-> onF s x.
Proof. by apply: onF_ext => r Hr; apply: ilook_cons. Qed.

(* The children of a realised node on the path are realised. *)
Lemma realised_child s x m d : sub n x = Some m -> realS m (stat s x) ->
  stepF s x d -> exists2 m', sub n (rcons x d) = Some m' & realS m' (stat s (rcons x d)).
Proof.
move=> Hm.
have Hobj e w : fobj objs (x, e, w) < size objs ->
    le (wdf w) (f (fobj objs (x, e, w))).2 /\
    Wkind (sub n x) (wdf w) (evg e) (f (fobj objs (x, e, w))).
  move=> Hj; have Hk : key objs (fobj objs (x, e, w)) = (x, e, w).
    by rewrite /key nth_index // -index_mem.
  have [H1 [_ H3]] := HW Hj (Hwf Hj); move: H1 H3.
  by rewrite /wkey /ekey /oprev Hk.
rewrite /stepF /kind_at sub_rcons Hm /= stat_rcons.
case Hs: (stat s x) => [[e w]|] //= Hr.
move: (Hobj e w); rewrite /estep Hm.
case: m Hm Hr => [[] [k ts||| a b| a b| a b| a| a]] Hm //= Hr Ho.
all: try by case.
- (* ∧ with polarity 1 *)
  by move=> _; eexists; first by []; case: (d) Hr => -[].
- (* ∨ with polarity 1 *)
  move=> [_ Hd]; eexists; first by [].
  by move: Hr; rewrite /realisedK /=; case: (d) Hd => /= H [].
- (* ⇒ with polarity 1: its prefix variable gives a world above *)
  case Ha: (anc objs w (ilook s x).2); last by case.
  move=> [_ Hd]; eexists; first by [].
  move: Hd Hr; rewrite /realisedK /= => Hd Hr; case: (d) Hd => //= Hd.
  by apply: Hr (anc_le Ha) _; apply: NNPP.
- (* ∀ with polarity 1: a world above and an element of its domain *)
  case: (ilook s x) => u v; case Ha: (anc objs w v && dok objs n v u); last by case.
  move/andP: Ha => [Ha Hu] [_ ->]; eexists; first by [].
  exact: Hr (anc_le Ha) _ (dok_dom Hu).
- (* ∃ with polarity 1: its Skolem term *)
  case Hj: (fobj objs (x, e, w) < size objs); last by case.
  move=> [_ ->]; eexists; first by [].
  by have [_ H] := Ho Hj; apply: H.
- (* ∧ with polarity 0 *)
  move=> [_ Hd]; eexists; first by [].
  move: Hd Hr; rewrite /realisedK /= => Hd Hr; case: (d) Hd => //= Ha Hb.
  by apply: Hr; split => //; apply: NNPP.
- (* ∨ with polarity 0 *)
  move=> _; eexists; first by [].
  by move: Hr; rewrite /realisedK /=; case: (d) => H ?; apply: H; [right|left].
- (* ⇒ with polarity 0: its prefix constant *)
  case Hj: (fobj objs (x, e, w) < size objs); last by case.
  move=> _; eexists; first by [].
  have [_ H] := Ho Hj; have [Ha Hb] := H Hr.
  by case: (d).
- (* ∀ with polarity 0: its prefix constant and Skolem term *)
  case Hj: (fobj objs (x, e, w) < size objs); last by case.
  move=> [_ ->]; eexists; first by [].
  by have [_ H] := Ho Hj; apply: H.
- (* ∃ with polarity 0: an element of the domain *)
  case Hu: (dok objs n w (ilook s x).1); last by case.
  move=> [_ ->]; eexists; first by [].
  by move=> Ha; apply: Hr; exists (geval f (ilook s x).1) => //; apply: dok_dom.
Qed.

(* The nodes on the path are realised. *)
Lemma onF_realised s x : onF s x -> exists2 m, sub n x = Some m & realS m (stat s x).
Proof.
elim/last_ind: x => [_|x d IH]; first by exists n.
move=> /onF_rcons [/IH [m Hm Hr] Hd].
exact: realised_child Hm Hr Hd.
Qed.

(* A literal on the path is realised: its ground atom is forced
   (polarity 1) or not (polarity 0) in the world of its prefix. *)
Lemma onF_lit s x p k us e w : onF s x -> kind_at n x = KLit p k us ->
  stat s x = Some (e, w) ->
  let A := map (geval f) (map (gsubst e) us) in
  if p then P k A (wdf w) else ~ P k A (wdf w).
Proof.
move=> /onF_realised [m Hm]; rewrite /kind_at Hm => + + Hs; rewrite Hs.
move: (skfree_sub n_skfree Hm).
case: m Hm => [[] [k' ts||| a b| a b| a b| a| a]] //= Hm Hts Hr [<- <- <-] /=.
all: have Ets : [seq geval f i | i <- [seq gsubst e i | i <- ts]] =
                map (teval d0 F (evg e)) ts.
all: try by rewrite -map_comp; apply/eq_in_map => t /(allP Hts) Ht /=; rewrite gsubst_eval.
all: by rewrite Ets.
Qed.

(* A literal of the path covers the direction it lies in. *)
Lemma onF_cov path sy pre d :
  {in path, forall e, onF e.2 e.1} -> has (icov objs n sy pre d) path -> stepF sy pre d.
Proof.
move=> Hpath /hasP[[p sp] /Hpath /= Hp /andP[/eqP Hpre /eqP Hg]].
move: Hp; rewrite /onF -(cat_take_drop (size (rcons pre d)) p) Hpre.
by move=> /onw_cat /onw_rcons [_]; rewrite (@stepF_ext _ sy).
Qed.

(* At a beta node, the path goes in one direction. *)
Lemma stepF_beta s x d c0 c1 : kind_at n x = KBeta c0 c1 ->
  stat s (rcons x d) != None -> ~ stepF s x d -> stepF s x (~~ d).
Proof.
move=> Hk Hv Hn; split; first by rewrite stat_rcons_neg.
move: Hn; rewrite /stepF Hk stat_rcons_neg.
by case: d Hv => /= Hv Hn; [apply: NNPP => H; apply: Hn | move=> H; apply: Hn].
Qed.

(* Walking to the instance [(pre ++ y, sy)], whose state exists, the path
   reaches it or one of the siblings collected. *)
Lemma isibs_on path sy pre y :
  stat sy (pre ++ y) != None -> sub n (pre ++ y) -> onF sy pre ->
  {in path, forall e, onF e.2 e.1} ->
  onF sy (pre ++ y) \/ exists2 e, e \in iisibs objs n path sy pre y & onF e.2 e.1.
Proof.
elim: y pre => [|d y IH] pre; first by rewrite cats0; left.
rewrite -cat_rcons => Hv Hsub Hpre Hpath /=.
have Hd : child (kind_at n pre) d.
  move: Hsub; rewrite sub_cat sub_rcons /kind_at.
  by case: (sub n pre) => //= m; case: (child _ d).
have Hvd : stat sy (rcons pre d) != None by apply: stat_cat_some Hv.
have Hstep : stepF sy pre d -> onF sy (rcons pre d) by move=> H; apply/onF_rcons.
have Hnext : onF sy (rcons pre d) -> onF sy (rcons pre d ++ y) \/
    exists2 e, e \in iisibs objs n path sy (rcons pre d) y & onF e.2 e.1.
  by move=> H; apply: IH.
case E: (kind_at n pre) Hd Hstep => [||| c0 c1 | c0 c1 | c | c] //= Hd Hstep.
- by apply: Hnext; apply: Hstep; rewrite /stepF E.
- have [Hcov|Hncov] := boolP (has _ path).
    by apply: Hnext; apply: Hstep; apply: onF_cov Hcov.
  have [Hon|Hoff] := classic (stepF sy pre d).
    case: (Hnext (Hstep Hon)) => [|[e ein He]]; first by left.
    by right; exists e; rewrite // inE ein orbT.
  right; exists (rcons pre (~~ d), sy); first by rewrite inE eqxx.
  by apply/onF_rcons; split => //; apply: stepF_beta E Hvd Hoff.
- by apply: Hnext; apply: Hstep; rewrite /stepF E; split => //; case: (d) Hd.
- by apply: Hnext; apply: Hstep; rewrite /stepF E; split => //; case: (d) Hd.
Qed.

(* The instance of a checked derivation has a state. *)
Lemma fic_valid :
  (forall t path x s, fic_el objs n path x s t -> stat s x != None) /\
  (forall ts path xs, fic_all objs n path xs ts -> True).
Proof.
apply: ficert_ficerts_ind => [|y sy ts _|d t IH|v t0 IH0 t1 IH1|u v t IH|t IH|//|//] path x s /=.
- by case: (kind_at n x).
- case: (kind_at n x) => // p k us; case: (kind_at n y) => // q l vs.
  by case: (stat s x).
- by case: (kind_at n x) => // _ _ /IH /stat_rcons_some.
- case: (kind_at n x) => // _ _ /andP[/IH0 /stat_rcons_some].
  by rewrite stat_cons.
- by case: (kind_at n x) => // _ /IH /stat_rcons_some; rewrite stat_cons.
- by case: (kind_at n x) => // _ /IH /stat_rcons_some.
Qed.

(* The invariant: a derivation of an instance has no element on the
   path, when the literals of its path are on the path. *)
Lemma fic_onF :
  (forall t path x s, fic_el objs n path x s t ->
     {in path, forall e, onF e.2 e.1} -> ~ onF s x) /\
  (forall ts path xs, fic_all objs n path xs ts ->
     {in path, forall e, onF e.2 e.1} -> ~ exists2 e, e \in xs & onF e.2 e.1).
Proof.
have [Hval _] := fic_valid.
apply: ficert_ficerts_ind =>
  [|y sy ts IH|d t IH|v t0 IH0 t1 IH1|u v t IH|t IH||t IHt ts IHts] path /=.
- move=> x s Hk _ /onF_realised [m Hm Hr]; move: Hk Hr.
  rewrite /kind_at Hm; case: (stat s x) => [[e w]|] //.
  by case: m {Hm} => [[] [k ts||| a b| a b| a b| a| a]] //= _; rewrite /realisedK /=; apply.
- move=> x s; case Ex: (kind_at n x) => [p k us||||||] //.
  case Ey: (kind_at n y) => [q l vs||||||] //.
  case Hsx: (stat s x) => [[ex wx]|] //; case Hsy: (stat sy y) => [[ey wy]|] //.
  move=> /andP[/andP[/andP[/andP[/eqP Hq /eqP Hl] /eqP Hxy] Hw] Hts] Hpath Hx.
  have Hpath' : {in (x, s) :: path, forall e, onF e.2 e.1}.
    by move=> e; rewrite inE => /orP[/eqP->|/Hpath].
  have Hsub : sub n ([::] ++ y) by move: Ey; rewrite /kind_at; case: (sub n y).
  have Hv : stat sy ([::] ++ y) != None by rewrite Hsy.
  case: (isibs_on Hv Hsub (I : onF sy [::]) Hpath') => [/= Hy|]; last exact: IH Hts Hpath'.
  move: (onF_lit Hx Ex Hsx) (onF_lit Hy Ey Hsy); rewrite /= Hxy Hq Hl.
  case: (p) Hw => /= /anc_le Hle H1 H2; first by apply: H2; apply: P_mono Hle H1.
  by apply: H1; apply: P_mono Hle H2.
- move=> x s; case Ex: (kind_at n x) => [||| c0 c1 | c0 c1 | c | c] // Ht Hpath Hx.
  have Hv := Hval _ _ _ _ Ht.
  apply: IH Ht Hpath _; apply/onF_rcons; split => //.
  by split; [| rewrite Ex].
- move=> x s; case Ex: (kind_at n x) => [|||| c0 c1 | c | c] // /andP[Ht0 Ht1] Hpath Hx.
  have Hv0 := Hval _ _ _ _ Ht0; have Hv1 := Hval _ _ _ _ Ht1.
  set s' := (x, (GDef, v)) :: s.
  have Hx' : onF s' x by apply/onF_cons.
  have [Hr|Hr] := classic (realS c0 (stat s' (rcons x false))).
    apply: IH0 Ht0 Hpath _; apply/onF_rcons; split => //.
    by split; [| rewrite Ex].
  apply: IH1 Ht1 Hpath _; apply/onF_rcons; split => //.
  by split; [| rewrite Ex /= -[true]/(~~ false) stat_rcons_neg].
- move=> x s; case Ex: (kind_at n x) => [||||| c | c] // Ht Hpath Hx.
  have Hv := Hval _ _ _ _ Ht.
  apply: IH Ht Hpath _; apply/onF_rcons; split; first by apply/onF_cons.
  by split; [| rewrite Ex].
- move=> x s; case Ex: (kind_at n x) => [|||||| c] // Ht Hpath Hx.
  have Hv := Hval _ _ _ _ Ht.
  apply: IH Ht Hpath _; apply/onF_rcons; split => //.
  by split; [| rewrite Ex].
- by case=> [|[]] // _ _ [].
- case=> //= -[x s] xs /andP[Ht Hts] Hpath [e].
  rewrite inE => /orP[/eqP->|ein] He; first exact: IHt Ht Hpath He.
  by apply: IHts Hts Hpath _; exists e.
Qed.

End Path.

End Model.
End Kripke.

(* A checked intuitionistic first-order connection proof of [f] is forced
   in every world of every Kripke model with cumulative non-empty domains,
   functions closed in the domains and monotone predicates. *)
Theorem ficheck_sound f c : ficheck f c ->
  forall (D : Type) (d0 : D) (F : nat -> seq D -> D)
    (W : Type) (le : W -> W -> Prop) (dom : W -> D -> Prop)
    (P : nat -> seq D -> W -> Prop),
  (forall w, le w w) -> (forall w1 w2 w3, le w1 w2 -> le w2 w3 -> le w1 w3) ->
  (forall w w' d, le w w' -> dom w d -> dom w' d) ->
  (forall w, exists d, dom w d) ->
  (forall w g ds, all_dom dom w ds -> dom w (F g ds)) ->
  (forall k ds w w', le w w' -> P k ds w -> P k ds w') ->
  forall w, forces d0 F le dom P w [::] f.
Proof.
case: c => objs t /andP[/andP[Hf /allP Hwf] Ht].
move=> D d0 F W le dom P le_refl le_trans dom_mono dom_ne F_dom P_mono w.
apply: NNPP => Hn; set n := (false, f).
have [g Hg] := witness (@Wobj_local D d0 F W le dom P objs n w)
  (Wobj_ex d0 F P le_refl dom_ne objs n w) (fun=> (d0, w)) (iota 0 (size objs)).
have HW j : j < size objs -> Wobj d0 F le dom P objs n w g j.
  by move=> Hj; apply: Hg; rewrite mem_iota.
have Hwf' j : j < size objs -> wf_obj objs j.
  by move=> Hj; apply: Hwf; rewrite mem_iota.
have Hroot : realisedK d0 F le dom P n w [::] by [].
have [H _] := fic_onF le_refl le_trans dom_mono F_dom P_mono HW Hwf' Hf Hroot.
by apply: (H t [::] [::] [::] Ht).
Qed.

(* In the model with one world, forcing is the meaning in Prop. *)
Lemma forces_one (D : Type) (d0 : D) (F : nat -> seq D -> D)
    (P : nat -> seq D -> Prop) e g :
  forces d0 F (fun _ _ : unit => True) (fun _ _ => True) (fun k ds _ => P k ds) tt e g <->
  holds d0 F P e g.
Proof.
elim: g e => [k ts|||a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa|a IHa] e /=; try tauto.
- by rewrite IHa IHb.
- by rewrite IHa IHb.
- split=> H; first by move=> /IHa Ha; apply/IHb; apply: H.
  by case=> _ /IHa /H /IHb.
- by split=> H; [move=> d; apply/IHa; apply: H | case=> _ d _; apply/IHa; apply: H].
- by split=> -[d]; [move=> _ /IHa H | move=> /IHa H]; exists d.
Qed.

(* A checked intuitionistic first-order connection proof of [f] gives its
   meaning in Prop, in every interpretation (the one-world model). *)
Corollary ficheck_holds f c : ficheck f c ->
  forall (D : Type) (d0 : D) (F : nat -> seq D -> D) (P : nat -> seq D -> Prop),
  holds d0 F P [::] f.
Proof.
move=> Hc D d0 F P; apply/(@forces_one D d0 F P).
by apply: (ficheck_sound Hc) => //.
Qed.

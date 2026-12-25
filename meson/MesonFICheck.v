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
   object of its last constant, [None] for the empty prefix).  The table
   also holds the applications [OApp g us] of a function symbol to ground
   terms.  A ground term ([gterm]) is [GDef] or an entry [GObj j]: the
   entries refer to earlier ones only, so ground terms are DAG nodes of
   constant size, compared by index, and no check walks a term as a tree
   (the domain condition is computed once per entry, [okw]; [gsubst] looks
   applications up in the table).  A ground prefix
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
   the formula in Prop ([ficheck_holds]).

   Use: the tactic [nanoi_kripke] (MesonNanoIKripke.v) reifies a
   first-order Rocq goal, runs nanoi, translates its certificate with
   nano/toficheck.elpi and closes the goal with [ficheck_holds]
   ([nanoik_sound]): [Print Assumptions] of a lemma proved so shows
   [classic] only.  nanobench/rocqfi.sh checks printed certificates. *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From HB Require Import structures.
From Stdlib Require Import Classical_Prop.
From Meson Require Import MesonFTerm MesonFCheck.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
(* Ground terms: the default element (out-of-range variables) or an entry
   of the table: a Skolem term or a function symbol applied to earlier
   entries.  A ground term is so a DAG node, of constant size, and two
   ground terms are compared by their indices. *)
Inductive gterm :=
| GDef
| GObj of nat.

Definition genc t := if t is GObj j then Some j else None.

Lemma genc_inj : injective genc.
Proof. by case=> [|i] [|j] //= [->]. Qed.

HB.instance Definition _ := Equality.copy gterm (inj_type genc_inj).

(* An entry of the table: [OSk q e w], a prefix constant or a Skolem term
   (node [q], values [e] of the quantifiers above it, innermost first,
   ground prefix [w] at [q]); [OApp g us], the function symbol [g] applied
   to [us]. *)
Inductive oent :=
| OSk of pos & seq gterm & option nat
| OApp of nat & seq gterm.

Definition oenc k :=
  match k with
  | OSk q e w => inl (q, e, w)
  | OApp g us => inr (g, us)
  end.

Lemma oenc_inj : injective oenc.
Proof. by case=> [q e w|g us] [q' e' w'|g' us'] //= [->] => [-> ->|->]. Qed.

HB.instance Definition _ := Equality.copy oent (inj_type oenc_inj).

(* An instance: the values of the γ nodes and of the prefix variables, by
   position. *)
Definition isubst := seq (pos * (gterm * option nat)).

Definition ilook (s : isubst) (q : pos) : gterm * option nat :=
  if [seq e <- s | e.1 == q] is e :: _ then e.2 else (GDef, None).

(* The state at a node: the values of the quantifiers above it, its
   ground prefix. *)
Definition state := option (seq gterm * option nat).

(* [oseq us]: the values of the options [us], if they all have one. *)
Fixpoint oseq (us : seq (option gterm)) : option (seq gterm) :=
  if us is u :: us then
    if u is Some v then omap (cons v) (oseq us) else None
  else Some [::].

Section Check.

Variables (objs : seq oent) (n : node).

Definition key j : oent := nth (OApp 0 [::]) objs j.

(* The ground prefix at the node of the entry [j]. *)
Definition oprev j := if key j is OSk _ _ w then w else None.

(* An entry is well formed when it refers to earlier entries. *)
Definition oref j (u : gterm) := if u is GObj i then i < j else true.

Definition wf_obj j :=
  match key j with
  | OSk _ e w => all (oref j) e && (if w is Some i then i < j else true)
  | OApp _ us => all (oref j) us
  end.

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
  if key j is OSk q _ _ then
    if sub n q is Some (true, QEx _) then oprev j else Some j
  else Some j.

(* Domain condition, entry by entry (each entry once, not each tree
   node): a Skolem term whose prefix is an initial part of [w], or a
   function applied to such terms; [acc] holds the earlier entries. *)
Definition okv w (acc : seq bool) (k : oent) :=
  match k with
  | OSk _ _ _ => anc (domref (size acc)) w
  | OApp _ us => all (fun u => if u is GObj i then nth false acc i else false) us
  end.

Fixpoint okw w (acc : seq bool) (l : seq oent) :=
  if l is k :: l then okw w (rcons acc (okv w acc k)) l else acc.

Definition dok (w : option nat) (u : gterm) :=
  if u is GObj j then nth false (okw w [::] objs) j else false.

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
  | TSk _ _ => Some GDef
  end.

(* The entry of a key, [size objs] if there is none. *)
Definition fobj (k : oent) := index k objs.

(* One step down from the node at [x]. *)
Definition estep (s : isubst) (x : pos) (c : seq gterm * option nat) : state :=
  let: (e, w) := c in
  let j := fobj (OSk x e w) in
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

Variables (objs : seq oent) (n : node).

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
              (map (gsubst objs ex) us == map (gsubst objs ey) vs) &&
              all isSome (map (gsubst objs ex) us) &&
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
Definition ficheck f (c : seq oent * ficert) :=
  fskfree f && all (wf_obj c.1) (iota 0 (size c.1)) &&
  fic_el c.1 (false, f) [::] [::] [::] c.2.

(* States. *)
Section States.

Variables (objs : seq oent) (n : node).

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

(* The table of the domain condition. *)
Section Domains.

Variables (objs : seq oent) (n : node) (w : option nat).

Lemma okw_cat acc l : exists r, okw objs n w acc l = acc ++ r.
Proof.
elim: l acc => [|k l IH] acc /=; first by exists [::]; rewrite cats0.
have [r ->] := IH (rcons acc (okv objs n w acc k)).
by exists (okv objs n w acc k :: r); rewrite cat_rcons.
Qed.

Lemma okw_size acc l : size (okw objs n w acc l) = size acc + size l.
Proof. by elim: l acc => [|k l IH] acc /=; rewrite ?addn0 // IH size_rcons addSnnS. Qed.

(* Each entry gets the value of [okv] on the entries before it. *)
Lemma okw_spec acc l i : size acc <= i < size acc + size l ->
  nth false (okw objs n w acc l) i =
  okv objs n w (take i (okw objs n w acc l)) (nth (OApp 0 [::]) l (i - size acc)).
Proof.
elim: l acc => [|k l IH] acc.
  by rewrite addn0 => /andP[/leq_ltn_trans H /H]; rewrite ltnn.
rewrite leq_eqVlt => /andP[/orP[/eqP <-|Hi] Hi'] /=.
  have [r ->] := okw_cat (rcons acc (okv objs n w acc k)) l.
  by rewrite -cats1 -catA nth_cat ltnn subnn take_cat ltnn subnn take0 cats0.
set acc' := rcons acc _.
have Hs : size acc' <= i < size acc' + size l by rewrite size_rcons addSnnS Hi Hi'.
rewrite (IH _ Hs) size_rcons subnS.
by rewrite -subn_gt0 in Hi; case: (i - size acc) Hi.
Qed.

End Domains.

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

Variables (objs : seq oent) (n : node) (w0 : W).

(* An interpretation of the objects: an element and a world each. *)
Definition wd (f : nat -> D * W) (w : option nat) := if w is Some j then (f j).2 else w0.

Definition geval (f : nat -> D * W) t := if t is GObj j then (f j).1 else d0.

(* The witness property of an object with value [v], its node [m] being
   realised in [w] with the values [E]. *)
Definition Wkind (m : option node) w E (v : D * W) : Prop :=
  match m with
  | Some (false, QImp a b) => ~ forces w E (QImp a b) -> forces v.2 E a /\ ~ forces v.2 E b
  | Some (false, QAll a) => ~ forces w E (QAll a) -> ~ forces v.2 (v.1 :: E) a
  | Some (true, QEx a) => forces w E (QEx a) -> forces w (v.1 :: E) a
  | _ => True
  end.

(* A prefix constant or a Skolem term: its world is above its prefix,
   its element in the domain of its prefix, and they are witnesses; an
   application: the value of the function, in the root world. *)
Definition Wobj (f : nat -> D * W) (j : nat) : Prop :=
  wf_obj objs j ->
  match key objs j with
  | OSk q e w =>
      le (wd f w) (f j).2 /\ dom (wd f (domref objs n j)) (f j).1 /\
      Wkind (sub n q) (wd f w) (map (geval f) e) (f j)
  | OApp g us => (f j).1 = F g (map (geval f) us) /\ (f j).2 = w0
  end.

Lemma geval_local f g j u : (forall i, i < j -> f i = g i) -> oref j u ->
  geval f u = geval g u.
Proof. by move=> Hfg; case: u => //= i /Hfg ->. Qed.

Lemma wd_local f g j w : (forall i, i < j -> f i = g i) ->
  (if w is Some i then i < j else true) -> wd f w = wd g w.
Proof. by move=> Hfg; case: w => //= i /Hfg ->. Qed.

Lemma Wobj_local f g j : (forall i, i < j -> f i = g i) -> f j = g j ->
  Wobj f j -> Wobj g j.
Proof.
move=> Hfg Hj HW Hwf; move: (HW Hwf); rewrite /Wobj; move: Hwf.
rewrite /wf_obj /domref /oprev; case: (key objs j) => [q e w|h us].
  case/andP => /allP He Hp.
  have Hk := wd_local Hfg Hp.
  have He' : map (geval f) e = map (geval g) e.
    by apply/eq_in_map => u /He; apply: geval_local.
  rewrite -Hk -He' -Hj; case: (sub n q) => [[[] []]|] //.
  all: try by move=> *; rewrite /= -?Hj -?Hk.
rewrite -Hj => /allP Hus [H1 H2]; split=> //; rewrite H1; congr F.
by apply/eq_in_map => u /Hus; apply: geval_local.
Qed.

Lemma Wobj_ex f j : exists v, Wobj (fun i => if i == j then v else f i) j.
Proof.
case Hwf: (wf_obj objs j); last by exists (d0, w0); rewrite /Wobj Hwf.
set g := fun v i => if i == j then v else f i.
have Hgf v i : i < j -> g v i = f i by rewrite /g => /ltn_eqF ->.
suff [v Hv] : exists v : D * W,
    match key objs j with
    | OSk q e w =>
        le (wd f w) v.2 /\
        dom (if sub n q is Some (true, QEx _) then wd f w else v.2) v.1 /\
        Wkind (sub n q) (wd f w) (map (geval f) e) v
    | OApp h us => v.1 = F h (map (geval f) us) /\ v.2 = w0
    end.
  exists v => _; move: Hwf Hv; rewrite /Wobj /wf_obj /domref /oprev /g eqxx.
  case: (key objs j) => [q e w|h us].
    case/andP=> /allP He Hp; rewrite -/(g v) -(wd_local (Hgf v) Hp).
    have -> : map (geval (g v)) e = map (geval f) e.
      by apply/eq_in_map => u /He; apply: geval_local => i /Hgf.
    by case: (sub n q) => [[[] []]|] //= *; rewrite /g eqxx.
  move=> /allP Hus; rewrite -/(g v).
  have -> // : map (geval (g v)) us = map (geval f) us.
  by apply/eq_in_map => u /Hus; apply: geval_local => i /Hgf.
case: (key objs j) => [q e w|h us]; last by exists (F h (map (geval f) us), w0).
set w' := wd f w; set E := map (geval f) e.
have [d Hd] := dom_ne w'.
case Es: (sub n q) => [[p m]|]; last by exists (d, w').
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

(* The world of an entry is above its prefix. *)
Lemma Wobj_le j : j < size objs -> le (wdf (oprev objs j)) (f j).2.
Proof.
move=> Hj; move: (HW Hj (Hwf Hj)); rewrite /Wobj /oprev.
case: (key objs j) => [q e w [H _] //|h us [_ ->]]; apply: le_refl.
Qed.

(* An initial part of a ground prefix has a world below. *)
Lemma anc_le a b : anc objs a b -> le (wdf a) (wdf b).
Proof.
rewrite /anc; move: (size objs) => k; elim: k b => [|k IH] b /=.
  by rewrite orbF => /eqP->.
case/orP => [/eqP-> //|]; case: b => // j /andP[Hj /IH Ha].
exact: le_trans Ha (Wobj_le Hj).
Qed.

(* An entry that passes the domain condition is in the domain. *)
Lemma dok_obj w j : nth false (okw objs n w [::] objs) j -> dom (wdf w) (f j).1.
Proof.
elim/ltn_ind: j => j IH; set T := okw objs n w [::] objs.
have [Hj|Hj] := ltnP j (size objs); last by rewrite nth_default // okw_size.
rewrite okw_spec ?Hj // subn0 -/(key objs j).
have HT : size (take j T) = j by rewrite size_take okw_size /= Hj.
move: (HW Hj (Hwf Hj)); rewrite /Wobj /okv HT.
case: (key objs j) => [q e w' [_ [Hd _]] /anc_le Hle|h us [-> _] Hus].
  exact: dom_mono Hle Hd.
apply: F_dom; elim: us Hus => //= u us IHus /andP[Hu Hus]; split; last exact: IHus.
case: u Hu => // i; have [Hi|Hi] := ltnP i j.
  by rewrite nth_take // => /(IH _ Hi).
by rewrite nth_default // HT.
Qed.

(* A ground term that passes the domain condition is in the domain. *)
Lemma dok_dom w u : dok objs n w u -> dom (wdf w) (geval f u).
Proof. by case: u => //= j; apply: dok_obj. Qed.

(* A ground term found by [gsubst] has the value of the term. *)
Lemma gsubst_eval e t u : gsubst objs e t = Some u -> tskfree t ->
  geval f u = teval d0 F (evg e) t.
Proof.
elim/term_ind': t u => [i|g ts IH|//] u /=.
  move=> [<-] _; case: (ltnP i (size e)) => Hi; first by rewrite (nth_map GDef).
  by rewrite !nth_default ?size_map.
case Hs: (oseq _) => [us|//]; case: ifP => // Hj [<-] Hts.
have Hk : key objs (index (OApp g us) objs) = OApp g us by rewrite /key nth_index // -index_mem.
move: (HW Hj (Hwf Hj)); rewrite /Wobj Hk /= => -[-> _]; congr F.
elim: ts us IH Hs Hts {Hk Hj} => [|t ts IHts] us /=; first by move=> _ [<-].
case Ht: (gsubst objs e t) => [v|] //= [Hv Hvs].
case Hs: (oseq _) => [vs|] //= [<-] /andP[Ht' Hts] /=.
by rewrite (Hv _ erefl Ht') (IHts _ Hvs Hs Hts).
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
have Hobj e w : fobj objs (OSk x e w) < size objs ->
    le (wdf w) (f (fobj objs (OSk x e w))).2 /\
    Wkind (sub n x) (wdf w) (evg e) (f (fobj objs (OSk x e w))).
  move=> Hj; have Hk : key objs (fobj objs (OSk x e w)) = OSk x e w.
    by rewrite /key nth_index // -index_mem.
  by move: (HW Hj (Hwf Hj)); rewrite /Wobj Hk => -[H1 [_ H3]].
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
  case Hj: (fobj objs (OSk x e w) < size objs); last by case.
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
  case Hj: (fobj objs (OSk x e w) < size objs); last by case.
  move=> _; eexists; first by [].
  have [_ H] := Ho Hj; have [Ha Hb] := H Hr.
  by case: (d).
- (* ∀ with polarity 0: its prefix constant and Skolem term *)
  case Hj: (fobj objs (OSk x e w) < size objs); last by case.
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

(* A literal on the path is realised: its atom is forced (polarity 1) or
   not (polarity 0) in the world of its prefix. *)
Lemma onF_lit s x p k us e w : onF s x -> kind_at n x = KLit p k us ->
  stat s x = Some (e, w) ->
  let A := map (teval d0 F (evg e)) us in
  if p then P k A (wdf w) else ~ P k A (wdf w).
Proof.
move=> /onF_realised [m Hm]; rewrite /kind_at Hm => + + Hs; rewrite Hs.
by case: m Hm => [[] [k' ts||| a b| a b| a b| a| a]] //= Hm Hr [<- <- <-].
Qed.

(* Equal ground atoms found by [gsubst] have equal values. *)
Lemma gatoms_eval ex ey us vs :
  map (gsubst objs ex) us = map (gsubst objs ey) vs ->
  all isSome (map (gsubst objs ex) us) -> all tskfree us -> all tskfree vs ->
  map (teval d0 F (evg ex)) us = map (teval d0 F (evg ey)) vs.
Proof.
elim: us vs => [|u us IH] [|v vs] //= [Huv Huvs] /andP[Hu Hus].
move=> /andP[Hu' Hus'] /andP[Hv' Hvs']; rewrite (IH vs) //; congr cons.
case Hg: (gsubst objs ex u) Hu Huv => [g|] // _ Hg'.
by rewrite -(gsubst_eval Hg Hu') -(gsubst_eval (esym Hg') Hv').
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
  move=> /andP[/andP[/andP[/andP[/andP[/eqP Hq /eqP Hl] /eqP Hxy] Hsome] Hw] Hts] Hpath Hx.
  have Hsk z b l0 ws : kind_at n z = KLit b l0 ws -> all tskfree ws.
    rewrite /kind_at; case Hz: (sub n z) => [m|] //; move: (skfree_sub n_skfree Hz).
    by case: m Hz => [[] [k' ts'||| a b'| a b'| a b'| a| a]] //= _ H [_ _ <-].
  have Hxy' := gatoms_eval Hxy Hsome (Hsk _ _ _ _ Ex) (Hsk _ _ _ _ Ey).
  have Hpath' : {in (x, s) :: path, forall e, onF e.2 e.1}.
    by move=> e; rewrite inE => /orP[/eqP->|/Hpath].
  have Hsub : sub n ([::] ++ y) by move: Ey; rewrite /kind_at; case: (sub n y).
  have Hv : stat sy ([::] ++ y) != None by rewrite Hsy.
  case: (isibs_on Hv Hsub (I : onF sy [::]) Hpath') => [/= Hy|]; last exact: IH Hts Hpath'.
  move: (onF_lit Hx Ex Hsx) (onF_lit Hy Ey Hsy); rewrite /= Hxy' Hq Hl.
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

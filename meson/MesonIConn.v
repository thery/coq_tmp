(* Intuitionistic non-clausal connection proofs (propositional), checked
   by reflection, and their soundness for finite Kripke models (phase B1
   of SOUNDNESS-PLAN.md).

   The calculus is nanoCoP-i (Otten, "Non-clausal Connection-based
   Theorem Proving in Intuitionistic First-Order Logic", ARQNL 2016,
   Table 1 and Fig. 1), propositional, on the formula tree of MesonNC.v.
   Prefixes (Table 1): an implication with polarity 0 gives its children
   a prefix constant, one with polarity 1 a prefix variable; an atom adds
   its own constant (polarity 0) or variable (polarity 1).  A constant is
   named by its position (its Skolem arguments are not kept); ¬G is
   G ⇒ ⊥.

   A clause element is an instance: a position and a substitution [s]
   giving a ground prefix (a string of constants) to the prefix variables
   of the instance, by position.  Different instances of a position are
   the copies of nanoCoP-i: each has its own substitution.  The rules are
   those of MesonNC.v, with:
   - [IBeta t]: at an implication with polarity 1, [t] is the value of
     its prefix variable (ignored at the other beta nodes);
   - [IConn t y sy]: [t] is the value of the variable of the literal [x]
     (polarity 1), [(y, sy)] the instance connected to; the two ground
     prefixes must be equal (sigma-complementary connection, the
     substitution being ground: no prefix unification in the checker);
     a literal of the path covers a beta node of the walk to [y] when it
     lies in the direction of [y] and has the same ground prefix there.
   - lemmas (Otten's Lem): [IConnL] proves a literal without putting it
     on the path; the literal then gives the fact "its atom has the
     opposite value in the world of its prefix" to the elements after it,
     and [ILem] closes a literal by a fact.  A proof shared this way is
     checked once.

   Soundness: in a finite Kripke model whose world [w0] does not force
   the formula, every constant [c] is read as a function from worlds to
   worlds (the witness world of the implication at [c] that is not
   forced, found by a finite search), so a ground prefix is a world above
   [w0].  At each beta node the path takes the first child that is
   realised (forced for polarity 1, not forced for polarity 0) in the
   world of its prefix; all the literals of the path are realised, and a
   connection would give a world that forces an atom and does not.  The
   facts hold in the model: the proof of an [IConnL] literal shows that
   the literal is not realised (it needs no path to it, only the facts
   and the path above), and a fact closes a literal of the opposite value
   in a world above (forced) or below (not forced).  No
   admissibility condition (occurs check) is used. *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq fintype.
From Meson Require Import MesonCore MesonNC.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Definition pos := seq bool.

(* A ground prefix: a string of prefix constants, named by position. *)
Definition gstr := seq pos.

(* A ground substitution: the values of prefix variables, by position. *)
Definition subst := seq (pos * gstr).

Definition look (s : subst) (q : pos) : gstr :=
  if [seq e <- s | e.1 == q] is e :: _ then e.2 else [::].

Section Prefix.

Variable n : node.

(* The prefix symbol that the node at [q] gives to its children. *)
Definition seg (s : subst) (q : pos) : gstr :=
  match sub n q with
  | Some (false, FImp _ _) => [:: q]
  | Some (true, FImp _ _) => look s q
  | _ => [::]
  end.

(* The prefix symbol of the literal at [x]. *)
Definition own (s : subst) (x : pos) : gstr :=
  match sub n x with
  | Some (false, FAtom _) => [:: x]
  | Some (true, FAtom _) => look s x
  | _ => [::]
  end.

(* The ground prefix of the node at [pre ++ x], from [pre]. *)
Fixpoint gpw (s : subst) (pre x : pos) : gstr :=
  if x is d :: x then seg s pre ++ gpw s (rcons pre d) x else [::].

Definition gpre s x := gpw s [::] x.

(* The ground prefix of a literal. *)
Definition lpre s x := gpre s x ++ own s x.

(* The extension clause of a connection to the instance [(y, sy)]: the
   siblings at the beta nodes not covered by a literal of [path]. *)
Fixpoint isibs (path : seq (pos * subst)) (sy : subst) (pre y : pos) :=
  if y is d :: y then
    let rest := isibs path sy (rcons pre d) y in
    let cov e := pref (rcons pre d) e.1 &&
                 (gpre e.2 (rcons pre d) == gpre sy (rcons pre d)) in
    if kind_at n pre is KBeta _ _ then
      if has cov path then rest else (rcons pre (~~ d), sy) :: rest
    else rest
  else [::].

End Prefix.

(* A lemma fact [(k, g, b)]: the atom [k] has the value [b] in the world
   of the ground prefix [g]. *)
Definition fact := (nat * gstr * bool)%type.

(* [g] is an initial part of [h]. *)
Definition gpref (g h : gstr) := take (size g) h == g.

(* A literal of polarity [p] and atom [k] whose ground prefix is [g]
   contradicts a fact: a forced atom is forced in the worlds above, an
   atom that is not forced is not forced in the worlds below. *)
Definition closes (fs : seq fact) k g (p : bool) :=
  has (fun f => (f.1.1 == k) && (f.2 == ~~ p) &&
                (if p then gpref g f.1.2 else gpref f.1.2 g)) fs.

(* Certificates.  [IConnL] is [IConn] for a literal that is reused as a
   lemma: the literal is not put on the path (it covers no beta node of
   later walks), its value is a fact for the proof of the extension
   clause, and the opposite value is a fact for the elements after it.
   [ILem] closes a literal by a fact (Otten's lemma, and the reductions to
   a literal proved by [IConnL]). *)
Inductive icert :=
| ITrue
| IConn of gstr & pos & subst & icerts
| IConnL of gstr & pos & subst & icerts
| ILem
| IAlpha of bool & icert
| IBeta of gstr & icert & icert
with icerts := IDone | INext of icert & icerts.

Scheme icert_ind2 := Induction for icert Sort Prop
  with icerts_ind2 := Induction for icerts Sort Prop.
Combined Scheme icert_icerts_ind from icert_ind2, icerts_ind2.

(* The lemma facts given by the elements of the proof [t] of [(x, s)]:
   the literals proved by [IConnL] in its clause. *)
Fixpoint ilems n (x : pos) (s : subst) (t : icert) : seq fact :=
  match t with
  | IConnL _ _ _ _ => if kind_at n x is KLit p k then [:: (k, gpre n s x, ~~ p)] else [::]
  | IAlpha d t => ilems n (rcons x d) s t
  | IBeta v t0 t1 =>
      ilems n (rcons x false) ((x, v) :: s) t0 ++ ilems n (rcons x true) ((x, v) :: s) t1
  | _ => [::]
  end.

(* [icheck_el n path fs x s t]: [t] proves the instance [(x, s)] with the
   path [path] and the facts [fs]; the elements before give their lemma
   facts to the elements after (left child of a beta node first, then the
   list order of an extension clause). *)
Fixpoint icheck_el n path (fs : seq fact) (x : pos) (s : subst) (t : icert) : bool :=
  match t with
  | ITrue => if kind_at n x is KTrue then true else false
  | IConn v y sy ts =>
      if kind_at n x is KLit p k then
        if kind_at n y is KLit q l then
          let sx := (x, v) :: s in
          (q == ~~ p) && (l == k) && (lpre n sx x == lpre n sy y) &&
          icheck_all n ((x, sx) :: path) fs (isibs n ((x, sx) :: path) sy [::] y) ts
        else false
      else false
  | IConnL v y sy ts =>
      if kind_at n x is KLit p k then
        if kind_at n y is KLit q l then
          let sx := (x, v) :: s in
          (q == ~~ p) && (l == k) && (lpre n sx x == lpre n sy y) &&
          icheck_all n path ((k, gpre n s x, p) :: fs) (isibs n path sy [::] y) ts
        else false
      else false
  | ILem => if kind_at n x is KLit p k then closes fs k (gpre n s x) p else false
  | IAlpha d t =>
      if kind_at n x is KAlpha _ _ then icheck_el n path fs (rcons x d) s t else false
  | IBeta v t0 t1 =>
      if kind_at n x is KBeta _ _ then
        icheck_el n path fs (rcons x false) ((x, v) :: s) t0 &&
        icheck_el n path (ilems n (rcons x false) ((x, v) :: s) t0 ++ fs)
          (rcons x true) ((x, v) :: s) t1
      else false
  end
with icheck_all n path fs (xs : seq (pos * subst)) (ts : icerts) : bool :=
  match xs, ts with
  | [::], IDone => true
  | (x, s) :: xs, INext t ts =>
      icheck_el n path fs x s t && icheck_all n path (ilems n x s t ++ fs) xs ts
  | _, _ => false
  end.

(* Start rule: prove the root, with polarity 0 and the empty prefix. *)
Definition icheck f t := icheck_el (false, f) [::] [::] [::] [::] t.

(* Ground prefixes. *)

Lemma gpw_rcons n s pre x d : gpw n s pre (rcons x d) = gpw n s pre x ++ seg n s (pre ++ x).
Proof. by elim: x pre => [|e x IH] pre /=; rewrite ?cats0 // IH catA -cat_rcons. Qed.

(* A ground prefix only reads the values of the positions above it. *)
Lemma gpw_ext n s s' pre x :
  (forall r, size r < size (pre ++ x) -> look s r = look s' r) ->
  gpw n s pre x = gpw n s' pre x.
Proof.
elim: x pre => //= d x IH pre Hs; rewrite -cat_rcons in Hs; rewrite IH //.
by congr (_ ++ _); rewrite /seg Hs // size_cat size_rcons addSn ltnS leq_addr.
Qed.

Lemma look_cons s q t r : size r < size q -> look ((q, t) :: s) r = look s r.
Proof. by move=> Hr; rewrite /look /=; case: eqP => // Eq; move: Hr; rewrite Eq ltnn. Qed.

Section Kripke.

(* A finite Kripke model. *)
Variables (W : finType) (le : rel W) (val : nat -> W -> bool).
Hypotheses (le_refl : reflexive le) (le_trans : transitive le)
  (val_mono : forall k w w', le w w' -> val k w -> val k w').

Fixpoint forces w f :=
  match f with
  | FAtom k => val k w
  | FTop => true
  | FBot => false
  | FAnd a b => forces w a && forces w b
  | FOr a b => forces w a || forces w b
  | FImp a b => [forall w', le w w' ==> forces w' a ==> forces w' b]
  | FBool a => forces w a
  end.

(* A node is realised in a world: forced for polarity 1, not forced for
   polarity 0. *)
Definition realised (m : node) w := forces w m.2 == m.1.

Variables (n : node) (w0 : W).

(* The function of the prefix constant [c]: at an implication [a ⇒ b]
   with polarity 0, a world above where [a] is forced and [b] is not, if
   there is one. *)
Definition fw (c : pos) w :=
  if sub n c is Some (false, FImp a b) then
    if [pick w' | le w w' && forces w' a && ~~ forces w' b] is Some w' then w' else w
  else w.

(* The world of a ground prefix. *)
Definition wd (g : gstr) := foldl (fun w c => fw c w) w0 g.

Lemma le_fw c w : le w (fw c w).
Proof.
rewrite /fw; case: (sub n c) => [[[] [|||||a b|]]|] //.
by case: pickP => // w' /andP[/andP[]].
Qed.

Lemma le_wd_cat g h : le (wd g) (wd (g ++ h)).
Proof.
rewrite /wd foldl_cat; elim: h (foldl _ w0 g) => //= c h IH w.
exact: le_trans (le_fw c w) (IH _).
Qed.

(* The path: at a beta node, the first child realised in the world of the
   prefix of the children. *)
Definition stepK s x d :=
  match kind_at n x with
  | KAlpha _ _ => true
  | KBeta c0 _ => d == ~~ realised c0 (wd (gpre n s (rcons x d)))
  | _ => false
  end.

Fixpoint onw s pre x := if x is d :: x then stepK s pre d && onw s (rcons pre d) x else true.

Definition onK s x := onw s [::] x.

Lemma onw_rcons s pre x d : onw s pre (rcons x d) = onw s pre x && stepK s (pre ++ x) d.
Proof.
elim: x pre => [|e x IH] pre /=; first by rewrite cats0 andbT.
by rewrite IH andbA -cat_rcons.
Qed.

Lemma onK_rcons s x d : onK s (rcons x d) = onK s x && stepK s x d.
Proof. by rewrite /onK onw_rcons. Qed.

Lemma onw_cat s pre x y : onw s pre (x ++ y) -> onw s pre x.
Proof. by elim: x pre => //= d x IH pre /andP[-> /IH]. Qed.

Lemma onw_ext s s' pre x :
  (forall r, size r < size (pre ++ x) -> look s r = look s' r) ->
  onw s pre x = onw s' pre x.
Proof.
elim: x pre => //= d x IH pre Hs; rewrite -cat_rcons in Hs; rewrite IH //.
rewrite /stepK /gpre (@gpw_ext _ s s') // => r; rewrite /= => Hr; apply: Hs.
by rewrite size_cat (leq_trans Hr) // leq_addr.
Qed.

(* Giving a value to the variable at [x] does not move [x]. *)
Lemma onK_cons s x v : onK ((x, v) :: s) x = onK s x.
Proof. by apply: onw_ext => r Hr; apply: look_cons. Qed.

Hypothesis root_realised : realised n w0.

(* The children of a realised node, read in the world of their prefix. *)
Lemma realised_child s x m d : sub n x = Some m -> realised m (wd (gpre n s x)) ->
  stepK s x d -> exists2 m', sub n (rcons x d) = Some m' &
                        realised m' (wd (gpre n s (rcons x d))).
Proof.
move=> Hm Hr; rewrite /stepK /kind_at sub_rcons Hm /= /gpre gpw_rcons /= /seg Hm.
set w := wd (gpw n s [::] x) in Hr *.
case: m Hm Hr => [[] [k|||a b|a b|a b|a]] Hm //=; rewrite /realised /= ?cats0 -/w.
all: rewrite ?eqb_id ?eqbF_neg ?negbK.
- by move=> /andP[Ha Hb] _; eexists; first by []; case: (d); rewrite /= ?Ha ?Hb.
- move=> /orP Hab /eqP->; eexists; first by [].
  by case: (boolP (forces w a)) Hab => /= Ha [|Hb]; rewrite ?Ha ?Hb.
- move=> /forallP/(_ (wd (gpw n s [::] x ++ look s x))) Hab /eqP->.
  eexists; first by []; rewrite le_wd_cat /= in Hab.
  by case: (boolP (forces _ a)) Hab => /= Ha Hab; rewrite ?Hab ?(negbTE Ha).
- move=> Hab /eqP->; eexists; first by [].
  by case: (boolP (forces w a)) Hab => /= Ha Hab; rewrite ?(negbTE Hab) ?(negbTE Ha).
- rewrite negb_or => /andP[Ha Hb] _; eexists; first by [].
  by case: (d); rewrite /= ?(negbTE Ha) ?(negbTE Hb).
- move=> /forallPn[w' Hw'] _; eexists; first by [].
  rewrite /wd foldl_cat /= -/(wd _) /fw Hm -/w.
  case: pickP => [w'' /andP[/andP[_ Ha] Hb]|Hn].
    by case: (d); rewrite /= ?Ha ?(negbTE Hb).
  by move: Hw' (Hn w'); rewrite !negb_imply => /andP[-> /andP[-> ->]].
Qed.

(* The nodes on the path are realised in the world of their prefix. *)
Lemma onK_realised s x : onK s x ->
  exists2 m, sub n x = Some m & realised m (wd (gpre n s x)).
Proof.
elim/last_ind: x => [_|x d IH]; first by exists n.
rewrite onK_rcons => /andP[/IH [m Hm Hr] Hd].
exact: realised_child Hm Hr Hd.
Qed.

(* A literal on the path is realised in the world of its own prefix. *)
Lemma onK_lit s x p k : onK s x -> kind_at n x = KLit p k -> val k (wd (lpre n s x)) = p.
Proof.
move=> /onK_realised [m Hm]; rewrite /kind_at /lpre /own Hm.
case: m Hm => [[] [k'|||a b|a b|a b|a]] Hm //=.
all: rewrite /realised /= => /eqP Hk [<- <-].
- by apply: val_mono (le_wd_cat _ _) _; rewrite Hk.
- by rewrite /wd foldl_cat /= /fw Hm.
Qed.

(* A literal of the path covers the direction it lies in. *)
Lemma onK_cov path s pre d :
  {in path, forall e, onK e.2 e.1} ->
  has (fun e => pref (rcons pre d) e.1 &&
                (gpre n e.2 (rcons pre d) == gpre n s (rcons pre d))) path ->
  stepK s pre d.
Proof.
move=> Hpath /hasP[[p sp] /Hpath /= Hp /andP[/eqP Hpre /eqP Hg]].
move: Hp; rewrite /onK -(cat_take_drop (size (rcons pre d)) p) Hpre.
by move=> /onw_cat; rewrite onw_rcons /= /stepK Hg => /andP[].
Qed.

(* Walking to the instance [(pre ++ y, sy)], the path reaches it or one of
   the siblings collected. *)
Lemma isibs_on path sy pre y :
  sub n (pre ++ y) -> onK sy pre -> {in path, forall e, onK e.2 e.1} ->
  onK sy (pre ++ y) \/ exists2 e, e \in isibs n path sy pre y & onK e.2 e.1.
Proof.
elim: y pre => [|d y IH] pre; first by rewrite cats0; left.
rewrite -cat_rcons => Hsub Hpre Hpath /=.
have Hd : child (kind_at n pre) d.
  move: Hsub; rewrite sub_cat sub_rcons /kind_at.
  by case: (sub n pre) => //= m; case: (child _ d).
have Hstep : stepK sy pre d -> onK sy (rcons pre d) by rewrite onK_rcons Hpre.
have Hnext : onK sy (rcons pre d) -> onK sy (rcons pre d ++ y) \/
    exists2 e, e \in isibs n path sy (rcons pre d) y & onK e.2 e.1.
  by move=> H; apply: IH.
case E: (kind_at n pre) Hd Hstep => [||| c0 c1 | c0 c1] // _ Hstep.
  by apply: Hnext; apply: Hstep; rewrite /stepK E.
have [Hcov|Hncov] := boolP (has _ path).
  by apply: Hnext; apply: Hstep; apply: onK_cov Hcov.
have [Hon|Hoff] := boolP (onK sy (rcons pre d)).
  by case: (Hnext Hon) => [|[e ein He]]; [left|right; exists e; rewrite // inE ein orbT].
right; exists (rcons pre (~~ d), sy); first by rewrite inE eqxx.
move: Hoff; rewrite /= !onK_rcons Hpre /= /stepK E /gpre !gpw_rcons.
by case: (realised c0 _); case: (d).
Qed.

(* The facts hold in the model. *)
Definition facts_ok (fs : seq fact) := all (fun f => val f.1.1 (wd f.1.2) == f.2) fs.

Lemma facts_ok_cat fs gs : facts_ok (fs ++ gs) = facts_ok fs && facts_ok gs.
Proof. exact: all_cat. Qed.

Lemma le_wd_gpref g h : gpref g h -> le (wd g) (wd h).
Proof.
move=> /eqP Hg; have := le_wd_cat (take (size g) h) (drop (size g) h).
by rewrite cat_take_drop Hg.
Qed.

(* A literal closed by facts has the opposite value. *)
Lemma closes_val fs k g p : facts_ok fs -> closes fs k g p -> val k (wd g) = ~~ p.
Proof.
move=> /allP Hfs /hasP[[[k' g'] b] Hin /andP[/andP[/= /eqP Ek /eqP Hb] Hpref]].
have /eqP /= := Hfs _ Hin; rewrite Ek Hb => Hv; clear Hb.
case: p Hv Hpref => /= Hv Hpref.
  by apply/negbTE/negP => /(val_mono (le_wd_gpref Hpref)); rewrite Hv.
by apply: val_mono (le_wd_gpref Hpref) _; rewrite Hv.
Qed.

(* A literal on the path is realised in the world of its prefix. *)
Lemma onK_val s x p k : onK s x -> kind_at n x = KLit p k -> val k (wd (gpre n s x)) = p.
Proof.
move=> /onK_realised [m Hm]; rewrite /kind_at Hm.
by case: m Hm => [[] [k'|||a b|a b|a b|a]] Hm //=; rewrite /realised /= => /eqP Hk [<- <-].
Qed.

(* The value of a literal in the world of its prefix is its value in the
   world of its prefix and its own symbol. *)
Lemma val_lpre s x v p k : kind_at n x = KLit p k ->
  val k (wd (gpre n s x)) = p -> val k (wd (lpre n ((x, v) :: s) x)) = p.
Proof.
rewrite /kind_at /lpre /own; case Hm: (sub n x) => [m|] //.
have -> : gpre n ((x, v) :: s) x = gpre n s x.
  by apply: gpw_ext => r; rewrite /= => Hr; apply: look_cons.
case: m Hm => [[] [k'|||a b|a b|a b|a]] Hm //= [<- <-] Hv.
  by apply: val_mono (le_wd_cat _ _) _; rewrite Hv.
by rewrite /wd foldl_cat /= -/(wd _) /fw Hm.
Qed.

(* The invariant: a derivation of an instance whose path is on the path
   of the model, with facts that hold, has no element on it, and its lemma
   facts hold. *)
Lemma icheck_onK :
  (forall t path fs x s, icheck_el n path fs x s t ->
     {in path, forall e, onK e.2 e.1} -> facts_ok fs ->
     facts_ok (ilems n x s t) /\ ~~ onK s x) /\
  (forall ts path fs xs, icheck_all n path fs xs ts ->
     {in path, forall e, onK e.2 e.1} -> facts_ok fs ->
     (exists2 e, e \in xs & onK e.2 e.1) -> False).
Proof.
apply: icert_icerts_ind =>
  [|v y sy ts IH|v y sy ts IH||d t IH|v t0 IH0 t1 IH1||t IHt ts IHts] path fs.
- move=> x s /= Hk _ _; split=> //; apply/negP => /onK_realised [m Hm]; move: Hk.
  by rewrite /kind_at Hm; case: m {Hm} => [[] []].
- move=> x s /=; case Ex: (kind_at n x) => [p k||||] //.
  case Ey: (kind_at n y) => [q l||||] //.
  move=> /andP[/andP[/andP[/eqP Hq /eqP Hl] /eqP Hxy] Hts] Hpath Hfs; split=> //.
  apply/negP => Hx.
  have Hx' : onK ((x, v) :: s) x by rewrite onK_cons.
  have Hpath' : {in (x, (x, v) :: s) :: path, forall e, onK e.2 e.1}.
    by move=> e; rewrite inE => /orP[/eqP->|/Hpath].
  have Hsub : sub n ([::] ++ y) by move: Ey; rewrite /kind_at; case: (sub n y).
  case: (isibs_on Hsub (isT : onK sy [::]) Hpath') => [/= Hy|]; last exact: IH Hts Hpath' Hfs.
  move: (onK_lit Hx' Ex) (onK_lit Hy Ey); rewrite Hxy Hl Hq => ->.
  by case: (p).
- move=> x s /=; case Ex: (kind_at n x) => [p k||||] //.
  case Ey: (kind_at n y) => [q l||||] //.
  move=> /andP[/andP[/andP[/eqP Hq /eqP Hl] /eqP Hxy] Hts] Hpath Hfs.
  have Hv : val k (wd (gpre n s x)) = ~~ p.
    case: (boolP (val k (wd (gpre n s x)) == p)) => [/eqP Hp|]; last by case: (p); case: (val _ _).
    have Hfs' : facts_ok ((k, gpre n s x, p) :: fs) by rewrite /facts_ok /= Hp eqxx.
    have Hsub : sub n ([::] ++ y) by move: Ey; rewrite /kind_at; case: (sub n y).
    case: (isibs_on Hsub (isT : onK sy [::]) Hpath) => [/= Hy|]; last first.
      by move=> He; case: (IH _ _ _ Hts Hpath Hfs' He).
    move: (val_lpre v Ex Hp) (onK_lit Hy Ey); rewrite Hxy Hl Hq => ->.
    by case: (p).
  split; first by rewrite /facts_ok /= Hv eqxx.
  by apply/negP => /onK_val /(_ Ex); rewrite Hv; case: (p).
- move=> x s /=; case Ex: (kind_at n x) => [p k||||] // Hc _ Hfs; split=> //.
  by apply/negP => /onK_val /(_ Ex); rewrite (closes_val Hfs Hc); case: (p).
- move=> x s /=; case Ex: (kind_at n x) => [||| c0 c1 | c0 c1] // Ht Hpath Hfs.
  have [Hl Hn] := IH _ _ _ _ Ht Hpath Hfs; split=> //; apply: contra Hn => Hx.
  by rewrite onK_rcons Hx /stepK Ex.
- move=> x s /=; case Ex: (kind_at n x) => [|||| c0 c1] // /andP[Ht0 Ht1] Hpath Hfs.
  have [Hl0 Hn0] := IH0 _ _ _ _ Ht0 Hpath Hfs.
  have Hfs1 : facts_ok (ilems n (rcons x false) ((x, v) :: s) t0 ++ fs).
    by rewrite facts_ok_cat Hl0.
  have [Hl1 Hn1] := IH1 _ _ _ _ Ht1 Hpath Hfs1.
  split; first by rewrite facts_ok_cat Hl0.
  apply/negP => Hx; set s' := (x, v) :: s; set w' := wd (gpre n s' x ++ seg n s' x).
  have Hon : onK s' (rcons x (~~ realised c0 w')).
    by rewrite onK_rcons /s' onK_cons Hx /stepK Ex /w' /gpre gpw_rcons /= eqxx.
  by move: Hon; case: (realised c0 w') => /= Hon; [move: Hn0 | move: Hn1]; rewrite Hon.
- by case=> [|[x s] xs] // _ _ _ [].
- case=> //= -[x s] xs /andP[Ht Hts] Hpath Hfs [e].
  have [Hl Hn] := IHt _ _ _ _ Ht Hpath Hfs.
  rewrite inE => /orP[/eqP->|ein] He; first by move: Hn; rewrite He.
  apply: IHts Hts Hpath _ _; first by rewrite facts_ok_cat Hl.
  by exists e.
Qed.

End Kripke.

(* A checked intuitionistic connection proof of [f] is forced in every
   world of every finite Kripke model. *)
Theorem icheck_sound f t : icheck f t ->
  forall (W : finType) (le : rel W) (val : nat -> W -> bool),
  reflexive le -> transitive le -> (forall k w w', le w w' -> val k w -> val k w') ->
  forall w, forces le val w f.
Proof.
move=> Ht W le val le_refl le_trans val_mono w; apply/negPn/negP => Hf.
have Hn : realised le val (false, f) w by rewrite /realised /= (negbTE Hf).
have [H _] := icheck_onK le_refl le_trans val_mono Hn.
have Hpath : {in [::], forall e : pos * subst, onK le val (false, f) w e.2 e.1} by [].
by have [_ /negP] := H t [::] [::] [::] [::] Ht Hpath isT; apply.
Qed.

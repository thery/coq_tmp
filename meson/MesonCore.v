(* MESON-style propositional prover checked by reflection: the trusted part.

   A goal is reified as a formula [form] whose atoms are indices in two
   environments: [env : seq Prop] for the propositions, [benv : seq bool]
   for the booleans, read with the boolean connectives inside [FBool].
   [mcheck] computes the clausal form of the negated goal and checks a
   connection tableau (model elimination refutation) given as a
   certificate.  The tactic uses [meson_dec] when all the atoms are
   decidable (no axiom), [MesonClassic.meson_sound] otherwise (one
   axiom, [Classical_Prop.classic]).  No axiom is loaded here: [imeson]
   (IMeson.v) depends on this file and must not load [Classical_Prop]
   ([tauto] becomes classical when it is loaded). *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.

(* [~ A] and [A <-> B] are reified through their definitions
   [A -> False] and [(A -> B) /\ (B -> A)].  [FBool a] is the boolean
   expression [a]: its atoms are booleans, its connectives are those of
   bool. *)
Inductive form :=
| FAtom of nat
| FTop
| FBot
| FAnd of form & form
| FOr of form & form
| FImp of form & form
| FBool of form.

(* A literal: a sign (true for positive) and an atom index: [i.*2] for
   the proposition [i], [i.*2.+1] for the boolean [i]. *)
Definition lit := (bool * nat)%type.
Definition compl (l : lit) : lit := (~~ l.1, l.2).

Section Semantics.

Variables (env : seq Prop) (benv : seq bool).

Fixpoint bsem f : bool :=
  match f with
  | FAtom i => nth true benv i
  | FTop => true
  | FBot => false
  | FAnd a b => bsem a && bsem b
  | FOr a b => bsem a || bsem b
  | FImp a b => bsem a ==> bsem b
  | FBool a => bsem a
  end.

Fixpoint fsem f : Prop :=
  match f with
  | FAtom i => nth True env i
  | FTop => True
  | FBot => False
  | FAnd a b => fsem a /\ fsem b
  | FOr a b => fsem a \/ fsem b
  | FImp a b => fsem a -> fsem b
  | FBool a => bsem a
  end.

Definition atom k := if odd k then is_true (nth true benv k./2) else nth True env k./2.

Definition lsem (l : lit) : Prop := if l.1 then atom l.2 else ~ atom l.2.

(* A clause holds when one of its literals holds,
   a clause set when all its clauses hold. *)
Definition csem (c : seq lit) := exists2 l, l \in c & lsem l.
Definition ssem (cs : seq (seq lit)) := forall c, c \in cs -> csem c.

End Semantics.

(* Disjunction of two clause sets, by distribution. *)
Definition cprod (xs ys : seq (seq lit)) := [seq undup (x ++ y) | x <- xs, y <- ys].

(* Clauses of [f] taken with polarity [p] (true: [f], false: [~ f]),
   inside a boolean expression when [b]. *)
Fixpoint cnf (b p : bool) f : seq (seq lit) :=
  match f, p with
  | FAtom i, _ => [:: [:: (p, b + i.*2)]]
  | FTop, true | FBot, false => [::]
  | FTop, false | FBot, true => [:: [::]]
  | FAnd x y, true | FOr x y, false => cnf b p x ++ cnf b p y
  | FAnd x y, false | FOr x y, true => cprod (cnf b p x) (cnf b p y)
  | FImp x y, true => cprod (cnf b false x) (cnf b true y)
  | FImp x y, false => cnf b true x ++ cnf b false y
  | FBool x, _ => cnf true p x
  end.

(* Connection tableau for a literal [l] to refute, given a path of
   literals: [Red], reduction, the complement of [l] is on the path;
   [Ext k ts], extension with clause [k]: its literals other than the
   complement of [l] are refuted by [ts], with [l] added to the path.
   The literals of a clause are refuted from left to right, and the
   complement of each one is added to the path of the next ones: it is a
   lemma (it holds, since the refuted literal does not). *)
Inductive cert := Red | Ext of nat & certs
with certs := Done | Next of cert & certs.

Scheme cert_ind2 := Induction for cert Sort Prop
  with certs_ind2 := Induction for certs Sort Prop.
Combined Scheme cert_certs_ind from cert_ind2, certs_ind2.

Fixpoint check cls (path : seq lit) (l : lit) (t : cert) : bool :=
  match t with
  | Red => compl l \in path
  | Ext k ts => (k < size cls) &&
      check_all cls (l :: path) [seq m <- nth [::] cls k | m != compl l] ts
  end
with check_all cls path (c : seq lit) (ts : certs) : bool :=
  match c, ts with
  | [::], Done => true
  | m :: c, Next t ts => check cls path m t && check_all cls (compl m :: path) c ts
  | _, _ => false
  end.

(* A certificate: a start clause [k] and the refutation of its literals. *)
Definition mcheck f (k : nat) (ts : certs) : bool :=
  let cls := cnf false false f in
  (k < size cls) && check_all cls [::] (nth [::] cls k) ts.

Section Soundness.

(* Soundness for environments whose atoms are decided. *)
Context {env : seq Prop} {benv : seq bool}.
Hypothesis atom_dec : forall k, atom env benv k \/ ~ atom env benv k.

Local Notation atom := (atom env benv).
Local Notation lsem := (lsem env benv).
Local Notation ssem := (ssem env benv).
Local Notation csem := (csem env benv).

(* The semantics of [cnf]: Prop connectives, [b] for the level. *)
Fixpoint sem (b : bool) f : Prop :=
  match f with
  | FAtom i => atom (b + i.*2)
  | FTop => True
  | FBot => False
  | FAnd x y => sem b x /\ sem b y
  | FOr x y => sem b x \/ sem b y
  | FImp x y => sem b x -> sem b y
  | FBool x => sem true x
  end.

(* Every formula is decided, since its atoms are. *)
Lemma sem_dec b f : sem b f \/ ~ sem b f.
Proof.
elim: f b => [i b||| x IHx y IHy b | x IHx y IHy b | x IHx y IHy b | x IHx b] /=;
  first exact: atom_dec; try by [left|right|apply: IHx];
  by case: (IHx b); case: (IHy b); tauto.
Qed.

(* A boolean expression is true iff its Prop reading holds. *)
Lemma bsemP f : reflect (sem true f) (bsem benv f).
Proof.
elim: f => [i|||x IHx y IHy|x IHx y IHy|x IHx y IHy|//] /=.
- by rewrite /atom /= odd_double uphalf_double; apply: idP.
- by left.
- by right.
- by apply: (iffP andP) => -[/IHx Hx /IHy Hy].
- by apply: (iffP orP) => -[/IHx|/IHy]; by [left|right].
- by apply: (iffP implyP) => H /IHx /H /IHy.
Qed.

(* [fsem] and [sem] agree at the Prop level. *)
Lemma fsem_sem f : fsem env benv f <-> sem false f.
Proof.
elim: f => [i|||x IHx y IHy|x IHx y IHy|x IHx y IHy|x _] /=; try tauto.
- by rewrite /atom /= odd_double doubleK.
- by split=> /bsemP.
Qed.

(* Two clause sets that hold, their union holds. *)
Lemma ssem_cat xs ys : ssem xs -> ssem ys -> ssem (xs ++ ys).
Proof. by move=> Hx Hy c; rewrite mem_cat => /orP[/Hx|/Hy]. Qed.

(* One of two clause sets holds, their distribution holds. *)
Lemma ssem_cprod xs ys : ssem xs \/ ssem ys -> ssem (cprod xs ys).
Proof.
move=> H _ /allpairsP[[x y] /= [xin yin ->]].
case: H => [/(_ x xin)|/(_ y yin)] [l lin Hl]; exists l => //.
  by rewrite mem_undup mem_cat lin.
by rewrite mem_undup mem_cat lin orbT.
Qed.

(* The clauses of [f] with polarity [p] hold when [f] (or [~ f]) does. *)
Lemma cnf_sound b f p : (if p then sem b f else ~ sem b f) -> ssem (cnf b p f).
Proof.
elim: f b p => [i b p H c|b []|b []| x IHx y IHy b [] /= H | x IHx y IHy b [] /= H
             | x IHx y IHy b [] /= H | x IHx b p H] //=; last exact: IHx.
- by rewrite inE => /eqP->; exists (p, b + i.*2); rewrite ?inE.
- by case: H => /(IHx b true) Hx /(IHy b true); apply: ssem_cat.
- apply: ssem_cprod; have [Hx|Hx] := sem_dec b x.
    by right; apply: (IHy b false) => Hy; apply: H.
  by left; apply: (IHx b false).
- by apply: ssem_cprod; case: H => [/(IHx b true)|/(IHy b true)]; [left|right].
- by apply: ssem_cat; [apply: (IHx b false) => Hx | apply: (IHy b false) => Hy];
    apply: H; [left|right].
- apply: ssem_cprod; have [Hx|Hx] := sem_dec b x.
    by right; apply: (IHy b true); apply: H.
  by left; apply: (IHx b false).
- have [Hx|Hx] := sem_dec b x; last by case: H => /Hx.
  by apply: ssem_cat; [apply: (IHx b true) | apply: (IHy b false) => Hy; apply: H].
Qed.

(* A literal and its complement do not both hold. *)
Lemma lsem_compl l : lsem l -> lsem (compl l) -> False.
Proof. by case: l => [[] i] /= H1 H2; [apply: H2 | apply: H1]. Qed.

(* A literal or its complement holds. *)
Lemma lsem_dec l : lsem l \/ lsem (compl l).
Proof. by case: l => [[] i] /=; case: (atom_dec i); tauto. Qed.

(* A checked tableau under a path that holds refutes its literal (clause). *)
Lemma check_sound cls : ssem cls ->
  (forall t path l, check cls path l t ->
     {in path, forall m, lsem m} -> lsem l -> False) /\
  (forall ts path c, check_all cls path c ts ->
     {in path, forall m, lsem m} -> csem c -> False).
Proof.
move=> Hcls; apply: cert_certs_ind => [|k ts IH|| t IHt ts IHts] path.
- by move=> l /= lin Hpath Hl; apply: (lsem_compl l Hl); apply: Hpath.
- move=> l /= /andP[kin /IH Hts] Hpath Hl; apply: Hts.
    by move=> m; rewrite inE => /orP[/eqP->|/Hpath].
  have [m min Hm] := Hcls _ (mem_nth [::] kin).
  exists m => //; rewrite mem_filter min andbT.
  by apply/eqP => mE; move: Hm; rewrite mE; apply: lsem_compl.
- by case=> // _ _ [].
- case=> //= m c /andP[Hm Hc] Hpath [l].
  rewrite inE => /orP[/eqP->|lin] Hl; first exact: IHt Hm Hpath Hl.
  have [/(IHt _ _ Hm Hpath) //|Hcm] := lsem_dec m.
  apply: IHts Hc _ _; last by exists l.
  by move=> x; rewrite inE => /orP[/eqP->|/Hpath].
Qed.

(* A checked certificate proves the formula, when every atom is decided. *)
Lemma meson_sound_dec f k ts : mcheck f k ts = true -> fsem env benv f.
Proof.
move=> /andP[kin Hts]; apply/fsem_sem; have [//|Hf] := sem_dec false f.
have Hcls := cnf_sound false f false Hf.
have [_ /(_ _ _ _ Hts) Hall] := check_sound _ Hcls.
case: (Hall _ (Hcls _ (mem_nth [::] kin))) => m.
by rewrite in_nil.
Qed.

End Soundness.

(* [all_dec ps]: every proposition of [ps] is decided. *)
Fixpoint all_dec (ps : seq Prop) : Prop :=
  if ps is p :: ps then (p \/ ~ p) /\ all_dec ps else True.

(* When the propositions are decided, every atom is decided. *)
Lemma all_dec_atom env benv : all_dec env -> forall k, atom env benv k \/ ~ atom env benv k.
Proof.
move=> Henv i; rewrite /atom.
case: (odd i); first by case: (nth true benv i./2); [left|right].
elim: env (i./2) Henv => [j _|p env IH [|j] [Hp Henv] //=]; last exact: IH.
by rewrite nth_nil; left.
Qed.

(* Decided propositions, any booleans: no axiom (booleans only: [env = [::]]). *)
Theorem meson_dec env benv (Henv : all_dec env) f k ts :
  mcheck f k ts = true -> fsem env benv f.
Proof. by apply: meson_sound_dec; apply: all_dec_atom. Qed.

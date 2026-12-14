(* MESON-style propositional prover checked by reflection: the trusted part.

   A goal is reified as a formula [form] whose atoms are indices in an
   environment [env : seq Prop].  [mcheck] computes the clausal form of the
   negated goal and checks a connection tableau (model elimination
   refutation) given as a certificate.  The tactic uses [meson_bool]
   when all the atoms are booleans (no axiom), [meson_sound] otherwise
   (one axiom, [Classical_Prop.classic]). *)

From Stdlib Require Import Classical_Prop.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.

(* [~ A] and [A <-> B] are reified through their definitions
   [A -> False] and [(A -> B) /\ (B -> A)]. *)
Inductive form :=
| FAtom of nat
| FTop
| FBot
| FAnd of form & form
| FOr of form & form
| FImp of form & form.

(* A literal: a sign (true for positive) and an atom index. *)
Definition lit := (bool * nat)%type.
Definition compl (l : lit) : lit := (~~ l.1, l.2).

Section Semantics.

Variable env : seq Prop.

Definition atom i := nth True env i.

Fixpoint fsem f : Prop :=
  match f with
  | FAtom i => atom i
  | FTop => True
  | FBot => False
  | FAnd a b => fsem a /\ fsem b
  | FOr a b => fsem a \/ fsem b
  | FImp a b => fsem a -> fsem b
  end.

Definition lsem (l : lit) : Prop := if l.1 then atom l.2 else ~ atom l.2.

(* A clause holds when one of its literals holds,
   a clause set when all its clauses hold. *)
Definition csem (c : seq lit) := exists2 l, l \in c & lsem l.
Definition ssem (cs : seq (seq lit)) := forall c, c \in cs -> csem c.

End Semantics.

(* Disjunction of two clause sets, by distribution. *)
Definition cprod (xs ys : seq (seq lit)) := [seq undup (x ++ y) | x <- xs, y <- ys].

(* Clauses of [f] taken with polarity [p] (true: [f], false: [~ f]). *)
Fixpoint cnf (p : bool) f : seq (seq lit) :=
  match f, p with
  | FAtom i, _ => [:: [:: (p, i)]]
  | FTop, true | FBot, false => [::]
  | FTop, false | FBot, true => [:: [::]]
  | FAnd a b, true | FOr a b, false => cnf p a ++ cnf p b
  | FAnd a b, false | FOr a b, true => cprod (cnf p a) (cnf p b)
  | FImp a b, true => cprod (cnf false a) (cnf true b)
  | FImp a b, false => cnf true a ++ cnf false b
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
  let cls := cnf false f in
  (k < size cls) && check_all cls [::] (nth [::] cls k) ts.

Section Soundness.

(* Soundness for an environment whose atoms are decided. *)
Context {env : seq Prop}.
Hypothesis atom_dec : forall i, atom env i \/ ~ atom env i.

Lemma fsem_dec f : fsem env f \/ ~ fsem env f.
Proof.
elim: f => [i||| a [Ha|Ha] b [Hb|Hb] | a [Ha|Ha] b [Hb|Hb] | a [Ha|Ha] b [Hb|Hb]] /=;
  by [apply: atom_dec | left | right | tauto].
Qed.

Lemma ssem_cat xs ys : ssem env xs -> ssem env ys -> ssem env (xs ++ ys).
Proof. by move=> Hx Hy c; rewrite mem_cat => /orP[/Hx|/Hy]. Qed.

Lemma ssem_cprod xs ys : ssem env xs \/ ssem env ys -> ssem env (cprod xs ys).
Proof.
move=> H _ /allpairsP[[x y] /= [xin yin ->]].
case: H => [/(_ x xin)|/(_ y yin)] [l lin Hl]; exists l => //.
  by rewrite mem_undup mem_cat lin.
by rewrite mem_undup mem_cat lin orbT.
Qed.

Lemma cnf_sound f p : (if p then fsem env f else ~ fsem env f) ->
  ssem env (cnf p f).
Proof.
elim: f p => [i p H c|[]|[]| a IHa b IHb [] /= H | a IHa b IHb [] /= H
             | a IHa b IHb [] /= H] //=.
- by rewrite inE => /eqP->; exists (p, i); rewrite ?inE.
- by case: H => /(IHa true) Ha /(IHb true); apply: ssem_cat.
- apply: ssem_cprod; have [Ha|Ha] := fsem_dec a.
    by right; apply: (IHb false) => Hb; apply: H.
  by left; apply: (IHa false).
- by apply: ssem_cprod; case: H => [/(IHa true)|/(IHb true)]; [left|right].
- by apply: ssem_cat; [apply: (IHa false) => Ha | apply: (IHb false) => Hb];
    apply: H; [left|right].
- apply: ssem_cprod; have [Ha|Ha] := fsem_dec a.
    by right; apply: (IHb true); apply: H.
  by left; apply: (IHa false).
- have [Ha|Ha] := fsem_dec a; last by case: H => /Ha.
  by apply: ssem_cat; [apply: (IHa true) | apply: (IHb false) => Hb; apply: H].
Qed.

Lemma lsem_compl l : lsem env l -> lsem env (compl l) -> False.
Proof. by case: l => [[] i] /= H1 H2; [apply: H2 | apply: H1]. Qed.

Lemma lsem_dec l : lsem env l \/ lsem env (compl l).
Proof. by case: l => [[] i] /=; case: (atom_dec i); tauto. Qed.

Lemma check_sound cls : ssem env cls ->
  (forall t path l, check cls path l t ->
     {in path, forall m, lsem env m} -> lsem env l -> False) /\
  (forall ts path c, check_all cls path c ts ->
     {in path, forall m, lsem env m} -> csem env c -> False).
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

Lemma meson_sound_dec f k ts : mcheck f k ts = true -> fsem env f.
Proof.
move=> /andP[kin Hts]; have [//|Hf] := fsem_dec f.
have Hcls := cnf_sound f false Hf.
have [_ /(_ _ _ _ Hts) Hall] := check_sound _ Hcls.
case: (Hall _ (Hcls _ (mem_nth [::] kin))) => m.
by rewrite in_nil.
Qed.

End Soundness.

(* Any environment, with the axiom of excluded middle. *)
Theorem meson_sound env f k ts : mcheck f k ts = true -> fsem env f.
Proof. by apply: meson_sound_dec => i; apply: classic. Qed.

(* Boolean atoms: no axiom. *)
Theorem meson_bool (benv : seq bool) f k ts :
  mcheck f k ts = true -> fsem [seq is_true b | b <- benv] f.
Proof.
apply: meson_sound_dec => i; rewrite /atom.
by elim: benv i => [|b benv IH] [|i] /=; [left|left|case: b; [left|right]|].
Qed.

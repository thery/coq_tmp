(* MESON-style propositional prover checked by reflection: the trusted part.

   A goal is reified as a formula [form] whose atoms are indices in an
   environment [env : seq Prop].  [mcheck] computes the clausal form of the
   negated goal and checks a connection tableau (model elimination
   refutation) given as a certificate.  [meson_sound] is the only theorem
   the tactic uses; its only axiom is [Classical_Prop.classic]. *)

From Stdlib Require Import Classical_Prop.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From HB Require Import structures.

(* [~ A] and [A <-> B] are reified through their definitions
   [A -> False] and [(A -> B) /\ (B -> A)]. *)
Inductive form :=
| FAtom of nat
| FTop
| FBot
| FAnd of form & form
| FOr of form & form
| FImp of form & form.

Scheme Equality for form.
Lemma form_eqP : Equality.axiom form_beq.
Proof. by move=> x y; apply: (iffP idP) => [/internal_form_dec_bl|/internal_form_dec_lb]. Qed.
HB.instance Definition _ := hasDecEq.Build form form_eqP.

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

(* Hypotheses: signed formulas (true: [f] holds, false: [~ f] holds).
   [parts p f] splits the conjunctions of [f] taken with polarity [p];
   [cases h] gives the two cases of a disjunction (HOL Light's SPLIT_TAC,
   Harrison's simpdnf). *)
Definition hyp := (bool * form)%type.

Fixpoint parts (p : bool) f : seq hyp :=
  match f, p with
  | FAnd a b, true | FOr a b, false => parts p a ++ parts p b
  | FImp a b, false => parts true a ++ parts false b
  | _, _ => [:: (p, f)]
  end.

Definition cases (h : hyp) :=
  match h with
  | (true, FOr a b) => Some (parts true a, parts true b)
  | (false, FAnd a b) => Some (parts false a, parts false b)
  | (true, FImp a b) => Some (parts false a, parts true b)
  | _ => None
  end.

(* The hypotheses of the two cases of the disjunction number [i]. *)
Definition split_at hs i :=
  let rest := take i hs ++ drop i.+1 hs in
  if cases (nth (true, FTop) hs i) is Some (c1, c2)
  then Some (c1 ++ rest, c2 ++ rest) else None.

Definition hclauses (hs : seq hyp) := flatten [seq cnf h.1 h.2 | h <- hs].

(* A proof: [Tableau k ts], the start clause [k] and the refutation of its
   literals; [Split i pr1 pr2], a case split on the hypothesis [i]. *)
Inductive proof := Tableau of nat & certs | Split of nat & proof & proof.

Fixpoint pcheck hs pr : bool :=
  match pr with
  | Tableau k ts => let cls := hclauses hs in
      (k < size cls) && check_all cls [::] (nth [::] cls k) ts
  | Split i pr1 pr2 => if split_at hs i is Some (hs1, hs2)
      then pcheck hs1 pr1 && pcheck hs2 pr2 else false
  end.

Definition mcheck f pr := pcheck (parts false f) pr.

Section Soundness.

Context {env : seq Prop}.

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
- apply: ssem_cprod; have [Ha|Ha] := classic (fsem env a).
    by right; apply: (IHb false) => Hb; apply: H.
  by left; apply: (IHa false).
- by apply: ssem_cprod; case: H => [/(IHa true)|/(IHb true)]; [left|right].
- by apply: ssem_cat; [apply: (IHa false) => Ha | apply: (IHb false) => Hb];
    apply: H; [left|right].
- apply: ssem_cprod; have [Ha|Ha] := classic (fsem env a).
    by right; apply: (IHb true); apply: H.
  by left; apply: (IHa false).
- have [Ha|Ha] := classic (fsem env a); last by case: H => /Ha.
  by apply: ssem_cat; [apply: (IHa true) | apply: (IHb false) => Hb; apply: H].
Qed.

Lemma lsem_compl l : lsem env l -> lsem env (compl l) -> False.
Proof. by case: l => [[] i] /= H1 H2; [apply: H2 | apply: H1]. Qed.

Lemma lsem_lemma l : ~ lsem env l -> lsem env (compl l).
Proof. by case: l => [[] i] /= H //; have [//|/H] := classic (atom env i). Qed.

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
  have [/(IHt _ _ Hm Hpath) //|/lsem_lemma Hcm] := classic (lsem env m).
  apply: IHts Hc _ _; last by exists l.
  by move=> x; rewrite inE => /orP[/eqP->|/Hpath].
Qed.

Definition hsem (h : hyp) := if h.1 then fsem env h.2 else ~ fsem env h.2.

Lemma parts_sound p f : hsem (p, f) -> {in parts p f, forall h, hsem h}.
Proof.
elim: f p => [i|||a IHa b IHb|a IHa b IHb|a IHa b IHb] [] /= H h;
  rewrite ?mem_cat ?inE; try by move=> /eqP->.
- by case/orP => [/(IHa true)|/(IHb true)]; apply; case: H.
- by case/orP => [/(IHa false)|/(IHb false)]; apply => ?; apply: H; [left|right].
- case/orP => [/(IHa true)|/(IHb false)]; apply; last by move=> Hb; apply: H.
  by have [//|Ha] := classic (fsem env a); case: H => /Ha.
Qed.

Lemma cases_sound h c1 c2 : cases h = Some (c1, c2) -> hsem h ->
  {in c1, forall x, hsem x} \/ {in c2, forall x, hsem x}.
Proof.
case: h => [[] [||| a b | a b | a b]] //= [<- <-] H.
- by case: H => [/(parts_sound true)|/(parts_sound true)]; [left|right].
- have [Ha|Ha] := classic (fsem env a); last by left; apply: (parts_sound false).
  by right; apply: (parts_sound true); apply: H.
- have [Ha|Ha] := classic (fsem env a); last by left; apply: (parts_sound false).
  by right; apply: (parts_sound false) => Hb; apply: H.
Qed.

Lemma split_sound hs i hs1 hs2 : split_at hs i = Some (hs1, hs2) ->
  {in hs, forall h, hsem h} ->
  {in hs1, forall h, hsem h} \/ {in hs2, forall h, hsem h}.
Proof.
rewrite /split_at; case E: cases => [[c1 c2]|] // [<- <-] Hhs.
have ilt : i < size hs.
  by rewrite ltnNge; apply/negP => /(nth_default (true, FTop)) e; rewrite e in E.
have Hr : {in take i hs ++ drop i.+1 hs, forall h, hsem h}.
  by move=> h; rewrite mem_cat => /orP[/mem_take|/mem_drop] /Hhs.
case: (cases_sound _ _ _ E (Hhs _ (mem_nth _ ilt))) => Hc; [left|right];
  by move=> h; rewrite mem_cat => /orP[/Hc|/Hr].
Qed.

Lemma pcheck_sound pr hs : pcheck hs pr -> {in hs, forall h, hsem h} -> False.
Proof.
elim: pr hs => [k ts|i pr1 IH1 pr2 IH2] hs /=.
  move=> /andP[kin Hts] Hhs.
  have Hcls : ssem env (hclauses hs).
    by move=> c /flatten_mapP[h /Hhs Hh]; apply: cnf_sound.
  have [_ /(_ _ _ _ Hts) Hall] := check_sound _ Hcls.
  by case: (Hall _ (Hcls _ (mem_nth [::] kin))) => m; rewrite in_nil.
case E: split_at => [[hs1 hs2]|] // /andP[H1 H2] Hhs.
by case: (split_sound _ _ _ _ E Hhs) => [/(IH1 _ H1)|/(IH2 _ H2)].
Qed.

End Soundness.

Theorem meson_sound env f pr : mcheck f pr = true -> fsem env f.
Proof.
move=> H; have [//|Hf] := classic (fsem env f).
by case: (pcheck_sound _ _ H (parts_sound false f Hf)).
Qed.

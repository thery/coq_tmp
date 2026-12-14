(* MESON-style propositional prover checked by reflection: the trusted part.

   A goal is reified as a formula [form] whose atoms are indices in an
   environment [env : seq Prop].  [mcheck] computes the definitional clausal
   form of the negated goal and checks a connection tableau (model
   elimination refutation) given as a certificate.  [meson_sound] is the
   only theorem the tactic uses; its only axiom is [Classical_Prop.classic]. *)

From Stdlib Require Import Classical_Prop.
From HB Require Import structures.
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

Scheme Equality for form.
HB.instance Definition _ := hasDecEq.Build form (compareP form_eq_dec).

(* A literal: a sign (true for positive) and a formula.  The atom of a
   clause is a subformula of the goal and means what this subformula
   means: the new atoms of the definitional clausal form need no new
   environment. *)
Definition lit := (bool * form)%type.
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

Definition lsem (l : lit) : Prop := if l.1 then fsem l.2 else ~ fsem l.2.

(* A clause holds when one of its literals holds,
   a clause set when all its clauses hold. *)
Definition csem (c : seq lit) := exists2 l, l \in c & lsem l.
Definition ssem (cs : seq (seq lit)) := forall c, c \in cs -> csem c.

End Semantics.

(* Definitional clausal form.  Read with polarity [p] (true: [f], false:
   [~ f]), a formula is a conjunction of [parts] (conjunctions are split,
   as [andcnf] in J. Harrison, Handbook of Practical Logic and Automated
   Reasoning, section 2.9) and each part a disjunction of [lits]
   (disjunctions are flattened, as [orcnf]).  A literal [(p, f)] whose [f]
   is itself a conjunction is a new atom, defined by the clauses
   [~ (p, f) \/ lits q g] for the parts [(q, g)] of [(p, f)]: one
   implication only, the one the polarity needs, as in D. A. Plaisted and
   S. Greenbaum, "A structure-preserving clause form translation",
   J. Symbolic Computation 2(3), 1986. *)
Fixpoint lits p f : seq lit :=
  match f, p with
  | FOr a b, true | FAnd a b, false => lits p a ++ lits p b
  | FImp a b, true => lits false a ++ lits true b
  | FBot, true | FTop, false => [::]
  | _, _ => [:: (p, f)]
  end.

Fixpoint parts p f : seq lit :=
  match f, p with
  | FAnd a b, true | FOr a b, false => parts p a ++ parts p b
  | FImp a b, false => parts true a ++ parts false b
  | FTop, true | FBot, false => [::]
  | _, _ => [:: (p, f)]
  end.

(* [defs d p f] : the definitions of the new atoms of [(p, f)], [d] tells
   if [(p, f)] is a literal of a clause. *)
Fixpoint defs d p f : seq (seq lit) :=
  let x := if d then [seq (~~ p, f) :: lits l.1 l.2 | l <- parts p f] else [::] in
  match f, p with
  | FAnd a b, true | FOr a b, false => x ++ defs false p a ++ defs false p b
  | FImp a b, false => x ++ defs false true a ++ defs false false b
  | FOr a b, true | FAnd a b, false => defs true p a ++ defs true p b
  | FImp a b, true => defs true false a ++ defs true true b
  | _, _ => [::]
  end.

(* The clauses of the negated goal [~ f]. *)
Definition clauses f :=
  [seq lits l.1 l.2 | l <- parts false f] ++ defs false false f.

(* Connection tableau for a literal [l] to refute, given a path of
   literals: [Red], reduction, the complement of [l] is on the path;
   [Ext k ts], extension with clause [k]: its literals other than the
   complement of [l] are refuted by [ts], with [l] added to the path. *)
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
  | m :: c, Next t ts => check cls path m t && check_all cls path c ts
  | _, _ => false
  end.

(* A certificate: a start clause [k] and the refutation of its literals. *)
Definition mcheck f (k : nat) (ts : certs) : bool :=
  let cls := clauses f in
  (k < size cls) && check_all cls [::] (nth [::] cls k) ts.

Section Soundness.

Context {env : seq Prop}.

Lemma csem_cat xs ys : csem env xs \/ csem env ys -> csem env (xs ++ ys).
Proof.
by case=> [] [l lin Hl]; exists l; rewrite // mem_cat lin ?orbT.
Qed.

Lemma ssem_cat xs ys : ssem env xs -> ssem env ys -> ssem env (xs ++ ys).
Proof. by move=> Hx Hy c; rewrite mem_cat => /orP[/Hx|/Hy]. Qed.

Lemma lits_sound p f : lsem env (p, f) -> csem env (lits p f).
Proof.
have csem1 l : lsem env l -> csem env [:: l] by exists l; rewrite ?inE.
elim: f p => [i|||a IHa b IHb|a IHa b IHb|a IHa b IHb] [] H;
  rewrite /lsem /= in H *; try exact: csem1; try by []; apply: csem_cat.
- have [Ha|Ha] := classic (fsem env a); last by left; apply: IHa.
  by right; apply: (IHb false) => Hb; apply: H.
- by case: H => [/(IHa true)|/(IHb true)]; [left|right].
- have [Ha|Ha] := classic (fsem env a); last by left; apply: IHa.
  by right; apply: (IHb true); apply: H.
Qed.

Lemma parts_sound p f : lsem env (p, f) -> {in parts p f, forall l, lsem env l}.
Proof.
elim: f p => [i|||a IHa b IHb|a IHa b IHb|a IHa b IHb] [] H l;
  rewrite /lsem /= in H; rewrite ?inE ?mem_cat //; try by move/eqP->.
- by case: H => Ha Hb /orP[/(IHa true Ha)|/(IHb true Hb)].
- by case/orP; [apply: (IHa false) | apply: (IHb false)] => Hx; apply: H; [left|right].
- have [Ha|Ha] := classic (fsem env a); last by case: H => /Ha.
  by case/orP; [apply: (IHa true) | apply: (IHb false) => Hb; apply: H].
Qed.

(* The definition of a new atom holds whatever the formula: the atom means
   its subformula. *)
Lemma def_sound p f : ssem env [seq (~~ p, f) :: lits l.1 l.2 | l <- parts p f].
Proof.
move=> _ /mapP[[q g] /= Hg ->]; have [Hf|Hf] := classic (lsem env (p, f)).
  have [l Hl Hm] := lits_sound q g (parts_sound p f Hf _ Hg).
  by exists l; rewrite // inE Hl orbT.
exists (~~ p, f); first exact: mem_head.
by case: p {Hg} Hf => [|/NNPP].
Qed.

Lemma defs_sound d p f : ssem env (defs d p f).
Proof.
elim: f d p => [i|||a IHa b IHb|a IHa b IHb|a IHa b IHb] d [] //=;
  do ?apply: ssem_cat => //; case: d => //.
- exact: (def_sound true (FAnd a b)).
- exact: (def_sound false (FOr a b)).
- exact: (def_sound false (FImp a b)).
Qed.

Lemma lsem_compl l : lsem env l -> lsem env (compl l) -> False.
Proof. by case: l => [[] i] /= H1 H2; [apply: H2 | apply: H1]. Qed.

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
  by apply: IHts Hc Hpath _; exists l.
Qed.

End Soundness.

Theorem meson_sound env f k ts : mcheck f k ts = true -> fsem env f.
Proof.
move=> /andP[kin Hts]; have [//|Hf] := classic (fsem env f).
have Hcls : ssem env (clauses f).
  move=> c; rewrite mem_cat => /orP[/mapP[l /parts_sound Hl ->]|/defs_sound//].
  by apply: lits_sound; apply: Hl.
have [_ /(_ _ _ _ Hts) Hall] := check_sound _ Hcls.
case: (Hall _ (Hcls _ (mem_nth [::] kin))) => m.
by rewrite in_nil.
Qed.

(* Decidable propositions for meson: [MesonDec P] is a proof of
   [P \/ ~ P] found by type class resolution, so with no axiom.  The
   tactics ask for an instance on each atom: an atom with one is
   decidable (it may be used classically), the others are not.  Users add
   their own with [#[export] Instance].  After itauto (Besson, ITP 2021),
   whose classes [DecP1], [DecP2] play the same role. *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq fintype.

Class MesonDec (P : Prop) : Prop := mdec : P \/ ~ P.

(* Booleans, equality on an eqType, [le] on nat. *)
#[export] Instance dec_is_true (b : bool) : MesonDec b.
Proof. by case: b; [left|right]. Qed.

#[export] Instance dec_eq (T : eqType) (x y : T) : MesonDec (x = y).
Proof. by case: (x =P y); [left|right]. Qed.

#[export] Instance dec_le (m n : nat) : MesonDec (Peano.le m n).
Proof. by case: (@leP m n); [left|right]. Qed.

(* The connectives. *)
#[export] Instance dec_True : MesonDec True.
Proof. by left. Qed.

#[export] Instance dec_False : MesonDec False.
Proof. by right. Qed.

#[export] Instance dec_and P Q : MesonDec P -> MesonDec Q -> MesonDec (P /\ Q).
Proof. rewrite /MesonDec; tauto. Qed.

#[export] Instance dec_or P Q : MesonDec P -> MesonDec Q -> MesonDec (P \/ Q).
Proof. rewrite /MesonDec; tauto. Qed.

#[export] Instance dec_imp P Q : MesonDec P -> MesonDec Q -> MesonDec (P -> Q).
Proof. rewrite /MesonDec; tauto. Qed.

#[export] Instance dec_not P : MesonDec P -> MesonDec (~ P).
Proof. rewrite /MesonDec; tauto. Qed.

#[export] Instance dec_iff P Q : MesonDec P -> MesonDec Q -> MesonDec (P <-> Q).
Proof. rewrite /MesonDec; tauto. Qed.

(* A universal bounded by a list is decidable when its body is. *)
Lemma dec_all_in (T : eqType) (P : T -> Prop) (dP : forall x, MesonDec (P x)) (s : seq T) :
  MesonDec (forall x, x \in s -> P x).
Proof.
elim: s => [|y s [IH|IH]]; first by left.
- case: (dP y) => Hy; [left => x|right => H].
    by rewrite inE => /orP[/eqP->|/IH].
  by apply: Hy; apply: H; rewrite inE eqxx.
- by right => H; apply: IH => x xs; apply: H; rewrite inE xs orbT.
Qed.

(* An existential bounded by a list is decidable when its body is. *)
Lemma dec_ex_in (T : eqType) (P : T -> Prop) (dP : forall x, MesonDec (P x)) (s : seq T) :
  MesonDec (exists2 x, x \in s & P x).
Proof.
elim: s => [|y s [IH|IH]]; first by right => -[].
- by left; case: IH => x xs Px; exists x; rewrite // inE xs orbT.
- case: (dP y) => Hy; [left; exists y; rewrite ?inE ?eqxx|right => -[x]] => //.
  by rewrite inE => /orP[/eqP->|xs] Px; [apply: Hy|apply: IH; exists x].
Qed.

(* A proposition equivalent to a decidable one is decidable. *)
Lemma dec_equiv P Q : (P <-> Q) -> MesonDec P -> MesonDec Q.
Proof. rewrite /MesonDec; tauto. Qed.

(* Quantifiers bounded on nat, quantifiers on a finType: bounded by a list. *)
#[export] Instance dec_forall_lt m (P : nat -> Prop) (dP : forall n, MesonDec (P n)) :
  MesonDec (forall n, n < m -> P n).
Proof.
apply: dec_equiv (dec_all_in _ _ dP (iota 0 m)).
by split=> H n nm; apply: H; move: nm; rewrite mem_iota.
Qed.

#[export] Instance dec_exists_lt m (P : nat -> Prop) (dP : forall n, MesonDec (P n)) :
  MesonDec (exists2 n, n < m & P n).
Proof.
apply: dec_equiv (dec_ex_in _ _ dP (iota 0 m)).
by split=> -[n nm Pn]; exists n; move: nm; rewrite ?mem_iota.
Qed.

#[export] Instance dec_forall_fin (T : finType) (P : T -> Prop) (dP : forall x, MesonDec (P x)) :
  MesonDec (forall x, P x).
Proof.
apply: dec_equiv (dec_all_in _ _ dP (enum T)).
by split=> H x => [|_]; apply: H; rewrite ?mem_enum.
Qed.

#[export] Instance dec_exists_fin (T : finType) (P : T -> Prop) (dP : forall x, MesonDec (P x)) :
  MesonDec (exists x, P x).
Proof.
apply: dec_equiv (dec_ex_in _ _ dP (enum T)).
by split=> -[x] => [_|] Px; exists x; rewrite ?mem_enum.
Qed.

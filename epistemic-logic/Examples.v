(* Examples for README.md: small uses of the main definitions and
   theorems of the development, in reading order. *)

From mathcomp Require Import all_boot.
From EpistemicLogic Require Import forms rules nd models sc decide fmp gk3c ndc.
From EpistemicLogic Require hilbert.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Definition p := Var 0.
Definition q := Var 1.

(* 1. rules.v: a calculus is a rule table.  In this toy calculus on
   natural numbers, 0 is an axiom and n.+1 follows from n. *)
Definition toy (n : nat) : seq (seq nat) :=
  if n is m.+1 then [:: [:: m]] else [:: [::]].

Example toy_derivable n : derivable toy n.
Proof.
elim: n => [|n IH]; first by apply: (Derivable (ps := [::])).
apply: (Derivable (ps := [:: n])); first exact: mem_head.
by move=> m; rewrite inE => /eqP->.
Qed.

(* The height of the derivation of n is n. *)
Example toy_height n : derivh toy n n.
Proof.
elim: n => [|n IH]; first by exists [::].
exists [:: n]; first exact: mem_head.
by move=> m; rewrite inE => /eqP->.
Qed.

(* 2. nd.v: co-reflection, a true formula is known (in IEL^- already). *)
Example co_reflection D : nd D [::] (p ⊃ K p).
Proof. by apply/ndII/ndKpos/ndA/mem_head. Qed.

(* Intuitionistic reflection, a known formula is not false (IEL only). *)
Example int_reflection : nd normal [::] (K p ⊃ ¬ ¬ p).
Proof. by apply/ndII/ndIntRefl/ndA/mem_head. Qed.

(* Falsity is not known (IEL). *)
Example not_K_bot : nd normal [::] (¬ K ⊥).
Proof. exact/ndT_empty/IELKBot. Qed.

(* 3. models.v: soundness turns a countermodel into a non-derivability
   proof.  In the one-world model where [verif] is empty, [K ⊥] holds
   (no world is seen), so [¬ K ⊥] fails and IEL^- does not derive it. *)
Definition blind : model.
Proof.
by apply: (@Model unit (fun _ _ => True) (fun _ _ => False)
  (fun _ _ => False)).
Defined.

Example not_K_bot_minus : ~ nd minus [::] (¬ K ⊥).
Proof.
move=> /soundness /(_ blind I tt) /= H.
by apply: (H _ tt I).
Qed.

(* 4. sc.v: the sequent calculus derives the same formulas, and its rules
   build derivations bottom-up. *)
Example int_reflection_sc : gen normal [::] (K p ⊃ ¬ ¬ p).
Proof. exact/ndgen_iff/int_reflection. Qed.

Example co_reflection_sc D : gen D [::] (p ⊃ K p).
Proof.
apply/genIR/genKI; apply: genA.
by rewrite unK_in_iff mem_head.
Qed.

(* Cut is admissible. *)
Example cut_use D G s t :
  gen D G s -> gen D (s :: G) t -> gen D G t.
Proof. exact: gen_cut. Qed.

(* Disjunction property: if [p ∨ q] were derivable, [p] or [q] would be. *)
Example disj D : nd D [::] (p ∨ q) -> nd D [::] p \/ nd D [::] q.
Proof. exact: disjunction_ND. Qed.

(* 5. decide.v: derivability is decided by a boolean. *)
Example decide_use D G s : nd D G s \/ ~ nd D G s.
Proof. by case: (ndP D G s); [left|right]. Qed.

(* 6. fmp.v: completeness, without excluded middle. *)
Example completeness_use D G s : entails D G s -> nd D G s.
Proof. exact: fmp.completeness. Qed.

(* Reflection rule: from [⊢ K s] infer [⊢ s]. *)
Example reflection_use D s : nd D [::] (K s) -> nd D [::] s.
Proof. exact: reflectionAdmissible. Qed.

(* 7. gk3c.v: the classical modal logic K, two-sided sequents.  The
   distribution axiom, bottom-up: the right rule of [K] keeps the unboxed
   antecedent [p ⊃ q; p]. *)
Example K_distr : gk3c [:: K (p ⊃ q); K p] [:: K q].
Proof.
apply: (gk3cKI (s := q)) (mem_head _ _) _ => /=.
apply: (gk3cIL (s := p) (t := q)) (mem_head _ _) _ _.
  by apply: (gk3cA (s := p)); rewrite !inE eqxx ?orbT.
by apply: (gk3cA (s := q)); rewrite !inE eqxx.
Qed.

(* 8. ndc.v: excluded middle holds in classical natural deduction,
   obtained here from a one-succedent sequent derivation. *)
Example excluded_middle : ndc [::] (p ∨ ¬ p).
Proof.
apply/gk3cCut_iff_ndc.
apply: (gk3cOR (s := p) (t := ¬ p)) (mem_head _ _) _.
apply: (gk3cIR (s := p) (t := ⊥)); first by rewrite !inE eqxx ?orbT.
by apply: (gk3cA (s := p)); rewrite !inE eqxx ?orbT.
Qed.

(* 9. hilbert.v: the Hilbert system of KT has the axiom T.  The file has
   its own formulas, so it is imported in a module of its own. *)
Module KTExample.
Import hilbert.

Example axiom_T : prf KT [::] (Box (Var 0) ⊃ Var 0).
Proof. exact: (lax (L := KT) (Var 0)). Qed.

End KTExample.

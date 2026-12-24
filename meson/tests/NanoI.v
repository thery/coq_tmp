From Meson Require Import MesonNanoI.

Section Props.
Variables p q r : Prop.

Lemma i01 : p -> p. Proof. nanoi. Qed.
Lemma i05 : ((p \/ q) -> r) <-> ((p -> r) /\ (q -> r)). Proof. nanoi. Qed.
Lemma i11 : ~ ~ (~ ~ p -> p). Proof. nanoi. Qed.
Lemma facts (h1 : p -> q) (h2 : q -> r) : p -> r. Proof. nanoi [h1; h2]. Qed.


(* The formulas of nano/lemma-test.elpi, where icheck's certificate
   uses IBetaR, IBetaF, IBetaS or INth (a lemma before the literal it
   reuses): the tactic passes the positions of the IBetaS to icheckp. *)
Lemma lt_moved (a0 : Prop) (a1 : Prop) :
  ((a0 /\ a1) -> (((a1 /\ a1) /\ a1) /\ a1)) .
Proof. nanoi. Qed.
Lemma lt_reordered (a0 : Prop) (a1 : Prop) (a2 : Prop) :
  (((a0 \/ a0) /\ (a1 \/ a2)) -> ((a1 \/ (a0 /\ a2)) /\ a0)) .
Proof. nanoi. Qed.
Lemma lt_first_fact
 (a0 : Prop) (a1 : Prop) (a2 : Prop) (a3 : Prop) (a4 : Prop) :
  
 ((((((a0 /\ a1) /\ (a0 \/ a1)) \/ ((a2 \/ a2) \/ (a0 /\ a3))) \/ a0) /\ ((a3 \/ (a2 \/ a2)) /\ (a4 \/ a2))) -> ((((a0 \/ a2) \/ (a2 \/ a2)) /\ ((a2 /\ a2) \/ (a3 /\ a3))) /\ (((a2 \/ a1) \/ a4) \/ a2))) 
 .
Proof. nanoi. Qed.
Lemma lt_second_fact
 (a0 : Prop) (a1 : Prop) (a2 : Prop) (a3 : Prop) (a4 : Prop) :
  
 ((((a0 \/ a1) /\ (((a0 /\ a0) /\ (a1 \/ a0)) /\ (a0 /\ a0))) /\ ((((a2 \/ (a1 \/ a3)) \/ a0) \/ (((a3 /\ a0) \/ (a4 /\ a4)) /\ a3)) /\ ((a3 /\ ((a1 /\ a0) \/ (a1 /\ a2))) /\ a0))) -> ((((a3 /\ a1) \/ (a3 /\ a1)) /\ ((a0 \/ a1) /\ (a1 \/ a4))) /\ (((a1 /\ a0) /\ a1) \/ ((a3 \/ a0) /\ (a2 /\ a3))))) 
 .
Proof. nanoi. Qed.
Lemma lt_clause_order
 (a0 : Prop) (a1 : Prop) (a2 : Prop) (a3 : Prop) (a4 : Prop) :
  
 ((((((a0 /\ a1) /\ a1) \/ a2) \/ (((a2 /\ a3) /\ (a3 \/ a2)) \/ a2)) /\ ((a2 \/ a3) /\ ((((a4 /\ a4) /\ (a3 \/ a0)) /\ a4) /\ (((a3 \/ a3) /\ a4) /\ a1)))) -> (((a0 \/ (a2 /\ a3)) /\ a3) /\ (((a4 /\ a4) \/ (a0 \/ a0)) \/ (a2 /\ (a1 \/ a2))))) 
 .
Proof. nanoi. Qed.

End Props.
Print Assumptions i11.
Print Assumptions lt_second_fact.

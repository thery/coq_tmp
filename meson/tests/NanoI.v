From Meson Require Import MesonNanoI.

Section Props.
Variables p q r : Prop.

Lemma i01 : p -> p. Proof. nanoi. Qed.
Lemma i05 : ((p \/ q) -> r) <-> ((p -> r) /\ (q -> r)). Proof. nanoi. Qed.
Lemma i11 : ~ ~ (~ ~ p -> p). Proof. nanoi. Qed.
Lemma facts (h1 : p -> q) (h2 : q -> r) : p -> r. Proof. nanoi [h1; h2]. Qed.

End Props.
Print Assumptions i11.

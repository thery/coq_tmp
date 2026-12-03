---
require: From Stdlib Require Import Arith Lia List Bool. Import ListNotations. Require Import ProofText.thesis.
by: tauto | congruence | lia | firstorder | auto
---

<!-- Today's four lines "The element z belongs to E" are left out: they
     say the types of the variables, there is nothing to prove.  xtext
     could also keep them as remarks (an item with no tag, see
     PROPOSAL.md, choice 5). -->

# Trans_Inv

Let `E : Set`{.var}. Let `R : Rel E`{.var}. Assume `Trans E R`{.hyp} (h). We prove `Trans E (Inv E R)`{.claim}.

- Let us choose arbitrarily `x y z : E`{.var}; assume `Inv E R x y`{.hyp} (h1) and `Inv E R y z`{.hyp} (h2).
  - By *h*{.just} we have `Trans E R`, that is `forall x0 y0 z0 : E, R x0 y0 -> R y0 z0 -> R x0 z0`{.claim}.
  - By *h2*{.just} we have `Inv E R y z`, that is `R z y`{.claim}.
  - By *h1*{.just} we have `Inv E R x y`, that is `R y x`{.claim}.

  By application, we have `R z x`, that is `Inv E R x z`{.claim}.
- We have proved `forall x0 y0 z0 : E, Inv E R x0 y0 -> Inv E R y0 z0 -> Inv E R x0 z0`{.claim}, that is `Trans E (Inv E R)`.

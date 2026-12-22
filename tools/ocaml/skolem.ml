(* Reference results of the skolem.ml examples. *)
open Atp;;
Format.set_margin 100000;;
let show name fm = print_string (name ^ " | "); print_fol_formula fm; print_newline ();;
show "simplify" (simplify (parse "(forall x y. P(x) \\/ (P(y) /\\ false)) ==> exists z. Q"));;
show "nnf" (nnf (parse "(forall x. P(x)) ==> ((exists y. Q(y)) <=> exists z. P(z) /\\ Q(z))"));;
show "pnf" (pnf (parse "(forall x. P(x) \\/ R(y)) ==> exists y z. Q(y) \\/ ~(exists z. P(z) /\\ Q(z))"));;
show "skolemize1" (skolemize (parse "exists y. x < y ==> forall u. exists v. x * u < y * v"));;
show "skolemize2" (skolemize (parse "forall x. P(x) ==> (exists y z. Q(y) \\/ ~(exists z. P(z) /\\ Q(z)))"));;

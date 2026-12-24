(* Reference result of the skolems.ml example. *)
open Atp;;
Format.set_margin 100000;;
List.iter (fun f -> print_fol_formula f; print_newline ())
  (skolemizes [parse "exists x y. x + y = 2"; parse "forall x. exists y. x + 1 = y"]);;
List.iter (fun f -> print_fol_formula f; print_newline ())
  (skolemizes [parse "forall x. exists y. P(x,y) /\\ f(y) = x"; parse "exists x. forall y. exists z. Q(x,f(y),z)"]);;

(* Reference results of the examples of lcfprop.ml and folderived.ml (in
   order): the conclusions of the theorems. *)
open Atp;;
Format.set_margin 100000;;
let pt s th = print_string (s ^ " | "); print_fol_formula (concl th); print_string "\n"; Format.print_flush ();;
let tm = parset;;
pt "lcftaut 1" (lcftaut (parse "(p ==> q) \\/ (q ==> p)"));;
pt "lcftaut 2" (lcftaut (parse "p /\\ q <=> ((p <=> q) <=> p \\/ q)"));;
pt "lcftaut 3" (lcftaut (parse "((p <=> q) <=> r) <=> (p <=> (q <=> r))"));;
pt "icongruence" (icongruence (tm "s") (tm "t") (tm "f(s,g(s,t,s),u,h(h(s)))") (tm "f(s,g(t,t,s),u,h(h(t)))"));;
pt "ispec 1" (ispec (tm "y") (parse "forall x y z. x + y + z = z + y + x"));;
pt "isubst 1" (isubst (tm "x + x") (tm "2 * x") (parse "x + x = x ==> x = 0") (parse "2 * x = x ==> x = 0"));;
pt "isubst 2" (isubst (tm "x + x") (tm "2 * x") (parse "(x + x = y + y) ==> (y + y + y = x + x + x)") (parse "2 * x = y + y ==> y + y + y = x + 2 * x"));;
pt "ispec 2" (ispec (tm "x") (parse "forall x y z. x + y + z = y + z + z"));;
pt "ispec 3" (ispec (tm "x") (parse "forall x. x = x"));;
pt "ispec 4" (ispec (tm "w + y + z") (parse "forall x y z. x + y + z = y + z + z"));;
pt "ispec 5" (ispec (tm "x + y + z") (parse "forall x y z. x + y + z = y + z + z"));;
pt "ispec 6" (ispec (tm "x + y + z") (parse "forall x y z. nothing_much"));;
(* isubst 3: in folderived.ml a partial application (three arguments), which only prints a function. *)
pt "isubst 4" (isubst (tm "x + x") (tm "2 * x") (parse "(exists x. x = 2) <=> exists y. y + x + x = y + y + y") (parse "(exists x. x = 2) <=> (exists y. y + 2 * x = y + y + y)"));;
pt "isubst 5" (isubst (tm "x") (tm "y") (parse "(forall z. x = z) <=> (exists x. y < z) /\\ (forall y. y < x)") (parse "(forall z. y = z) <=> (exists x. y < z) /\\ (forall y'. y' < y)"));;
pt "ispec 7" (ispec (tm "x'") (parse "forall x x' x''. x + x' + x'' = 0"));;
pt "ispec 8" (ispec (tm "x''") (parse "forall x x' x''. x + x' + x'' = 0"));;
pt "ispec 9" (ispec (tm "x' + x''") (parse "forall x x' x''. x + x' + x'' = 0"));;
pt "ispec 10" (ispec (tm "x + x' + x''") (parse "forall x x' x''. x + x' + x'' = 0"));;
pt "ispec 11" (ispec (tm "2 * x") (parse "forall x x'. x + x' = x' + x"));;

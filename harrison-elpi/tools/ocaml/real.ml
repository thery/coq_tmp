(* Reference results of the real.ml examples (in order). *)
open Atp;;
Format.set_margin 100000;;
let show name f s = print_string (name ^ " | " ^ s ^ " | "); print_fol_formula (f (parse s)); print_string "\n@@\n";;
show "real_qelim" real_qelim "exists x. x^4 + x^2 + 1 = 0";;
show "real_qelim" real_qelim "exists x. x^3 - x^2 + x - 1 = 0";;
show "real_qelim" real_qelim "exists x y. x^3 - x^2 + x - 1 = 0 /\\ y^3 - y^2 + y - 1 = 0 /\\ ~(x = y)";;
show "real_qelim" real_qelim "exists x. x^2 - 3 * x + 2 = 0 /\\ 2 * x - 3 = 0";;
show "real_qelim" real_qelim "forall a f k. (forall e. k < e ==> f < a * e) ==> f <= a * k";;
show "real_qelim" real_qelim "exists x. a * x^2 + b * x + c = 0";;
show "real_qelim" real_qelim "forall a b c. (exists x. a * x^2 + b * x + c = 0) <=> b^2 >= 4 * a * c";;
show "real_qelim" real_qelim "forall a b c. (exists x. a * x^2 + b * x + c = 0) <=> a = 0 /\\ (b = 0 ==> c = 0) \\/ ~(a = 0) /\\ b^2 >= 4 * a * c";;
show "real_qelim" real_qelim "1 < 2 /\\ (forall x. 1 < x ==> 1 < x^2) /\\ (forall x y. 1 < x /\\ 1 < y ==> 1 < x * (1 + 2 * y))";;
show "real_qelim'" real_qelim' "forall d. (exists c. forall a b. (a = d /\\ b = c) \\/ (a = c /\\ b = 1) ==> a^2 = b) <=> d^4 = 1";;

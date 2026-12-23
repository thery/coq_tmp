(* The group example at the end of real.ml: input and result. *)
open Atp;;
Format.set_margin 100000;;
let grp_eqs = complete_and_simplify ["1"; "*"; "i"] (map parse ["1 * x = x"; "i(x) * x = 1"; "(x * y) * z = x * y * z"]);;
let grp_fm = list_conj (map grpform grp_eqs);;
print_string "grp | "; print_fol_formula grp_fm; print_string " | "; print_fol_formula (real_qelim grp_fm); print_string "\n";;

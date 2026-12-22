(* Print askolemize(Not(generalize fm)) for a formula. *)
open Atp;;
Format.set_margin 100000;;
print_fol_formula (askolemize (Not (generalize (parse Sys.argv.(1))))); print_newline ();;

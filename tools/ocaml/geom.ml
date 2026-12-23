(* Reference results of the geom.ml examples (in order). *)
open Atp;;
Format.set_margin 100000;;
let pf s fm = print_string (s ^ " | "); print_fol_formula fm; print_string "\n";;
let pb s b = print_string (s ^ " | " ^ (if b then "true" else "false") ^ "\n");;
pf "coordinate" (coordinate (parse "collinear(a,b,c) ==> collinear(b,a,c)"));;
List.iter (fun (n, z) -> pb ("translation " ^ n) (grobner_decide (invariant_under_translation (n, z)))) coordinations;;
List.iter (fun (n, z) -> pb ("rotation " ^ n) (grobner_decide (invariant_under_rotation (n, z)))) coordinations;;
pf "real_qelim" (real_qelim (parse "forall x y. exists s c. s^2 + c^2 = 1 /\\ s * x + c * y = 0"));;
List.iter (fun (n, z) -> pb ("scaling " ^ n) (grobner_decide (invariant_under_scaling (n, z)))) coordinations;;
List.iter (fun (n, z) -> pb ("shearing " ^ n) (grobner_decide (invariant_under_shearing (n, z)))) coordinations;;
pb "originate 1" (grobner_decide (originate (parse "is_midpoint(m,a,c) /\\ perpendicular(a,c,m,b) ==> lengths_eq(a,b,b,c)")));;
pb "originate 2" (grobner_decide (originate (parse "parallel(a,b,d,c) /\\ parallel(a,d,b,c) /\\ is_intersection(e,a,c,b,d) ==> lengths_eq(a,e,e,c)")));;
pb "originate 3" (grobner_decide (originate (parse "parallel(a,b,d,c) /\\ parallel(a,d,b,c) /\\ is_intersection(e,a,c,b,d) /\\ ~collinear(a,b,c) ==> lengths_eq(a,e,e,c)")));;
let simson = parse "lengths_eq(o,a,o,b) /\\ lengths_eq(o,a,o,c) /\\ lengths_eq(o,a,o,d) /\\ collinear(e,b,c) /\\ collinear(f,a,c) /\\ collinear(g,a,b) /\\ perpendicular(b,c,d,e) /\\ perpendicular(a,c,d,f) /\\ perpendicular(a,b,d,g) ==> collinear(e,f,g)";;
let vars = ["g_y"; "g_x"; "f_y"; "f_x"; "e_y"; "e_x"; "d_y"; "d_x"; "c_y"; "c_x"; "b_y"; "b_x"; "o_x"]
and zeros = ["a_x"; "a_y"; "o_y"];;
let pl s l = print_string (s ^ " | "); List.iter (fun f -> print_fol_formula f; print_string " ;; ") l; print_string "\n";;
pl "wu simson" (wu simson vars zeros);;
pl "wu simson 2" (wu simson (vars @ zeros) []);;
let pappus = parse "collinear(a1,b2,d) /\\ collinear(a2,b1,d) /\\ collinear(a2,b3,e) /\\ collinear(a3,b2,e) /\\ collinear(a1,b3,f) /\\ collinear(a3,b1,f) ==> collinear(d,e,f)";;
let vars = ["f_y"; "f_x"; "e_y"; "e_x"; "d_y"; "d_x"; "b3_y"; "b2_y"; "b1_y"; "a3_x"; "a2_x"; "a1_x"]
and zeros = ["a1_y"; "a2_y"; "a3_y"; "b1_x"; "b2_x"; "b3_x"];;
pl "wu pappus" (wu pappus vars zeros);;

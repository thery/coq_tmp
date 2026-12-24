(* Reference results of the three complex.ml examples whose numbers pass
   62 bits (in the order of complex.ml), with their times. *)
open Atp;;
Format.set_margin 100000;;
let show name f s =
  let t0 = Unix.gettimeofday () in
  let r = f (parse s) in
  let t1 = Unix.gettimeofday () in
  print_string (name ^ " | " ^ s ^ " | "); print_fol_formula r;
  Printf.printf "\n(%.3f s)\n@@\n%!" (t1 -. t0);;
show "complex_qelim" complex_qelim "~(forall x1 y1 x2 y2 x3 y3 x0 y0 x0' y0'. (x1 - x0)^2 + (y1 - y0)^2 = (x2 - x0)^2 + (y2 - y0)^2 /\\ (x2 - x0)^2 + (y2 - y0)^2 = (x3 - x0)^2 + (y3 - y0)^2 /\\ (x1 - x0')^2 + (y1 - y0')^2 = (x2 - x0')^2 + (y2 - y0')^2 /\\ (x2 - x0')^2 + (y2 - y0')^2 = (x3 - x0')^2 + (y3 - y0')^2 ==> x0 = x0' /\\ y0 = y0')";;
show "complex_qelim" complex_qelim "forall m n x u t cu ct. t - u = n /\\ 27 * t * u = m^3 /\\ ct^3 = t /\\ cu^3 = u /\\ x = ct - cu ==> x^3 + m * x = n";;
show "complex_qelim" complex_qelim "forall m n x u t. t - u = n /\\ 27 * t * u = m^3 ==> exists ct cu. ct^3 = t /\\ cu^3 = u /\\ (x = ct - cu ==> x^3 + m * x = n)";;

(* Size of the numbers met by one procedure on one formula (with the
   measuring build of tools/num-sizes.sh): drv_numsize PROC FORMULA. *)
open Atp;;
let () =
  let fm = parse Sys.argv.(2) in
  let devnull = open_out "/dev/null" in
  let out = Unix.dup Unix.stdout in
  Unix.dup2 (Unix.descr_of_out_channel devnull) Unix.stdout;
  (match Sys.argv.(1) with
   | "integer_qelim" -> ignore (integer_qelim fm)
   | "natural_qelim" -> ignore (natural_qelim fm)
   | "complex_qelim" -> ignore (complex_qelim fm)
   | "complex_qelim_all" -> ignore (complex_qelim (generalize fm))
   | "real_qelim" -> ignore (real_qelim fm)
   | "real_qelim'" -> ignore (real_qelim' fm)
   | "grobner_decide" -> ignore (grobner_decide fm)
   | p -> failwith ("unknown procedure " ^ p));
  flush stdout; Unix.dup2 out Unix.stdout;
  Printf.printf "%d bits (raw %d), %d operations\n" !nw_result !nw_raw !nw_ops;;

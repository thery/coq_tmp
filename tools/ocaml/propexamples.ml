(* Reference formulas of propexamples.ml, and timings: drv_propexamples NAME. *)
open Atp;;
Format.set_margin 100000;;
let show fm = print_prop_formula fm; print_newline ();;
let time name f x = let t = Unix.gettimeofday () in let r = f x in
  Printf.printf "%s | %b | %.3f s\n%!" name r (Unix.gettimeofday () -. t);;
let tests = [
  "tautology (ramsey 3 3 5)", (fun () -> tautology (ramsey 3 3 5));
  "tautology (ramsey 3 3 6)", (fun () -> tautology (ramsey 3 3 6));
  "tautology (prime 7)", (fun () -> tautology (prime 7));
  "tautology (mk_adder_test 3 2)", (fun () -> tautology (mk_adder_test 3 2));
  "dptaut (prime 11)", (fun () -> dptaut (prime 11));
  "dplltaut (prime 11)", (fun () -> dplltaut (prime 11));
  "dplitaut (prime 11)", (fun () -> dplitaut (prime 11));
  "dplltaut (prime 9)", (fun () -> dplltaut (prime 9));
  "dplltaut (mk_adder_test 4 2)", (fun () -> dplltaut (mk_adder_test 4 2));
  "dplltaut (prime 13)", (fun () -> dplltaut (prime 13));
  "dplltaut (prime 17)", (fun () -> dplltaut (prime 17));
  "dptaut (ramsey 3 3 6)", (fun () -> dptaut (ramsey 3 3 6));
  "dplltaut (ramsey 3 3 6)", (fun () -> dplltaut (ramsey 3 3 6))];;
if Array.length Sys.argv = 1 then begin
  show (ramsey 3 3 4);
  let [x; y; out; c] = map mk_index ["X"; "Y"; "OUT"; "C"] in
  show (ripplecarry x y c out 2);
  show (prime 7);
  show (mk_adder_test 2 1)
end else time Sys.argv.(1) (List.assoc Sys.argv.(1) tests) ();;

(* Reference results of the stal.ml examples: drv_stal [NAME]. *)
open Atp;;
Format.set_margin 100000;;
let p = parse_prop_formula;;
let pp fm = print_prop_formula fm;;
let show_trig ((a,b),cs) =
  print_string "("; pp a; print_string ","; pp b; print_string ") -> ";
  List.iter (fun (c,d) -> print_string "("; pp c; print_string ","; pp d; print_string ")") cs;
  print_newline ();;
let tests = [
  "mk_adder_test 6 3", (fun () -> mk_adder_test 6 3);
  "mk_adder_test 4 2", (fun () -> mk_adder_test 4 2);
  "mk_adder_test 2 1", (fun () -> mk_adder_test 2 1);
  "mk_adder_test 3 2", (fun () -> mk_adder_test 3 2);
  "mk_adder_test 3 1", (fun () -> mk_adder_test 3 1);
  "ramsey 3 3 4", (fun () -> ramsey 3 3 4);
  "prime 7", (fun () -> prime 7);
  "prime 11", (fun () -> prime 11);
  "prime 9", (fun () -> prime 9);
  "ramsey 3 3 6", (fun () -> ramsey 3 3 6);
  "ramsey 3 3 5", (fun () -> ramsey 3 3 5);
  "p \\/ ~p", (fun () -> p "p \\/ ~p");
  "p \\/ q ==> p", (fun () -> p "p \\/ q ==> p");
  "((p ==> q) ==> p) ==> p", (fun () -> p "((p ==> q) ==> p) ==> p");
  "p /\\ q <=> ((p <=> q) <=> p \\/ q)", (fun () -> p "p /\\ q <=> ((p <=> q) <=> p \\/ q)");
  "(p <=> q) <=> ((p ==> q) ==> (q ==> p) ==> false) ==> false",
     (fun () -> p "(p <=> q) <=> ((p ==> q) ==> (q ==> p) ==> false) ==> false")];;
if Array.length Sys.argv = 1 then begin
  List.iter (fun s -> print_endline ("triggers " ^ s); List.iter show_trig (triggers (p s)))
    ["p <=> (q /\\ r)"; "p <=> (q \\/ r)"; "p <=> (q ==> r)"; "p <=> (q <=> r)"]
end else begin
  let t = Unix.gettimeofday () in
  let r = (try string_of_bool (stalmarck ((List.assoc Sys.argv.(1) tests) ())) with Failure s -> s) in
  Printf.printf "%s | %s | %.3f s\n%!" Sys.argv.(1) r (Unix.gettimeofday () -. t)
end;;

(* Reference results of defcnf.ml and dp.ml examples. *)
open Atp;;
Format.set_margin 100000;;
let p = parse_prop_formula;;
let showl name l = print_string (name ^ " | "); List.iter (fun c -> print_string "["; List.iter (fun f -> print_prop_formula f; print_string ";") c; print_string "] ") l; print_newline ();;
showl "defcnf" (mk_defcnf maincnf (p "(p \\/ (q /\\ ~r)) /\\ s"));;
showl "defcnfs" (defcnfs (p "(p \\/ (q /\\ ~r)) /\\ s"));;
showl "cnf" (simpcnf (p "p <=> (q <=> r)"));;
List.iter (fun s -> Printf.printf "%s | %b %b %b\n" s (dptaut (p s)) (dplltaut (p s)) (dplitaut (p s)))
  ["p \\/ ~p"; "p \\/ q ==> p"; "(p ==> q) \\/ (q ==> p)"; "((p ==> q) ==> p) ==> p"; "p /\\ ~p"];;

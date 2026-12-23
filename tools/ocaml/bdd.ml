(* Reference results of the bdd.ml examples: drv_bdd [NAME], the answer and
   the number of BDD nodes made (the node counter, from 2). *)
open Atp;;
let p = parse_prop_formula;;
let nodes (Bdd((_,_,n),_)) = n;;
let bddtautn fm = let ((b,_),r) = mkbdd (mk_bdd (<),undefined) fm in r = 1, nodes b;;
let ebddtautn fm =
  let l,r = try dest_nimp fm with Failure _ -> True,fm in
  let eqs,noneqs = partition (can dest_iffdef) (conjuncts l) in
  let defs,fm' = sort_defs [] (map dest_iffdef eqs) (itlist mk_imp noneqs r) in
  let ((b,_),r) = mkbdds undefined (mk_bdd (<),undefined) defs fm' in r = 1, nodes b;;
let tests = [
  "bddtaut", "mk_adder_test 4 2", (fun () -> mk_adder_test 4 2);
  "ebddtaut", "prime 101", (fun () -> prime 101);
  "ebddtaut", "mk_adder_test 9 5", (fun () -> mk_adder_test 9 5);
  "bddtaut", "prime 7", (fun () -> prime 7);
  "bddtaut", "prime 9", (fun () -> prime 9);
  "bddtaut", "ramsey 3 3 5", (fun () -> ramsey 3 3 5);
  "bddtaut", "ramsey 3 3 6", (fun () -> ramsey 3 3 6);
  "ebddtaut", "prime 11", (fun () -> prime 11);
  "ebddtaut", "prime 9", (fun () -> prime 9);
  "ebddtaut", "mk_adder_test 4 2", (fun () -> mk_adder_test 4 2);
  "bddtaut", "p /\\ q <=> ((p <=> q) <=> p \\/ q)", (fun () -> p "p /\\ q <=> ((p <=> q) <=> p \\/ q)");
  "bddtaut", "p \\/ q ==> p", (fun () -> p "p \\/ q ==> p");
  "ebddtaut", "(p <=> q /\\ r) /\\ (q <=> s) ==> (p ==> s)", (fun () -> p "(p <=> q /\\ r) /\\ (q <=> s) ==> (p ==> s)")];;
List.iter (fun (t, name, f) ->
  if Array.length Sys.argv = 1 || Sys.argv.(1) = name then begin
    let fm = f () in
    let t0 = Unix.gettimeofday () in
    let (r, n) = (if t = "bddtaut" then bddtautn else ebddtautn) fm in
    Printf.printf "%s %s | %b | %d nodes | %.3f s\n%!" t name r n (Unix.gettimeofday () -. t0) end) tests;;

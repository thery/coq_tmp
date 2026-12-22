(* Run the completion examples of completion.ml: print the equations and the time. *)
open Atp;;
Format.set_margin 100000;;
let show name wts eqs =
  let t = Sys.time () in
  let r = complete_and_simplify wts (List.map parse eqs) in
  Printf.printf "%s | %d equations | %.3f\n" name (List.length r) (Sys.time () -. t);
  List.iter (fun e -> print_fol_formula e; print_newline ()) r;;
let () =
  let eqs = List.map parse ["1 * x = x"; "i(x) * x = 1"; "(x * y) * z = x * y * z"] in
  let ord = lpo_ge (weight ["1"; "*"; "i"]) in
  let t = Sys.time () in
  let eqs' = complete ord (eqs,[],unions(allpairs critical_pairs eqs eqs)) in
  Printf.printf "group complete | %d equations | %.3f\n" (List.length eqs') (Sys.time () -. t);
  printert (rewrite eqs' (parset "i(x * i(x)) * (i(i((y * z) * u) * y) * i(u))")); print_newline ();
  Printf.printf "critical pairs f(f(x)) = g(x): %d\n" (List.length (let e = parse "f(f(x)) = g(x)" in critical_pairs e e));
  show "group" ["1"; "*"; "i"] ["1 * x = x"; "i(x) * x = 1"; "(x * y) * z = x * y * z"];
  show "inverse" ["1"; "*"; "i"] ["i(a) * (a * b) = b"];
  show "central groupoid" ["*"] ["(a * b) * (b * c) = b"];
  show "example 9" ["1"; "*"; "f"; "g"] ["f(a,a*b) = b"; "g(a*b,b) = a"; "1 * a = a"; "a * 1 = a"];
  show "example 7" ["h"; "g"; "f"] ["f(a,f(b,c,a),d) = c"; "f(a,b,c) = g(a,b)"; "g(a,b) = h(b)"];;

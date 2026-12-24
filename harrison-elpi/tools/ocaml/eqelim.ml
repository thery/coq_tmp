(* Reference results of the eqelim.ml examples: drv_eqelim [NAME]. *)
open Atp;;
Format.set_margin 100000;;
let emeson fm = meson (equalitize fm);;
let probs = [
  "abelian", "meson", "(forall x. P(1,x,x)) /\\ (forall x. P(x,x,1)) /\\ (forall u v w x y z. P(x,y,u) /\\ P(y,z,w) ==> (P(x,w,v) <=> P(u,z,v))) ==> forall a b c. P(a,b,c) ==> P(b,a,c)";
  "equivalence", "meson", "(forall x. R(x,x)) /\\ (forall x y. R(x,y) ==>  R(y,x)) /\\ (forall x y z. R(x,y) /\\ R(y,z) ==> R(x,z)) <=> (forall x y. R(x,y) <=> (forall z. R(x,z) <=> R(y,z)))";
  "wishnu", "bmeson", "(exists x. x = f(g(x)) /\\ forall x'. x' = f(g(x')) ==> x = x') <=> (exists y. y = g(f(y)) /\\ forall y'. y' = g(f(y')) ==> y = y')";
  "wishnu", "emeson", "(exists x. x = f(g(x)) /\\ forall x'. x' = f(g(x')) ==> x = x') <=> (exists y. y = g(f(y)) /\\ forall y'. y' = g(f(y')) ==> y = y')";
  "group2", "bmeson", "(forall x y z. x * (y * z) = (x * y) * z) /\\ (forall x. e * x = x) /\\ (forall x. i(x) * x = e) ==> forall x. x * i(x) = e";
  "ewd", "bmeson", "(forall x. f(x) ==> g(x)) /\\ (exists x. f(x)) /\\ (forall x y. g(x) /\\ g(y) ==> x = y) ==> forall y. g(y) ==> f(y)";
  "ewd", "emeson", "(forall x. f(x) ==> g(x)) /\\ (exists x. f(x)) /\\ (forall x y. g(x) /\\ g(y) ==> x = y) ==> forall y. g(y) ==> f(y)";
  "group1", "bmeson", "(forall x y z. x * (y * z) = (x * y) * z) /\\ (forall x. e * x = x) /\\ (forall x. i(x) * x = e) ==> forall x. x * e = x"];;
let provers = ["meson", meson; "bmeson", bmeson; "emeson", emeson];;
List.iter (fun (name, pr, s) ->
  if Array.length Sys.argv = 1 || Sys.argv.(1) = name then begin
    let t = Unix.gettimeofday () in
    let r = String.concat "," (List.map string_of_int (List.assoc pr provers (parse s))) in
    Printf.printf "%s %s | %s | %.3f s\n%!" pr name r (Unix.gettimeofday () -. t) end) probs;;
let cl = map (fun s -> parse s) ["f(x) = g(y)"; "~P(f(a),x)"; "x = h(y)"];;
let show name c = print_string (name ^ " | "); List.iter (fun f -> print_fol_formula f; print_string " ") c; print_newline ();;
show "modify_E" (modify_E cl);;
List.iter (show "modify_S") (modify_S cl);;
show "modify_T" (modify_T cl);;
List.iter (show "brand") (brand [cl]);;

(* Reference results of the paramodulation.ml examples: drv_paramodulation
   [NAME] prints the answer on stderr and, on stdout, one line "n used; m
   unused." per given clause (paraloop). wishnu was left out: no answer
   after 12 min. *)
open Atp;;
let probs = [
  "idempotent", "(forall x. f(f(x)) = f(x)) /\\ (forall x. exists y. f(y) = x) ==> forall x. f(x) = x";
  "ewd", "(forall x. f(x) ==> g(x)) /\\ (exists x. f(x)) /\\ (forall x y. g(x) /\\ g(y) ==> x = y) ==> forall y. g(y) ==> f(y)";
  "cc", "f(f(f(f(f(c))))) = c /\\ f(f(f(c))) = c ==> f(c) = c";
  "trans", "a = b /\\ b = c ==> f(a) = f(c)"];;
List.iter (fun (name, s) ->
  if Array.length Sys.argv = 1 || Sys.argv.(1) = name then begin
    let t = Unix.gettimeofday () in
    let r = String.concat "," (List.map string_of_bool (paramodulation (parse s))) in
    Printf.eprintf "%s | %s | %.3f s\n%!" name r (Unix.gettimeofday () -. t) end) probs;;

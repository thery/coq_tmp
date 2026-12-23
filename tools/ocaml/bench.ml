(* Timing driver: drv_bench PROVER ARG R [FORMULA] builds the problem once
   (generation or parsing), then runs the procedure R times. *)
open Atp;;

(* Resolution with the set of support, as at the end of resolution.ml: that
   definition is in an example section, so it is not in the batch build. *)
let sos_resolution fm =
  let fm1 = askolemize(Not(generalize fm)) in
  map (fun d -> resloop(partition (exists positive) (simpcnf(specialize(pnf (list_conj d)))))) (simpdnf fm1);;
let sortrules =
 ["sort(X,Y) :- perm(X,Y),sorted(Y)"; "sorted(nil)"; "sorted(X::nil)";
  "sorted(X::Y::Z) :- X <= Y, sorted(Y::Z)"; "perm(nil,nil)";
  "perm(X::Y,U::V) :- delete(U,X::Y,Z), perm(Z,V)"; "delete(X,X::Y,Y)";
  "delete(X,Y::Z,Y::W) :- delete(X,Z,W)"; "0 <= X"; "S(X) <= S(Y) :- X <= Y"];;
let () =
  let prover = Sys.argv.(1) and arg = Sys.argv.(2) and r = int_of_string Sys.argv.(3) in
  let fo () = parse Sys.argv.(4) in
  let gen () = match String.split_on_char ' ' arg with
    | ["prime"; n] -> prime (int_of_string n)
    | ["ramsey"; s; t; n] -> ramsey (int_of_string s) (int_of_string t) (int_of_string n)
    | ["mk_adder_test"; n; k] -> mk_adder_test (int_of_string n) (int_of_string k)
    | _ -> failwith "unknown generator" in
  let group = List.map parse ["1 * x = x"; "i(x) * x = 1"; "(x * y) * z = x * y * z"] in
  let job : unit -> unit = match prover with
    | "tautology" -> let f = gen () in fun () -> ignore (tautology f)
    | "dptaut" -> let f = gen () in fun () -> ignore (dptaut f)
    | "dplltaut" -> let f = gen () in fun () -> ignore (dplltaut f)
    | "stalmarck" -> let f = gen () in fun () -> ignore (try stalmarck f with Failure _ -> false)
    | "gilmore" -> let f = fo () in fun () -> ignore (gilmore f)
    | "davisputnam" -> let f = fo () in fun () -> ignore (davisputnam f)
    | "tab" -> let f = fo () in fun () -> ignore (tab f)
    | "resolution" -> let f = fo () in fun () -> ignore (sos_resolution f)
    | "meson" -> let f = fo () in fun () -> ignore (meson f)
    | "bddtaut" -> let f = gen () in fun () -> ignore (bddtaut f)
    | "ebddtaut" -> let f = gen () in fun () -> ignore (ebddtaut f)
    | "hornprove" -> let f = fo () in fun () -> ignore (hornprove f)
    | "prolog" | "elpi-prolog" -> fun () -> ignore (prolog sortrules "sort(S(S(S(S(0))))::S(0)::0::S(S(0))::S(0)::nil,X)")
    | "emeson" -> let f = equalitize (fo ()) in fun () -> ignore (meson f)
    | "bmeson" -> let f = fo () in fun () -> ignore (bmeson f)
    | "paramodulation" -> let f = fo () in fun () -> ignore (paramodulation f)
    | "complete" -> fun () ->
        ignore (complete (lpo_ge (weight ["1"; "*"; "i"])) (group, [], unions (allpairs critical_pairs group group)))
    | "complete_and_simplify" -> fun () -> ignore (complete_and_simplify ["1"; "*"; "i"] group)
    | _ -> failwith "unknown prover" in
  for _ = 1 to r do job () done;;

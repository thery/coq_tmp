(* Timing driver: drv_bench PROVER ARG R [FORMULA] builds the problem once
   (generation or parsing), then runs the procedure R times. *)
open Atp;;

(* Resolution with the set of support, as at the end of resolution.ml: that
   definition is in an example section, so it is not in the batch build. *)
let sos_resolution fm =
  let fm1 = askolemize(Not(generalize fm)) in
  map (fun d -> resloop(partition (exists positive) (simpcnf(specialize(pnf (list_conj d)))))) (simpdnf fm1);;
let () =
  let prover = Sys.argv.(1) and arg = Sys.argv.(2) and r = int_of_string Sys.argv.(3) in
  let fo () = parse Sys.argv.(4) in
  let gen () = match String.split_on_char ' ' arg with
    | ["prime"; n] -> prime (int_of_string n)
    | ["ramsey"; s; t; n] -> ramsey (int_of_string s) (int_of_string t) (int_of_string n)
    | _ -> failwith "unknown generator" in
  let group = List.map parse ["1 * x = x"; "i(x) * x = 1"; "(x * y) * z = x * y * z"] in
  let job : unit -> unit = match prover with
    | "tautology" -> let f = gen () in fun () -> ignore (tautology f)
    | "dptaut" -> let f = gen () in fun () -> ignore (dptaut f)
    | "dplltaut" -> let f = gen () in fun () -> ignore (dplltaut f)
    | "gilmore" -> let f = fo () in fun () -> ignore (gilmore f)
    | "davisputnam" -> let f = fo () in fun () -> ignore (davisputnam f)
    | "tab" -> let f = fo () in fun () -> ignore (tab f)
    | "resolution" -> let f = fo () in fun () -> ignore (sos_resolution f)
    | "meson" -> let f = fo () in fun () -> ignore (meson f)
    | "complete" -> fun () ->
        ignore (complete (lpo_ge (weight ["1"; "*"; "i"])) (group, [], unions (allpairs critical_pairs group group)))
    | "complete_and_simplify" -> fun () -> ignore (complete_and_simplify ["1"; "*"; "i"] group)
    | _ -> failwith "unknown prover" in
  for _ = 1 to r do job () done;;

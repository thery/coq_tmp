(* First-order provers on named problems: drv_fo PROVER PROBLEM-FORMULA. *)
open Atp;;
let provers = [
  "gilmore", (fun f -> string_of_int (gilmore f));
  "davisputnam", (fun f -> string_of_int (davisputnam f));
  "prawitz", (fun f -> string_of_int (prawitz f));
  "tab", (fun f -> string_of_int (tab f));
  "splittab", (fun f -> String.concat "," (List.map string_of_int (splittab f)));
  "resolution", (fun f -> String.concat "," (List.map string_of_bool (resolution f)));
  "meson", (fun f -> String.concat "," (List.map string_of_int (meson f)));
  "presolution", (fun f -> String.concat "," (List.map string_of_bool (presolution f)))];;
let () =
  let fm = parse Sys.argv.(2) in
  let devnull = open_out "/dev/null" in
  let t = Unix.gettimeofday () in
  Unix.dup2 (Unix.descr_of_out_channel devnull) Unix.stdout |> ignore;
  let r = List.assoc Sys.argv.(1) provers fm in
  let dt = Unix.gettimeofday () -. t in
  Printf.eprintf "%s | %.3f\n%!" r dt;;

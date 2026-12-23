(* Counts of the set-of-support resolution of Harrison's code on one problem,
   for comparison with the Elpi version (doc, Fifth pass): build like
   bench.ml (cp to ocaml-build/drv_cnt.ml, ocamlfind ocamlopt -package
   num,unix -linkpkg atp.cmx drv_cnt.ml), run drv_cnt FORMULA. *)
open Atp;;
let steps = ref 0 and rcalls = ref 0 and news_n = ref 0 and inc = ref 0 and setup = ref 0.0 and loop = ref 0.0 and ncl = ref 0;;
let rec resloop2 (used,unused) =
  match unused with
    [] -> failwith "No proof found"
  | cl::ros ->
      incr steps;
      let used' = insert cl used in
      let news = itlist(@) (mapfilter (fun c -> incr rcalls; resolve_clauses cl c) used') [] in
      news_n := !news_n + length news;
      if mem [] news then true
      else (inc := !inc + length news; resloop2(used',itlist (incorporate cl) news ros));;
let () =
  let fm = parse Sys.argv.(1) in
  let t0 = Sys.time () in
  for _ = 1 to 100 do
  let fm1 = askolemize(Not(generalize fm)) in
  let ds = simpdnf fm1 in
  List.iter (fun d -> let t = Sys.time () in
     let (p,n) = partition (exists positive) (simpcnf(specialize(pnf (list_conj d)))) in
     ncl := !ncl + length p + length n;
     let t1 = Sys.time () in setup := !setup +. t1 -. t;
     ignore (resloop2 (p,n)); loop := !loop +. Sys.time () -. t1) ds
  done;
  Printf.printf "per run: total %.5f setup %.5f loop %.5f clauses %d steps %d resolve_clauses %d resolvents %d incorporated %d\n"
   ((Sys.time () -. t0)/.100.) (!setup/.100.) (!loop/.100.) (!ncl/100) (!steps/100) (!rcalls/100) (!news_n/100) (!inc/100)

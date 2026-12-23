(* meson on the steps of long proofs: the tables of bench/STEPS.md.

   [ocaml bench/steps/report.ml MOD1 .. MODn] reads bench/steps/probes_MOD.txt
   (one goal tried per line, see steps.ml) and the logs
   bench/steps/log/MOD_C.txt ([Tactic call ID TAG ran for T secs .. (success)]),
   and prints Markdown:
   - per module: long proofs, goals tried, goals run (an anomaly or a
     killed run leaves some unrun), goals closed (by any of the three
     attempts; by meson alone), sentences that can be saved, proofs that
     become one meson call;
   - the best examples, the failures (for the sample of meson_why).
   Sentences saved: in each proof, the closed goals whose branch is not
   inside the branch of another closed goal; each saves the sentences of
   its branch but one (the meson call). *)

#use "topfind";;
#require "str";;

type probe = {
  id : string; lemma : string; k : int; n : int; lines : int; first : bool;
  facts : string; goal : string; script : string; j : int;
}

let read_lines f =
  if not (Sys.file_exists f) then [] else begin
    let ic = open_in f in
    let l = ref [] in
    (try while true do l := input_line ic :: !l done with End_of_file -> close_in ic);
    List.rev !l
  end

let probes m =
  List.filter_map (fun l -> match String.split_on_char '\t' l with
      | [id; lemma; k; n; lines; first; _nf; facts; goal; script; _c; j] ->
        Some { id; lemma; k = int_of_string k; n = int_of_string n;
               lines = int_of_string lines; first = first = "1"; facts; goal; script;
               j = int_of_string j }
      | _ -> None) (read_lines (Printf.sprintf "bench/steps/probes_%s.txt" m))

(* the logs read: the chunks and the reruns (MOD_C.txt, MOD_rK.txt), or
   with STEPS_LOG=T only MOD_T.txt (a sample run again after a change of
   meson) *)
let logs = match Sys.getenv_opt "STEPS_LOG" with
  | Some t -> "_" ^ Str.quote t ^ "\\.txt$"
  | None -> "_r?[0-9]+\\.txt$"

(* results: id -> list of (tag, time, success) *)
let results m =
  let h = Hashtbl.create 997 in
  let re = Str.regexp "^Tactic call \\([^ ]+\\) \\([a-z0-9]+\\) ran for \\([0-9.]+\\) secs .*(\\(success\\|failure\\))$" in
  let files = Sys.readdir "bench/steps/log" |> Array.to_list
              |> List.filter (fun f -> Str.string_match (Str.regexp (Str.quote m ^ logs)) f 0) in
  List.iter (fun f -> List.iter (fun l ->
      if Str.string_match re l 0 then
        let id = Str.matched_group 1 l and tag = Str.matched_group 2 l in
        let t = float_of_string (Str.matched_group 3 l) and ok = Str.matched_group 4 l = "success" in
        let old = try Hashtbl.find h id with Not_found -> [] in
        Hashtbl.replace h id ((tag, t, ok) :: old)) (read_lines ("bench/steps/log/" ^ f))) files;
  h

let closed res p = try List.exists (fun (_, _, ok) -> ok) (Hashtbl.find res p.id) with Not_found -> false
let closed_by res p tag = try List.exists (fun (t, _, ok) -> ok && t = tag) (Hashtbl.find res p.id) with Not_found -> false
let ran res p = Hashtbl.mem res p.id
let first_tac res p =
  let l = try Hashtbl.find res p.id with Not_found -> [] in
  match List.find_opt (fun (t, _, ok) -> ok && t = "l1") l,
        List.find_opt (fun (t, _, ok) -> ok && t = "alone") l,
        List.find_opt (fun (t, _, ok) -> ok && t = "lemmas") l with
  | Some (_, t, _), _, _ -> "meson", t
  | _, Some (_, t, _), _ -> "meson []", t
  | _, _, Some (_, t, _) -> "meson [" ^ String.concat "; " (String.split_on_char ' ' p.facts) ^ "]", t
  | _ -> "", 0.

(* the closed goals not inside another closed goal's branch *)
let outermost res ps =
  let c = List.filter (closed res) ps in
  List.filter (fun p -> not (List.exists (fun q -> q.lemma = p.lemma && q != p
                                                   && q.k <= p.k && p.j <= q.j && (q.k < p.k || q.j > p.j)) c)) c

let () =
  let mods = List.tl (Array.to_list Sys.argv) in
  let all = ref [] in
  Printf.printf "| module | long proofs | goals tried | run | closed | closed by meson alone | closed, >= 2 sentences | sentences saved | of | proofs in 1 call |\n|---|---|---|---|---|---|---|---|---|---|\n";
  let tot = Array.make 9 0 in
  List.iter (fun m ->
      let ps = probes m and res = results m in
      let lemmas = List.sort_uniq compare (List.map (fun p -> p.lemma) ps) in
      let run = List.filter (ran res) ps in
      let cl = List.filter (closed res) ps in
      let alone = List.filter (fun p -> closed_by res p "l1" || closed_by res p "alone") ps in
      let big = List.filter (fun p -> p.n >= 2) cl in
      let om = outermost res ps in
      let saved = List.fold_left (fun s p -> s + p.n - 1) 0 om in
      let total_sent = List.fold_left (fun s p -> if p.first then s + p.n else s) 0 ps in
      let one = List.filter (fun p -> p.first) cl in
      let v = [| List.length lemmas; List.length ps; List.length run; List.length cl; List.length alone;
                 List.length big; saved; total_sent; List.length one |] in
      Array.iteri (fun i x -> tot.(i) <- tot.(i) + x) v;
      Printf.printf "| %s | %s |\n" m (String.concat " | " (Array.to_list (Array.map string_of_int v)));
      all := List.map (fun p -> (m, p, res)) ps @ !all) mods;
  Printf.printf "| total | %s |\n\n" (String.concat " | " (Array.to_list (Array.map string_of_int tot)));
  (* proofs in one call *)
  Printf.printf "### Proofs that become one meson call\n\n";
  List.iter (fun (m, p, res) -> if p.first && closed res p then
                let tac, t = first_tac res p in
                Printf.printf "- %s.%s (%d sentences, %d lines): `%s` (%.2f s)\n" m p.lemma p.n p.lines tac t)
    (List.rev !all);
  (* best examples: outermost closed goals, most sentences, one per lemma *)
  Printf.printf "\n### Closed goals by sentences replaced (outermost, one per lemma)\n\n";
  let om = List.concat_map (fun m ->
      let ps = List.filter_map (fun (m', p, r) -> if m' = m then Some (p, r) else None) !all in
      match ps with [] -> [] | (_, r) :: _ ->
        List.map (fun p -> (m, p, r)) (outermost r (List.map fst ps))) mods in
  let om = List.sort (fun (_, p, _) (_, q, _) -> compare (q.n, String.length q.script) (p.n, String.length p.script)) om in
  let seen = Hashtbl.create 17 in
  List.iter (fun (m, p, res) ->
      if not (Hashtbl.mem seen p.lemma) then begin
        Hashtbl.add seen p.lemma ();
        let tac, t = first_tac res p in
        Printf.printf "EX\t%s.%s\t%d\t%s\t%.2f\t%s\t%s\n" m p.lemma p.n tac t p.goal p.script
      end) om;
  (* failures, for the sample *)
  List.iter (fun (m, p, res) ->
      if ran res p && not (closed res p) then Printf.printf "FAIL\t%s\t%s\t%d\n" m p.id p.n) (List.rev !all)

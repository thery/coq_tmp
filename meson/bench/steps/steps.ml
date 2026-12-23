(* meson on the steps of long proofs (bench/STEPS.md): the generator.

   Run with [ocaml bench/steps/steps.ml CMD ..] (bench/steps/run.sh does).

   Input: the goal dump of fcc (coq-lsp, plugin goaldump) on the copy
   S_M.v of a module M: one JSON record per sentence, with its text, its
   position and the goals after it (focused goals and the stack of
   bullets and braces).

   A proof is the sentences between a statement (no goal before, a goal
   after) and the sentence that ends it (no goal after).  Its tactic
   sentences are the sentences of the proof but [Proof.], the bullets and
   the braces.  Its length is the number of lines holding a tactic
   sentence; the proof is long when this is >= 3 (env STEPS_MIN): 517
   proofs of mathcomp boot + Corelib ssrbool, ssrfun (>= 4 lines with
   the line of [Qed]).

   For each tactic sentence i of a long proof, the goal tried is the first
   goal before i (the one that i works on, the default goal selector of
   mathcomp being 1).  With T(k) the number of open goals after the
   sentence k (focused + stack), the branch of i ends at the first j >= i
   such that T(j) = T(i-1) - 1: the goal and all the goals it spawned are
   closed.  The sentences i .. j are what one meson call would replace.

   Commands:
   - [ids DUMP]: the identifiers of the long proofs, one per line (for
     bench/steps/Classify.v);
   - [gen M DUMP SRC FACTS OUT PROBES N]: OUT_c.v is SRC with, before every
     tactic sentence of a long proof, three attempts (in [Fail], as in
     bench/boot): [meson], [meson []] and [meson [facts of the branch]]
     (the identifiers of the sentences i .. j that are in FACTS, the
     output of Classify.v); PROBES gets one line per goal tried:
     [id lemma k n lines first nfacts facts goal script c j], tab-separated
     (j: the last sentence of the branch);
     the proofs are cut in chunks c of about N goals. *)

#use "topfind";;
#require "yojson";;
#require "str";;

module J = Yojson.Safe.Util

type sent = {
  raw : string;
  bp : int;              (* byte offset of the start *)
  line : int;
  goals : Yojson.Safe.t; (* `Null outside a proof *)
}

let read_dump f =
  let l = ref [] in
  Seq.iter (fun j ->
      let raw = J.member "raw" j |> J.to_string in
      let line = J.member "range" j |> J.member "start" |> J.member "line" |> J.to_int in
      let bp = match J.member "ast" j with
        | `Null -> -1
        | a -> J.member "loc" a |> J.member "bp" |> J.to_int in
      l := { raw; bp; line; goals = J.member "goals" j } :: !l)
    (Yojson.Safe.seq_from_file f);
  Array.of_list (List.rev !l)

let in_proof s = s.goals <> `Null

let total s = match s.goals with
  | `Null -> 0
  | g ->
    let n = List.length (J.member "goals" g |> J.to_list) in
    List.fold_left (fun n p -> match p with
        | `List [a; b] -> n + List.length (J.to_list a) + List.length (J.to_list b)
        | _ -> n) n (J.member "stack" g |> J.to_list)

let focused s = match s.goals with
  | `Null -> []
  | g -> J.member "goals" g |> J.to_list

let trim = String.trim
let is_struct s =
  let r = trim s.raw in
  r = "{" || r = "}" || Str.string_match (Str.regexp "^[-+*]+$") r 0
  || Str.string_match (Str.regexp "^[0-9]+ *: *[{]$") r 0
let is_proof_kw s = Str.string_match (Str.regexp "^Proof\\b") (trim s.raw) 0

(* the proofs: (statement index, last index) *)
let proofs a =
  let n = Array.length a in
  let res = ref [] in
  let i = ref 0 in
  while !i < n do
    if in_proof a.(!i) && (!i = 0 || not (in_proof a.(!i - 1))) then begin
      let j = ref (!i + 1) in
      while !j < n && in_proof a.(!j) do incr j done;
      res := (!i, min !j (n - 1)) :: !res; i := !j
    end else incr i
  done;
  List.rev !res

let name_of s =
  let r = Str.regexp
      "^\\(#\\[[^]]*\\] *\\)?\\(Local \\|Global \\)?\\(Lemma\\|Theorem\\|Corollary\\|Fact\\|Remark\\|Proposition\\|Definition\\|Let\\|Example\\|Fixpoint\\|Instance\\|Program Definition\\)[ \n]+\\([A-Za-z_][A-Za-z0-9_']*\\)" in
  let t = trim s.raw in
  if Str.string_match r t 0 then Some (Str.matched_group 4 t) else None

(* tactic sentences of the proof (st, en) *)
let tactics a (st, en) =
  List.filter (fun k -> not (is_struct a.(k)) && not (is_proof_kw a.(k)))
    (List.init (max 0 (en - st - 1)) (fun k -> st + 1 + k))

let nlines a ks = List.length (List.sort_uniq compare (List.map (fun k -> a.(k).line) ks))

let min_lines = try int_of_string (Sys.getenv "STEPS_MIN") with _ -> 3

let long_proofs a =
  List.filter_map (fun (st, en) ->
      match name_of a.(st) with
      | Some nm ->
        let ks = tactics a (st, en) in
        if nlines a ks >= min_lines then Some (nm, st, en, ks) else None
      | None -> None) (proofs a)

let ident_re = Str.regexp "[A-Za-z_][A-Za-z0-9_']*\\(\\.[A-Za-z_][A-Za-z0-9_']*\\)*"
let idents s =
  let l = ref [] in
  let p = ref 0 in
  (try while true do
       let q = Str.search_forward ident_re s !p in
       let w = Str.matched_string s in
       l := w :: !l; p := q + String.length w
     done with Not_found -> ());
  List.rev !l

(* the branch of the tactic sentence k: (last index, its tactic sentences) *)
let branch a en ks k =
  let t0 = total a.(k - 1) in
  let rec find j = if j > en then None
    else if in_proof a.(j) && total a.(j) <= t0 - 1 then Some j
    else if not (in_proof a.(j)) then Some j
    else find (j + 1) in
  match find k with
  | None -> None
  | Some j -> Some (j, List.filter (fun x -> x >= k && x <= j) ks)

let one_line s =
  String.map (fun c -> if c = '\n' || c = '\t' then ' ' else c) s
  |> Str.global_replace (Str.regexp " +") " "

let goal_text g =
  let hyps = J.member "hyps" g |> J.to_list |> List.map (fun h ->
      String.concat " " (J.member "names" h |> J.to_list |> List.map J.to_string)
      ^ " : " ^ (J.member "ty" h |> J.to_string)) in
  one_line (String.concat "; " hyps ^ " |- " ^ (J.member "ty" g |> J.to_string))

let uniq l =
  let h = Hashtbl.create 17 in
  List.filter (fun x -> if Hashtbl.mem h x then false else (Hashtbl.add h x (); true)) l

let attempt id tag tac =
  Printf.sprintf "Fail (cut True; [intros _; once (time \"%s %s\" (timeout 5 (solve [%s]))) | ]; fail). " id tag tac

let () =
  match Array.to_list Sys.argv |> List.tl with
  | ["ids"; dump] ->
    let a = read_dump dump in
    List.iter (fun (_, _, _, ks) ->
        List.iter (fun k -> List.iter print_endline (idents a.(k).raw)) ks)
      (long_proofs a)
  | ["gen"; m; dump; src; facts; out; probes; csize] ->
    let csize = int_of_string csize in
    let a = read_dump dump in
    let fh = Hashtbl.create 97 in
    let ic = open_in facts in
    (try while true do
         match String.split_on_char ' ' (input_line ic) with
         | ["CL"; x] -> Hashtbl.replace fh x ()
         | _ -> ()
       done with End_of_file -> close_in ic);
    let ic = open_in_bin src in
    let text = really_input_string ic (in_channel_length ic) in
    close_in ic;
    (* chunks of whole proofs, about csize goals each *)
    (* STEPS_WHY=FILE: only the goals whose ids are in FILE, with
       meson_why (bench/MesonWhy.v) in place of the three attempts *)
    let idset v = match Sys.getenv_opt v with
      | None -> None
      | Some f -> let w = Hashtbl.create 97 in
        let ic = open_in f in
        (try while true do Hashtbl.replace w (input_line ic) () done with End_of_file -> close_in ic);
        Some w in
    let why = idset "STEPS_WHY" in
    (* STEPS_ONLY=FILE: the three attempts only on the goals listed in FILE *)
    let only = idset "STEPS_ONLY" in
    let chunks = Hashtbl.create 7 in
    let chunk = ref 0 and inchunk = ref 0 in
    let po = open_out probes in
    List.iter (fun (nm, _st, en, ks) ->
        if !inchunk >= csize then (incr chunk; inchunk := 0);
        let first = List.hd ks in
        List.iter (fun k ->
            match focused a.(k - 1), branch a en ks k with
            | g :: _, Some (j, bks) when a.(k).bp >= 0 ->
              let id = Printf.sprintf "%s.%s.%d" m nm k in
              let script = String.concat " " (List.map (fun x -> trim a.(x).raw) bks) in
              let fs = uniq (List.filter (Hashtbl.mem fh) (List.concat_map (fun x -> idents a.(x).raw) bks)) in
              let tacs = match why with
                | Some w when not (Hashtbl.mem w id) -> ""
                | Some _ ->
                  Printf.sprintf "Fail (intros; first [timeout 5 (elpi meson_why \"%s\"%s) | idtac \"WHY %s why-timeout\"]; fail). "
                    id (String.concat "" (List.map (fun f -> " (@" ^ f ^ ")") fs)) id
                | None when (match only with Some o -> not (Hashtbl.mem o id) | None -> false) -> ""
                | None ->
                  attempt id "l1" "meson" ^ attempt id "alone" "meson []" ^
                         (if fs = [] then "" else
                            attempt id "lemmas" ("meson [" ^ String.concat "; " (List.map (fun f -> "@" ^ f) fs) ^ "]")) in
              let l = try Hashtbl.find chunks !chunk with Not_found -> [] in
              if tacs <> "" then Hashtbl.replace chunks !chunk ((a.(k).bp, tacs) :: l); incr inchunk;
              Printf.fprintf po "%s\t%s\t%d\t%d\t%d\t%d\t%d\t%s\t%s\t%s\t%d\t%d\n" id nm k (List.length bks)
                (nlines a bks) (if k = first then 1 else 0) (List.length fs)
                (String.concat " " fs) (goal_text g) (one_line script) !chunk j
            | _ -> ()) ks) (long_proofs a);
    close_out po;
    (* OUT_c.v: the copy with the attempts of chunk c, inserted from the end *)
    if out <> "-" then Hashtbl.iter (fun c ins ->
        let ins = List.sort (fun (x, _) (y, _) -> compare y x) ins in
        let buf = ref text in
        List.iter (fun (p, s) ->
            let t = !buf in
            buf := String.sub t 0 p ^ s ^ String.sub t p (String.length t - p)) ins;
        let oc = open_out_bin (Printf.sprintf "%s_%d.v" out c) in
        output_string oc !buf; close_out oc) chunks
  | ["long"; dump] ->
    (* the long proofs: name, number of lines, of tactic sentences *)
    let a = read_dump dump in
    List.iter (fun (nm, _, _, ks) -> Printf.printf "%s %d %d\n" nm (nlines a ks) (List.length ks))
      (long_proofs a)
  | ["stats"; dump] ->
    (* every proof: name, lines with a tactic sentence, tactic sentences,
       lines from the statement to the end *)
    let a = read_dump dump in
    List.iter (fun (st, en) -> match name_of a.(st) with
        | Some nm -> let ks = tactics a (st, en) in
          Printf.printf "%s %d %d %d\n" nm (nlines a ks) (List.length ks)
            (a.(en).line - a.(st).line + 1)
        | None -> ()) (proofs a)
  | _ -> prerr_endline "usage: see the header"; exit 2

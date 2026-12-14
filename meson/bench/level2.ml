(* level2: candidates for a future first-order (level 2) bench, from the
   sources of mathcomp boot.

   Usage: ocaml bench/level2.ml DIR f1.v ... fn.v > bench/LEVEL2.md

   A lemma is a candidate when its proof, between [Proof.] and [Qed.], is
   short (at most 120 characters, comments removed) and only combines
   other lemmas: its words are [by], [move], [apply], [exact], [done],
   numbers, names introduced by [=>] and the names it cites; its symbols
   are among [: / => ; . ( ) _ [] //]; it cites at least one lemma.  Any
   other tactic word ([other_tactics]: rewrite, case, elim, have, ...) or
   symbol (simplification [/=], [//=], intro patterns [[a b]], ...)
   excludes it.  The cited lemmas are the remaining words
   that are neither intro names nor binders of the statement; section
   variables may be listed as cited too (text scan only). *)

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic; s

let find s i p =
  let n = String.length s and m = String.length p in
  let rec go i =
    if i + m > n then None
    else if String.sub s i m = p then Some i else go (i + 1) in
  go i

(* Remove the comments, nested. *)
let uncomment s =
  let b = Buffer.create (String.length s) and d = ref 0 and i = ref 0 in
  let n = String.length s in
  while !i < n do
    if !i + 1 < n && s.[!i] = '(' && s.[!i + 1] = '*' then (incr d; i := !i + 2)
    else if !i + 1 < n && s.[!i] = '*' && s.[!i + 1] = ')' && !d > 0 then (decr d; i := !i + 2)
    else (if !d = 0 then Buffer.add_char b s.[!i]; incr i)
  done;
  Buffer.contents b

(* [at s i p] : the string p is in s at position i. *)
let at s i p =
  i + String.length p <= String.length s && String.sub s i (String.length p) = p

let is_id c = match c with
  | 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' | '\'' -> true | _ -> false

(* Words and symbols of a script. *)
let tokens s =
  let n = String.length s in
  let rec go i acc =
    if i >= n then List.rev acc
    else if s.[i] = ' ' || s.[i] = '\n' || s.[i] = '\t' then go (i + 1) acc
    else if is_id s.[i] then begin
      let j = ref i in
      while !j < n && (is_id s.[!j] || s.[!j] = '.' && !j + 1 < n && is_id s.[!j + 1]) do incr j done;
      go !j (String.sub s i (!j - i) :: acc)
    end else
      let sym = List.find_opt (fun p -> at s i p)
          ["//="; "/="; "//"; "=>"; "[]"; "->"; "<-"] in
      match sym with
      | Some p -> go (i + String.length p) (p :: acc)
      | None -> go (i + 1) (String.make 1 s.[i] :: acc) in
  go 0 []

let tactic_words = ["by"; "move"; "apply"; "exact"; "done"]
let other_tactics = ["rewrite"; "case"; "elim"; "have"; "suff"; "suffices"; "wlog";
  "congr"; "do"; "first"; "last"; "try"; "repeat"; "set"; "pose"; "split";
  "left"; "right"; "exists"; "unlock"; "under"; "over"; "unfold"; "simpl";
  "in"; "lia"; "ring"; "field"; "nia"; "auto"; "eauto"; "trivial";
  "reflexivity"; "symmetry"; "transitivity"; "intros"; "intro"; "induction";
  "destruct"; "injection"; "inversion"; "discriminate"; "subst";
  "constructor"; "assumption"; "contradiction"; "exfalso"; "tauto";
  "intuition"; "firstorder"; "easy"; "now"; "clear"; "generalize";
  "specialize"; "abstract"; "vm_compute"; "compute"; "native_compute"]
let symbols = [":"; "/"; "=>"; ";"; "."; "("; ")"; "_"; "[]"; "//"]

(* [cited binders script] : the cited lemmas, or None if not a candidate. *)
let cited binders script =
  let ts = tokens script in
  let rec go intro locals acc = function
    | [] -> Some (List.rev acc)
    | "=>" :: r -> go true locals acc r
    | (";" | "." | "/") :: r -> go false locals acc r
    | t :: r when List.mem t symbols -> go intro locals acc r
    | t :: _ when List.mem t other_tactics -> None
    | t :: r when List.mem t tactic_words -> go false locals acc r
    | t :: r when t.[0] >= '0' && t.[0] <= '9' -> go intro locals acc r
    | t :: r when is_id t.[0] ->
        if intro then go intro (t :: locals) acc r
        else if List.mem t locals || List.mem t acc then go intro locals acc r
        else go intro locals (t :: acc) r
    | _ -> None in
  match go false binders [] ts with
  | Some (_ :: _ as l) -> Some l
  | _ -> None

let keywords = ["Lemma "; "Theorem "; "Corollary "; "Fact "; "Remark "]

(* The lemmas of a file: name, binders (words before the first colon),
   proof script. *)
let lemmas s =
  let n = String.length s in
  let res = ref [] and i = ref 0 in
  while !i < n do
    let at_kw = List.find_opt (fun k -> at s !i k
                                         && (!i = 0 || s.[!i - 1] = '\n')) keywords in
    (match at_kw with
     | Some k ->
         let a = !i + String.length k in
         let j = ref a in
         while !j < n && is_id s.[!j] do incr j done;
         let name = String.sub s a (!j - a) in
         (match find s !j ":", find s !j "Proof.", find s !j "Qed." with
          | Some c, Some p, Some q when c < p && p < q ->
              let next = List.filter_map (fun k -> find s (!j) ("\n" ^ k)) keywords in
              if List.for_all (fun x -> x > q) next then begin
                let binders = List.filter (fun t -> is_id t.[0]) (tokens (String.sub s !j (c - !j))) in
                let script = String.trim (String.sub s (p + 6) (q - p - 6)) in
                res := (name, binders, script) :: !res
              end
          | _ -> ());
         i := !j
     | None -> incr i)
  done;
  List.rev !res

let () =
  let dir = Sys.argv.(1) in
  let files = List.tl (List.tl (Array.to_list Sys.argv)) in
  let rows = ref [] and counts = ref [] in
  List.iter (fun f ->
      let ls = lemmas (uncomment (read_file (Filename.concat dir f))) in
      let ok = List.filter_map (fun (name, binders, script) ->
          if String.length script > 120 then None
          else Option.map (fun c -> (f, name, c)) (cited binders script)) ls in
      counts := (f, List.length ls, List.length ok) :: !counts;
      rows := !rows @ ok)
    files;
  print_string "# Level 2 candidates (mathcomp boot)\n\n\
    Lemmas whose proof only combines other lemmas, found by\n\
    `bench/level2.ml` (criterion in its header): a future first-order bench\n\
    (prove the lemma from the lemmas its proof cites).\n\n\
    | file | lemmas with a proof | candidates |\n|---|---|---|\n";
  List.iter (fun (f, a, b) -> Printf.printf "| %s | %d | %d |\n" f a b) (List.rev !counts);
  print_string "\n| file | lemma | cited lemmas |\n|---|---|---|\n";
  List.iter (fun (f, n, c) -> Printf.printf "| %s | %s | %s |\n" f n (String.concat " " c)) !rows

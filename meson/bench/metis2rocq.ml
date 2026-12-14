(* metis2rocq: the problems of Metis (J. Hurd, src/problems.sml of
   https://github.com/gilith/metis, MIT license) as Rocq definitions.

   Usage: ocaml bench/metis2rocq.ml problems.sml Metis.v > out_of_scope.md

   The propositional problems (only atoms without arguments, T, F, ~, /\,
   \/, ==>, <=>) are written to Metis.v as
   [Definition metis_NAME := forall a b ... : Prop, formula.], with their
   name, collection and comments; the others are listed on the standard
   output with the reason why they are out of scope.  Metis' connectives
   are all right associative, from the tightest: ~, /\, \/, ==>, <=>; the
   output is fully parenthesized. *)

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic; s

(* [find s i p] : the position of the string p in s from i, if any. *)
let find s i p =
  let n = String.length s and m = String.length p in
  let rec go i =
    if i + m > n then None
    else if String.sub s i m = p then Some i else go (i + 1) in
  go i

(* [strings s] : the SML strings of s (no escapes in problems.sml). *)
let strings s =
  let r = ref [] and i = ref 0 in
  (try while true do
     match find s !i "\"" with
     | None -> raise Exit
     | Some a ->
         (match find s (a + 1) "\"" with
          | None -> raise Exit
          | Some b -> r := String.sub s (a + 1) (b - a - 1) :: !r; i := b + 1)
   done with Exit -> ());
  List.rev !r

type problem = { name : string; coll : string; comments : string list;
                 goal : string }

(* The problems, with their collection (the last [mkProblems "c"]). *)
let problems s =
  let rec go i coll acc =
    let next_coll = find s i "mkProblems \"" and next_pb = find s i "{name = \"" in
    match next_coll, next_pb with
    | Some c, Some p when c < p ->
        let e = Option.get (find s (c + 12) "\"") in
        go e (String.sub s (c + 12) (e - c - 12)) acc
    | _, Some p ->
        let e = Option.get (find s (p + 9) "\"") in
        let name = String.sub s (p + 9) (e - p - 9) in
        let c0 = Option.get (find s (Option.get (find s e "comments =")) "[") in
        let c1 = Option.get (find s c0 "goal =") in
        let comments = strings (String.sub s c0 (c1 - c0)) in
        let g0 = Option.get (find s c1 "`") in
        let g1 = Option.get (find s (g0 + 1) "`") in
        let goal = String.sub s (g0 + 1) (g1 - g0 - 1) in
        go g1 coll ({ name; coll; comments; goal } :: acc)
    | _, None -> List.rev acc in
  go 0 "" []

(* Tokens: identifiers and symbols. *)
let is_id c = match c with
  | 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' | '\'' -> true | _ -> false

let tokens g =
  let n = String.length g in
  let rec go i acc =
    if i >= n then List.rev acc
    else match g.[i] with
      | ' ' | '\n' | '\t' | '\r' -> go (i + 1) acc
      | c when is_id c ->
          let j = ref i in
          while !j < n && is_id g.[!j] do incr j done;
          go !j (String.sub g i (!j - i) :: acc)
      | _ ->
          let sym = List.find_opt (fun p -> find g i p = Some i)
              ["==>"; "<=>"; "/\\"; "\\/"] in
          (match sym with
           | Some p -> go (i + String.length p) (p :: acc)
           | None -> go (i + 1) (String.make 1 g.[i] :: acc)) in
  go 0 []

type form = Atom of string | Not of form | Bin of string * form * form

exception Out of string

(* Recursive descent on the propositional fragment. *)
let parse toks =
  let ts = ref toks in
  let peek () = match !ts with t :: _ -> Some t | [] -> None in
  let pop () = match !ts with t :: r -> ts := r; t | [] -> raise (Out "syntax") in
  let rec bin ops sub () =
    let a = sub () in
    match peek () with
    | Some t when t = fst ops -> ignore (pop ()); Bin (snd ops, a, bin ops sub ())
    | _ -> a
  and iff () = bin ("<=>", "<->") imp ()
  and imp () = bin ("==>", "->") disj ()
  and disj () = bin ("\\/", "\\/") conj ()
  and conj () = bin ("/\\", "/\\") unary ()
  and unary () =
    match pop () with
    | "~" -> Not (unary ())
    | "(" -> let f = iff () in if pop () <> ")" then raise (Out "syntax"); f
    | "!" | "?" -> raise (Out "quantifiers")
    | t when is_id t.[0] ->
        (match peek () with
         | Some u when is_id u.[0] || u = "(" ->
             raise (Out "atoms with arguments (first order)")
         | _ -> Atom t)
    | _ -> raise (Out "syntax") in
  if List.mem "=" toks then raise (Out "equality");
  if List.exists (fun t -> t = "!" || t = "?") toks then raise (Out "quantifiers");
  let f = iff () in
  if !ts <> [] then raise (Out "first order syntax");
  f

let rec atoms acc = function
  | Atom ("T" | "F") -> acc
  | Atom a -> if List.mem a acc then acc else acc @ [a]
  | Not f -> atoms acc f
  | Bin (_, a, b) -> atoms (atoms acc a) b

let rec rocq = function
  | Atom "T" -> "True"
  | Atom "F" -> "False"
  | Atom a -> a
  | Not f -> "~ " ^ rocq f
  | Bin (o, a, b) -> "(" ^ rocq a ^ " " ^ o ^ " " ^ rocq b ^ ")"

let ident name = "metis_" ^ String.map (fun c -> if is_id c then c else '_') name

let () =
  let pbs = problems (read_file Sys.argv.(1)) in
  let oc = open_out Sys.argv.(2) in
  Printf.fprintf oc
    "(* The propositional problems of Metis (J. Hurd), src/problems.sml of\n   \
     https://github.com/gilith/metis (MIT license), generated by\n   \
     bench/metis2rocq.ml; the others are listed in BENCH.md. *)\n\n";
  let n = ref 0 in
  List.iter (fun p ->
      match parse (tokens p.goal) with
      | f ->
          incr n;
          Printf.fprintf oc "(* %s (collection %s)%s *)\n" p.name p.coll
            (String.concat "" (List.map (fun c -> "\n   " ^ c) p.comments));
          let xs = atoms [] f in
          Printf.fprintf oc "Definition %s := %s%s.\n\n" (ident p.name)
            (if xs = [] then "" else "forall " ^ String.concat " " xs ^ " : Prop, ")
            (rocq f)
      | exception Out why -> Printf.printf "| %s | %s | %s |\n" p.name p.coll why)
    pbs;
  close_out oc;
  Printf.eprintf "%d problems, %d propositional\n" (List.length pbs) !n

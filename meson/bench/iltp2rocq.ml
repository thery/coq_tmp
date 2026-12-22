(* iltp2rocq: translate a propositional ILTP (TPTP fof) problem into a
   Rocq definition.
   Usage: ocaml bench/iltp2rocq.ml NAME FILE.p
   prints
     (* status: S *)
     Definition NAME := forall (x_p x_q : Prop), ax1 -> .. -> conjecture.
   where S is the intuitionistic status of the problem ("Status (intuit.)"
   in the header: Theorem, Non-Theorem, Unsolved).  Atoms [p] become
   [x_p] (no clash with Rocq names).  Connectives: ~ & | => <= <=> <~>
   ~| ~& $true $false; [&] and [|] associate, the others are fully
   parenthesised in TPTP. *)

type tok = LP | RP | COMMA | DOT | NOT | BIN of string | ID of string | EOF

let is_id c = match c with
  | 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' | '$' -> true | _ -> false

(* The tokens of a string without comments. *)
let lex s =
  let n = String.length s in
  let rec go i acc =
    if i >= n then List.rev (EOF :: acc) else
    let sub k = if i + k <= n then String.sub s i k else "" in
    match s.[i] with
    | ' ' | '\t' | '\n' | '\r' -> go (i + 1) acc
    | '(' -> go (i + 1) (LP :: acc)
    | ')' -> go (i + 1) (RP :: acc)
    | ',' -> go (i + 1) (COMMA :: acc)
    | '.' -> go (i + 1) (DOT :: acc)
    | _ when sub 3 = "<=>" || sub 3 = "<~>" -> go (i + 3) (BIN (sub 3) :: acc)
    | _ when sub 2 = "=>" || sub 2 = "<=" || sub 2 = "~|" || sub 2 = "~&" ->
        go (i + 2) (BIN (sub 2) :: acc)
    | '~' -> go (i + 1) (NOT :: acc)
    | '&' -> go (i + 1) (BIN "&" :: acc)
    | '|' -> go (i + 1) (BIN "|" :: acc)
    | c when is_id c ->
        let j = ref i in
        while !j < n && is_id s.[!j] do incr j done;
        go !j (ID (String.sub s i (!j - i)) :: acc)
    | c -> failwith (Printf.sprintf "lex: unexpected %c" c)
  in
  go 0 []

(* Remove the comment lines (starting with %) and keep the status. *)
let read_file f =
  let ic = open_in f in
  let b = Buffer.create 4096 and status = ref "Unknown" in
  (try while true do
    let l = input_line ic in
    if String.length l > 0 && l.[0] = '%' then begin
      let key = "% Status (intuit.) :" in
      let k = String.length key in
      if String.length l >= k && String.sub l 0 k = key then
        status := String.trim (String.sub l k (String.length l - k))
    end else (Buffer.add_string b l; Buffer.add_char b '\n')
  done with End_of_file -> close_in ic);
  Buffer.contents b, !status

type form = Atom of string | Top | Bot | Not of form | Bin of string * form * form

let atoms = Hashtbl.create 17
let atom_list = ref []

(* formula := unary (binop formula)?, with & and | chains *)
let rec formula ts =
  let a, ts = unary ts in
  match ts with
  | BIN op :: ts ->
      let b, ts = formula ts in Bin (op, a, b), ts
  | _ -> a, ts
and unary ts = match ts with
  | NOT :: ts -> let a, ts = unary ts in Not a, ts
  | LP :: ts ->
      (match formula ts with a, RP :: ts -> a, ts | _ -> failwith "parse: )")
  | ID "$true" :: ts -> Top, ts
  | ID "$false" :: ts -> Bot, ts
  | ID x :: ts ->
      if not (Hashtbl.mem atoms x) then (Hashtbl.add atoms x (); atom_list := x :: !atom_list);
      Atom x, ts
  | _ -> failwith "parse: formula"

let rec rocq f = match f with
  | Atom x -> "x_" ^ x
  | Top -> "True"
  | Bot -> "False"
  | Not a -> "~ " ^ rocq a
  | Bin (op, a, b) ->
      let p s = "(" ^ s ^ ")" in
      let a' = rocq a and b' = rocq b in
      p (match op with
         | "&" -> a' ^ " /\\ " ^ b'
         | "|" -> a' ^ " \\/ " ^ b'
         | "=>" -> a' ^ " -> " ^ b'
         | "<=" -> b' ^ " -> " ^ a'
         | "<=>" -> a' ^ " <-> " ^ b'
         | "<~>" -> "~ (" ^ a' ^ " <-> " ^ b' ^ ")"
         | "~|" -> "~ (" ^ a' ^ " \\/ " ^ b' ^ ")"
         | "~&" -> "~ (" ^ a' ^ " /\\ " ^ b' ^ ")"
         | _ -> failwith ("unknown connective " ^ op))

(* fof(name, role, formula). *)
let rec annotated ts acc = match ts with
  | EOF :: _ -> List.rev acc
  | ID "fof" :: LP :: ID _ :: COMMA :: ID role :: COMMA :: ts ->
      (match formula ts with
       | f, RP :: DOT :: ts -> annotated ts ((role, f) :: acc)
       | _ -> failwith "parse: fof")
  | _ -> failwith "parse: expected fof"

let () =
  let name = Sys.argv.(1) and file = Sys.argv.(2) in
  let text, status = read_file file in
  let fs = annotated (lex text) [] in
  let axs = List.filter_map (fun (r, f) -> if r = "conjecture" then None else Some f) fs in
  let concl = List.filter_map (fun (r, f) -> if r = "conjecture" then Some f else None) fs in
  let concl = match concl with [c] -> rocq c | [] -> "False" | _ -> failwith "two conjectures" in
  let vars = List.rev !atom_list in
  Printf.printf "(* status: %s *)\nDefinition %s := " status name;
  if vars <> [] then
    Printf.printf "forall %s : Prop, " (String.concat " " (List.map (fun x -> "x_" ^ x) vars));
  List.iter (fun a -> Printf.printf "%s -> " (rocq a)) axs;
  Printf.printf "%s.\n" concl

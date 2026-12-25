(* metis2rocq: the problems of Metis (J. Hurd, src/problems.sml of
   https://github.com/gilith/metis, MIT license) as Rocq definitions.

   Usage: ocaml bench/metis2rocq.ml problems.sml Metis.v > out_of_scope.md

   The propositional problems (only atoms without arguments, T, F, ~, /\,
   \/, ==>, <=>) are written to Metis.v as
   [Definition metis_NAME := forall a b ... : Prop, formula.], with their
   name, collection and comments; the others are listed on the standard
   output with the reason why they are out of scope.  Metis' connectives
   are all right associative, from the tightest: ~, /\, \/, ==>, <=>; the
   output is fully parenthesized.

   First-order problems (the 154 others, see the second part below):
     ocaml bench/metis2rocq.ml fo problems.sml bench/MetisFO.v > classes.md
   writes their definitions and prints their class (a: in the scope of
   meson level 2, b: a hypothesis [forall x, exists y, ..], c: other);
     ocaml bench/metis2rocq.ml gen problems.sml CLASSES T DIR
   writes the bench files of bench/run2.sh (METIS=problems.sml).
   problems.sml: commit d03cc2e of https://github.com/gilith/metis. *)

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


(* ------------------------------------------------------------------------
   First-order problems (modes [fo] and [gen]).

   The quotations are read as Metis reads them (src/Term.sml,
   src/Formula.sml): Metis' lexer and term parser, with its table of
   infixes; a formula is a term whose connectives are then recognized
   (Formula.fromString).  A name is a bound variable inside its binder and
   a constant (function or predicate symbol) everywhere else.  Each symbol
   gets a type over one sort [U]: [U -> .. -> U] for a function, [U -> ..
   -> Prop] for a predicate; the infix symbols (+, *, @, ::, ., ==, <=,
   ...), the term negation [~ x] and Metis' brackets [{t}] get word names
   (table [op_names]); numerals and Rocq keywords get a final [_].  First
   order logic has a non-empty domain: when no constant of sort U occurs,
   a variable [u0_ : U] is added.

   The statement is [forall U symbols, A1 -> .. -> An -> C] where
   [A1 /\ .. /\ An ==> C] is the goal: the antecedents of the top-level
   implications, split at their conjunctions (the hypotheses of the
   problem, given to meson as context hypotheses); nothing else changes. *)

type term = V of string | Fn of string * term list

(* Metis' lexer. *)
let fo_tokens g =
  let n = String.length g in
  let is_sym c = String.contains "<>=-*+/\\?@|!$%&#^:;~" c in
  let is_punct c = String.contains "()[]{}.," c in
  let rec go i acc =
    if i >= n then List.rev acc
    else
      let c = g.[i] in
      if c = ' ' || c = '\n' || c = '\t' || c = '\r' then go (i + 1) acc
      else if is_id c then begin
        let j = ref i in
        while !j < n && is_id g.[!j] do incr j done;
        go !j (String.sub g i (!j - i) :: acc)
      end
      else if c = '~' then go (i + 1) ("~" :: acc)
      else if is_sym c then begin
        let j = ref (i + 1) in
        while !j < n && is_sym g.[!j] do incr j done;
        go !j (String.sub g i (!j - i) :: acc)
      end
      else if is_punct c then go (i + 1) (String.make 1 c :: acc)
      else raise (Out (Printf.sprintf "character %c" c)) in
  go 0 []

(* Metis' infixes (src/Term.sml): token, precedence, right associative. *)
let infixes = [
  "/", 7, false; "div", 7, false; "mod", 7, false; "*", 7, false;
  "+", 6, false; "-", 6, false; "^", 6, false;
  "@", 5, true; "::", 5, true;
  "=", 4, false; "<>", 4, false; "<=", 4, false; "<", 4, false;
  ">=", 4, false; ">", 4, false;
  "o", 3, false; "->", 2, true; ":", 1, false; ",", 0, true;
  "/\\", -1, true; "\\/", -2, true; "==>", -3, true; "<=>", -4, true;
  ".", 9, false; "**", 8, false; "++", 6, false; "--", 6, false;
  "==", 4, false ]

let quants = ["\\"; "!"; "?"; "?!"]
let special = List.map (fun (t, _, _) -> t) infixes
              @ ["~"; "$"; "("; ")"; "["; "]"; "{"; "}"] @ quants

(* Metis' term parser (Term.fromString). *)
let parse_term toks =
  let ts = ref toks in
  let peek () = match !ts with t :: _ -> Some t | [] -> None in
  let pop () = match !ts with t :: r -> ts := r; t | [] -> raise (Out "syntax") in
  let expect t = if pop () <> t then raise (Out "syntax") in
  let fname bv s = not (List.mem s special) && not (List.mem s bv) in
  let var_name s = s <> "" && is_id s.[0] in
  (* Metis' [functionName]: a symbol, or any token in parentheses (so
     [(x)] is the constant x even under a binder of x, and [(<=)] the
     symbol <=). *)
  let name_opt bv =
    match !ts with
    | f :: r when fname bv f -> ts := r; Some f
    | "(" :: f :: ")" :: r -> ts := r; Some f
    | _ -> None in
  let rec term bv min =
    let l = ref (molecule bv) in
    let rec loop () =
      match peek () with
      | Some t ->
          (match List.find_opt (fun (u, _, _) -> u = t) infixes with
           | Some (_, p, right) when p >= min ->
               ignore (pop ());
               let r = term bv (if right then p else p + 1) in
               l := Fn (t, [!l; r]); loop ()
           | _ -> ())
      | None -> () in
    loop (); !l
  and molecule bv =
    let n = ref 0 in
    while peek () = Some "~" do ignore (pop ()); incr n done;
    let t = match name_opt bv with
      | Some f ->
          let args = ref [] in
          let rec more () = match basic_opt bv with
            | Some a -> args := a :: !args; more ()
            | None -> () in
          more (); Fn (f, List.rev !args)
      | _ -> (match basic_opt bv with Some a -> a | None -> raise (Out "syntax")) in
    let r = ref t in
    for _ = 1 to !n do r := Fn ("~", [!r]) done; !r
  and basic_opt bv =
    match peek () with
    | Some v when List.mem v bv -> ignore (pop ()); Some (V v)
    | Some "$" -> ignore (pop ()); Some (V (pop ()))
    | Some f when fname bv f -> ignore (pop ()); Some (Fn (f, []))
    | Some "(" when (match !ts with _ :: _ :: ")" :: _ -> true | _ -> false) ->
        Option.map (fun f -> Fn (f, [])) (name_opt bv)
    | Some "(" -> ignore (pop ()); let t = term bv min_int in expect ")"; Some t
    | Some "{" -> ignore (pop ()); let t = term bv min_int in expect "}"; Some (Fn ("{}", [t]))
    | Some "[" -> ignore (pop ()); let t = term bv min_int in expect "]"; Some (Fn ("[]", [t]))
    | Some q when List.mem q quants ->
        ignore (pop ());
        let vs = ref [] in
        while (match peek () with Some s -> var_name s | None -> false) do
          vs := pop () :: !vs done;
        if !vs = [] then raise (Out "syntax");
        expect ".";
        let vs = List.rev !vs in
        let body = term (vs @ bv) min_int in
        Some (List.fold_right (fun v b -> Fn (q, [V v; b])) vs body)
    | _ -> None in
  let t = term [] min_int in
  if !ts <> [] then raise (Out "syntax (tokens left)");
  t

type fo =
  | FTrue | FFalse | FAtom of string * term list | FEq of term * term
  | FNot of fo | FAnd of fo * fo | FOr of fo * fo | FImp of fo * fo
  | FIff of fo * fo | FAll of string * fo | FEx of string * fo

(* Formula.fromString's [promote]. *)
let rec promote = function
  | V v -> raise (Out ("variable " ^ v ^ " used as a formula"))
  | Fn ("T", []) -> FTrue
  | Fn ("F", []) -> FFalse
  | Fn ("~", [a]) -> FNot (promote a)
  | Fn ("/\\", [a; b]) -> FAnd (promote a, promote b)
  | Fn ("\\/", [a; b]) -> FOr (promote a, promote b)
  | Fn ("==>", [a; b]) -> FImp (promote a, promote b)
  | Fn ("<=>", [a; b]) -> FIff (promote a, promote b)
  | Fn ("!", [V v; b]) -> FAll (v, promote b)
  | Fn ("?", [V v; b]) -> FEx (v, promote b)
  | Fn (("\\" | "?!"), _) -> raise (Out "lambda or unique existence")
  | Fn ("=", [a; b]) -> FEq (a, b)
  | Fn (p, args) -> FAtom (p, args)

(* The signature: symbol -> (is a predicate, arity), in order. *)
let signature f =
  let sg = ref [] in
  let add s k =
    match List.assoc_opt s !sg with
    | Some k' when k' <> k ->
        raise (Out ("symbol " ^ s ^ " used with two kinds or arities"))
    | Some _ -> ()
    | None -> sg := !sg @ [s, k] in
  let rec tm = function
    | V _ -> ()
    | Fn (s, args) -> add s (false, List.length args); List.iter tm args in
  let rec go = function
    | FTrue | FFalse -> ()
    | FAtom (p, args) -> add p (true, List.length args); List.iter tm args
    | FEq (a, b) -> tm a; tm b
    | FNot a | FAll (_, a) | FEx (_, a) -> go a
    | FAnd (a, b) | FOr (a, b) | FImp (a, b) | FIff (a, b) -> go a; go b in
  go f; !sg

let op_names = [
  "+", "plus_"; "*", "times_"; "-", "minus_"; "/", "divide_";
  "^", "power_"; "@", "append_"; "::", "cons_"; ".", "apply_";
  "==", "equiv_"; "<=", "le_"; "<", "lt_"; ">=", "ge_"; ">", "gt_";
  "~", "neg_"; ",", "pair_"; "{}", "holds_"; "[]", "brackets_" ]

let keywords = ["at"; "as"; "cofix"; "else"; "end"; "exists"; "exists2";
  "fix"; "for"; "forall"; "fun"; "if"; "IF"; "in"; "let"; "match"; "mod";
  "return"; "SProp"; "Prop"; "Set"; "then"; "Type"; "using"; "where";
  "with"; "U"; "u0_"]

let rname s =
  match List.assoc_opt s op_names with
  | Some n -> n
  | None ->
      if s = "" || not (String.for_all is_id s) then raise (Out ("symbol " ^ s))
      else if List.mem s keywords then s ^ "_"
      else if '0' <= s.[0] && s.[0] <= '9' then "num" ^ s ^ "_"
      else s

let rec rterm = function
  | V v -> rname v
  | Fn (f, []) -> rname f
  | Fn (f, args) -> "(" ^ String.concat " " (rname f :: List.map rterm args) ^ ")"

let rec rform = function
  | FTrue -> "True"
  | FFalse -> "False"
  | FAtom (p, []) -> rname p
  | FAtom (p, args) -> "(" ^ String.concat " " (rname p :: List.map rterm args) ^ ")"
  | FEq (a, b) -> "(" ^ rterm a ^ " = " ^ rterm b ^ ")"
  | FNot a -> "~ " ^ rform a
  | FAnd (a, b) -> "(" ^ rform a ^ " /\\ " ^ rform b ^ ")"
  | FOr (a, b) -> "(" ^ rform a ^ " \\/ " ^ rform b ^ ")"
  | FImp (a, b) -> "(" ^ rform a ^ " -> " ^ rform b ^ ")"
  | FIff (a, b) -> "(" ^ rform a ^ " <-> " ^ rform b ^ ")"
  | FAll (v, b) -> binder "forall" [v] b
  | FEx (v, b) -> binder "exists" [v] b

and binder q vs b =
  match q, b with
  | "forall", FAll (v, b) | "exists", FEx (v, b) -> binder q (vs @ [v]) b
  | _ -> "(" ^ q ^ " " ^ String.concat " " (List.map rname vs) ^ " : U, " ^ rform b ^ ")"

(* The hypotheses and the conclusion of the goal. *)
let rec conjuncts = function FAnd (a, b) -> conjuncts a @ conjuncts b | f -> [f]
let rec split = function
  | FImp (a, b) -> let hs, c = split b in conjuncts a @ hs, c
  | f -> [], f

let rec qfree = function
  | FAll _ | FEx _ -> false
  | FNot a -> qfree a
  | FAnd (a, b) | FOr (a, b) | FImp (a, b) | FIff (a, b) -> qfree a && qfree b
  | _ -> true

(* Class (b): an existential in positive position (in a hypothesis, or in
   negative position in the conclusion) under a universal in positive
   position: [forall x, .. exists y, ..] needs a Skolem function. *)
let rec ex_under_all pos neg under f =
  match f with
  | FEx (_, b) -> (pos && under) || ex_under_all pos neg under b
  | FAll (_, b) -> ex_under_all pos neg (under || pos) b
  | FNot a -> ex_under_all neg pos under a
  | FImp (a, b) -> ex_under_all neg pos under a || ex_under_all pos neg under b
  | FIff (a, b) -> ex_under_all true true under a || ex_under_all true true under b
  | FAnd (a, b) | FOr (a, b) -> ex_under_all pos neg under a || ex_under_all pos neg under b
  | _ -> false

(* Class (c): the reading of MesonFO.v ([quant], [defs-of], [sk-neg],
   [meson_ex_goal]); [None] when every quantifier is read, else the
   reason.  A quantifier anywhere else is an opaque atom. *)
let ( >>= ) r k = match r with None -> k () | Some _ -> r

let only_qfree why f = if qfree f then None else Some why

(* The body of a universal premise, Skolemized ([sk-neg]). *)
let rec skneg = function
  | FAll (_, b) -> skneg b
  | FImp (p, q) -> only_qfree "quantifier in a premise of a universal premise" p
                   >>= fun () -> skneg q
  | FEx _ -> Some "existential inside a universal premise"
  | f -> only_qfree "quantifier under ~, /\\, \\/ or <-> in a universal premise" f

(* A premise [A -> ..]: [quant] reads an existential premise as a
   variable (only at its top), [defs-of] gives a definition to a universal
   premise, also at the conclusion of an implication ([def-neg]), but not
   under an existential. *)
let rec prem_ex = function
  | FEx (_, a) -> prem_ex a
  | f -> only_qfree "quantifier inside an existential premise" f

let rec prem_imp = function
  | FAll (_, b) -> skneg b
  | FImp (p, q) -> only_qfree "quantifier in a premise of a premise" p
                   >>= fun () -> prem_imp q
  | FEx _ -> Some "existential in the conclusion of a premise"
  | f -> only_qfree "quantifier under ~, /\\, \\/ or <-> in a premise" f

let prem = function
  | FEx (_, a) -> prem_ex a
  | f -> prem_imp f

(* A hypothesis [forall xs, A1 -> .. -> B] ([quant]); [~ A] is
   [A -> False]; an existential hypothesis at the top is eliminated
   ([meson_ex_goal]). *)
let rec spine = function
  | FAll (_, b) -> spine b
  | FImp (a, b) -> prem a >>= fun () -> spine b
  | FNot a -> prem a
  | FEx _ -> Some "existential in a conclusion"
  | f -> only_qfree "quantifier under /\\, \\/ or <-> in a hypothesis" f

let rec hyp = function FEx (_, p) -> hyp p | f -> spine f

(* The conclusion: [intros] (not through [~]), then an existential
   conclusion is refuted: the hypothesis [~ exists x, P x]. *)
let rec goal = function
  | FAll (_, b) -> goal b
  | FImp (a, b) -> hyp a >>= fun () -> goal b
  | FEx _ as f -> prem f
  | f -> only_qfree "quantifier under ~, /\\, \\/ or <-> in the conclusion" f

(* Not theorems, although problems.sml does not say so.
   SPLITTING_UNSOUNDNESS: the second x shadows the first one: U = {a, b},
   p = {a}, q = {b} satisfies the hypothesis and not the conclusion (Metis
   tests that it is NOT proved: the bug was an unsound proof). *)
let not_theorems = ["SPLITTING_UNSOUNDNESS"]

let classify p f =
  let hs, c = split f in
  let lower s = String.lowercase_ascii s in
  let has sub s = find (lower s) 0 sub <> None in
  if List.exists (fun c -> has "non-theorem" c || has "not valid" c) p.comments
  then "c", "not a theorem (comment of problems.sml)"
  else if List.mem p.name not_theorems then "c", "not a theorem (countermodel in metis2rocq.ml)"
  else if List.exists (ex_under_all true false false) hs
       || ex_under_all false true false c
  then "b", "existential under a universal"
  else match List.fold_left (fun r h -> r >>= fun () -> hyp h) None hs
             >>= fun () -> goal c with
    | None -> "a", ""
    | Some why -> "c", why

(* The Rocq statement. *)
let statement f =
  let sg = signature f in
  let ty (pred, n) =
    String.concat "" (List.init n (fun _ -> "U -> ")) ^ (if pred then "Prop" else "U") in
  let groups = List.fold_left (fun acc (s, k) ->
      match acc with
      | (t, ss) :: r when t = ty k -> (t, ss @ [rname s]) :: r
      | _ -> (ty k, [rname s]) :: acc) [] sg |> List.rev in
  let inh = if List.mem_assoc "U" groups then "" else " (u0_ : U)" in
  let binders = String.concat ""
      (List.map (fun (t, ss) -> Printf.sprintf " (%s : %s)" (String.concat " " ss) t) groups) in
  let hs, c = split f in
  Printf.sprintf "forall (U : Type)%s%s, %s" inh binders
    (String.concat "" (List.map (fun h -> rform h ^ " -> ") hs) ^ rform c)

let first_order p =
  match parse (tokens p.goal) with
  | _ -> false
  | exception Out _ -> true

let key p = p.coll ^ "." ^ String.map (fun c -> if is_id c then c else '_') p.name

(* [fo problems.sml MetisFO.v]: the definitions, and the class of each
   problem on the standard output (a Markdown table). *)
let fo_main file out =
  let pbs = List.filter first_order (problems (read_file file)) in
  let oc = open_out out in
  Printf.fprintf oc
    "(* The first-order problems of Metis (J. Hurd), src/problems.sml of\n   \
     https://github.com/gilith/metis (MIT license), generated by\n   \
     bench/metis2rocq.ml (see its header for the translation).  Each one is\n   \
     [forall U symbols, A1 -> .. -> An -> C] for Metis' goal\n   \
     [A1 /\\ .. /\\ An ==> C]; class a: in the scope of meson level 2,\n   \
     b: a hypothesis [forall x, exists y, ..], c: other (see BENCH2.md). *)\n\n";
  let cnt = Hashtbl.create 3 in
  print_endline "| problem | collection | class | reason |";
  print_endline "|---|---|---|---|";
  List.iter (fun p ->
      match let f = promote (parse_term (fo_tokens p.goal)) in f, statement f with
      | f, s ->
          let cl, why = classify p f in
          Hashtbl.replace cnt cl (1 + Option.value ~default:0 (Hashtbl.find_opt cnt cl));
          Printf.printf "| %s | %s | %s | %s |\n" p.name p.coll cl why;
          Printf.fprintf oc "(* %s (collection %s, class %s%s)%s\n   Metis:%s *)\n"
            p.name p.coll cl (if why = "" then "" else ": " ^ why)
            (String.concat "" (List.map (fun c -> "\n   " ^ c) p.comments))
            (String.concat "\n   " (String.split_on_char '\n' p.goal));
          Printf.fprintf oc "Definition metis_fo_%s :=\n  %s.\n\n"
            (String.map (fun c -> if is_id c then c else '_') p.name) s
      | exception Out why ->
          Hashtbl.replace cnt "c" (1 + Option.value ~default:0 (Hashtbl.find_opt cnt "c"));
          Printf.printf "| %s | %s | c | not translated: %s |\n" p.name p.coll why)
    pbs;
  close_out oc;
  Printf.eprintf "%d first-order problems: a %d, b %d, c %d\n" (List.length pbs)
    (Option.value ~default:0 (Hashtbl.find_opt cnt "a"))
    (Option.value ~default:0 (Hashtbl.find_opt cnt "b"))
    (Option.value ~default:0 (Hashtbl.find_opt cnt "c"))

(* [gen problems.sml CLASSES T DIR]: the bench files DIR/L2_<collection>.v
   (format of bench/level2bench.ml, read by bench/run2.sh) for the
   problems of the classes CLASSES (for example "a" or "bc"): meson [], and
   firstorder after intros (Firstorder Solver auto with nocore). *)
let gen_main file classes t dir =
  let pbs = List.filter first_order (problems (read_file file)) in
  let files = Hashtbl.create 4 and order = ref [] in
  List.iter (fun p ->
      match promote (parse_term (fo_tokens p.goal)) with
      | f ->
          let cl, _ = classify p f in
          if String.contains classes cl.[0] then begin
            let b = match Hashtbl.find_opt files p.coll with
              | Some b -> b
              | None -> let b = Buffer.create 1000 in
                  Hashtbl.add files p.coll b; order := p.coll :: !order; b in
            let stmt = "Goal " ^ statement f ^ ".\nProof." in
            Printf.bprintf b "%s Fail (cut True; [intros _; once (time \"%s meson\" (timeout %s (solve [meson []]))) | ]; fail). Abort.\n"
              stmt (key p) t;
            Printf.bprintf b "Set Firstorder Solver auto with nocore.\n%s Fail (cut True; [intros _; once (time \"%s firstorder\" (timeout %s (solve [intros; firstorder]))) | ]; fail). Abort.\n"
              stmt (key p) t
          end
      | exception Out _ -> ())
    pbs;
  List.iter (fun c ->
      let oc = open_out (Filename.concat dir ("L2_" ^ c ^ ".v")) in
      output_string oc "From Meson Require Import MesonFO.\n\
        (* The first-order problems of Metis, bench/metis2rocq.ml gen. *)\n\
        Set Printing Width 1000.\n";
      Buffer.output_buffer oc (Hashtbl.find files c);
      close_out oc) (List.rev !order)

let prop_main file out =
  let pbs = problems (read_file file) in
  let oc = open_out out in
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

let () = match Array.to_list Sys.argv with
  | [_; "fo"; file; out] -> fo_main file out
  | [_; "gen"; file; classes; t; dir] -> gen_main file classes t dir
  | [_; file; out] -> prop_main file out
  | _ -> prerr_endline "usage: see the header of bench/metis2rocq.ml"; exit 2

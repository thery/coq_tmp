(* tptp2elpi: translates a TPTP (or ILTP) problem in fof/cnf syntax into a
   λProlog problem for the nano prover (../nano.elpi) and nanoi.
   Copied unchanged from branch meson-nanobench (dde0eb5).

   Usage: tptp2elpi [-root DIR] [-noeq] [-name NAME] FILE.p > FILE.elpi

   - includes are read from DIR (default: $TPTP, else the directory two
     levels above FILE, as in the TPTP and ILTP trees); include selections
     ('file',[n1,n2]) are honoured;
   - quantifiers become HOAS binders: ![X,Y]:F is (all x1\ all x2\ F);
     cnf clauses (and open fof formulas) are closed universally;
   - the problem is (premises => conjectures), or ~premises when there is
     no conjecture (cnf, or fof with negated_conjecture);
   - = is the predicate tptp-eq; when it occurs, the equality axioms
     (reflexivity, symmetry, transitivity, substitutivity for every
     function and predicate) are added to the premises, as leanCoP and
     nanoCoP do; -noeq leaves them out;
   - a symbol f is printed t-f; a name used with two signatures gets its
     arity (t-f-p2, t-f-f1).

   The output starts with "accumulate bench." and a [bench-problem Name F]
   clause; bench.elpi holds the driver.  Errors (tff/thf input, syntax)
   go to stderr with exit code 2. *)

(* ------------------------------------------------------------- syntax *)

type term = Var of string | Fun of string * term list

type form =
  | Pred of string * term list
  | Eq of term * term
  | True | False
  | Not of form
  | Bin of string * form * form      (* & | => <= <=> <~> ~| ~& *)
  | Quant of bool * string list * form (* true: !, false: ? *)

exception Error of string
let fail fmt = Printf.ksprintf (fun s -> raise (Error s)) fmt

(* -------------------------------------------------------------- lexer *)

type token =
  | Lower of string  (* lower word, 'quoted', $word, "distinct", number *)
  | Upper of string
  | Sym of string    (* punctuation and connectives *)
  | EOF

let is_alnum c =
  (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
  (c >= '0' && c <= '9') || c = '_'

(* Symbols, longest first. *)
let symbols =
  [ "<=>"; "<~>"; "=>"; "<="; "~|"; "~&"; "!="; "("; ")"; "["; "]"; ",";
    "."; ":"; "!"; "?"; "~"; "&"; "|"; "=" ]

let tokenize (s : string) : token array =
  let n = String.length s and toks = ref [] in
  let push t = toks := t :: !toks in
  let rec span p i = if i < n && p s.[i] then span p (i + 1) else i in
  let starts_with i w =
    i + String.length w <= n && String.sub s i (String.length w) = w in
  let quoted q i =                       (* i is after the opening quote *)
    let b = Buffer.create 16 in
    let rec go i =
      if i >= n then fail "unterminated quote"
      else if s.[i] = '\\' && i + 1 < n then (Buffer.add_char b s.[i + 1]; go (i + 2))
      else if s.[i] = q then i + 1
      else (Buffer.add_char b s.[i]; go (i + 1)) in
    let j = go i in (Buffer.contents b, j) in
  let rec go i =
    if i >= n then ()
    else match s.[i] with
      | ' ' | '\t' | '\n' | '\r' -> go (i + 1)
      | '%' -> go (span (fun c -> c <> '\n') i)
      | '/' when starts_with i "/*" ->
        let rec close j =
          if j + 1 >= n then n
          else if s.[j] = '*' && s.[j + 1] = '/' then j + 2
          else close (j + 1) in
        go (close (i + 2))
      | '\'' -> let w, j = quoted '\'' (i + 1) in push (Lower ("'" ^ w)); go j
      | '"' -> let w, j = quoted '"' (i + 1) in push (Lower ("\"" ^ w)); go j
      | c when (c >= 'a' && c <= 'z') || c = '$' ->
        let j = span is_alnum (i + 1) in push (Lower (String.sub s i (j - i))); go j
      | c when (c >= 'A' && c <= 'Z') ->
        let j = span is_alnum (i + 1) in push (Upper (String.sub s i (j - i))); go j
      | c when (c >= '0' && c <= '9') || c = '+' || c = '-' ->
        let j = span (fun c -> is_alnum c || c = '.' || c = '/') (i + 1) in
        push (Lower ("#" ^ String.sub s i (j - i))); go j
      | _ ->
        (match List.find_opt (starts_with i) symbols with
         | Some w -> push (Sym w); go (i + String.length w)
         | None -> fail "unexpected character %C" s.[i]) in
  go 0;
  Array.of_list (List.rev (EOF :: !toks))

(* ------------------------------------------------------------- parser *)

(* A recursive-descent parser over a token array with a cursor. *)
type st = { toks : token array; mutable pos : int }

let peek st = st.toks.(st.pos)
let advance st = st.pos <- st.pos + 1
let expect st w =
  if peek st = Sym w then advance st else fail "expected %s" w

let rec term st =
  match peek st with
  | Upper v -> advance st; Var v
  | Lower f -> advance st; Fun (f, args st)
  | _ -> fail "term expected"

and args st =
  if peek st = Sym "(" then begin
    advance st;
    let rec more acc =
      let t = term st in
      match peek st with
      | Sym "," -> advance st; more (t :: acc)
      | Sym ")" -> advance st; List.rev (t :: acc)
      | _ -> fail "',' or ')' expected" in
    more []
  end else []

(* atomic: $true, $false, an atom p(..), or t = u, t != u. *)
let atomic st =
  let t = term st in
  match peek st, t with
  | Sym "=", _ -> advance st; Eq (t, term st)
  | Sym "!=", _ -> advance st; Not (Eq (t, term st))
  | _, Fun ("$true", []) -> True
  | _, Fun ("$false", []) -> False
  | _, Fun (p, ts) -> Pred (p, ts)
  | _, Var _ -> fail "variable used as a formula"

let binops = [ "<=>"; "<~>"; "=>"; "<="; "~|"; "~&"; "&"; "|" ]

(* logic formula: unit formulas joined by one non-associative connective,
   or by a chain of & or a chain of |. *)
let rec formula st =
  let a = unit_formula st in
  match peek st with
  | Sym op when List.mem op binops ->
    advance st;
    let b = unit_formula st in
    let rec chain acc =
      if (op = "&" || op = "|") && peek st = Sym op then
        (advance st; chain (Bin (op, acc, unit_formula st)))
      else acc in
    chain (Bin (op, a, b))
  | _ -> a

and unit_formula st =
  match peek st with
  | Sym "~" -> advance st; Not (unit_formula st)
  | Sym ("!" | "?" as q) ->
    advance st; expect st "[";
    let rec vars acc = match peek st with
      | Upper v ->
        advance st;
        (match peek st with
         | Sym "," -> advance st; vars (v :: acc)
         | Sym "]" -> advance st; List.rev (v :: acc)
         | _ -> fail "',' or ']' expected")
      | _ -> fail "variable expected" in
    let vs = vars [] in
    expect st ":";
    Quant (q = "!", vs, unit_formula st)
  | Sym "(" -> advance st; let f = formula st in expect st ")"; f
  | _ -> atomic st

(* Skips a balanced annotation up to the closing ')' of the statement. *)
let skip_balanced st =
  let rec go d = match peek st with
    | Sym ("(" | "[") -> advance st; go (d + 1)
    | Sym (")" | "]") when d > 0 -> advance st; go (d - 1)
    | Sym ")" -> ()
    | EOF -> fail "unexpected end of file"
    | _ -> advance st; go d in
  go 0

(* Free variables of a formula, in order of first occurrence. *)
let free_vars f =
  let acc = ref [] in
  let rec tm bound = function
    | Var v -> if not (List.mem v bound || List.mem v !acc) then acc := v :: !acc
    | Fun (_, ts) -> List.iter (tm bound) ts in
  let rec fm bound = function
    | Pred (_, ts) -> List.iter (tm bound) ts
    | Eq (a, b) -> tm bound a; tm bound b
    | True | False -> ()
    | Not a -> fm bound a
    | Bin (_, a, b) -> fm bound a; fm bound b
    | Quant (_, vs, a) -> fm (vs @ bound) a in
  fm [] f; List.rev !acc

(* A statement of a file. *)
type stmt =
  | Formula of string * string * form   (* name, role, closed formula *)
  | Include of string * string list option

let name_of st = match peek st with
  | Lower w -> advance st; w
  | _ -> fail "name expected"

let statement st =
  match peek st with
  | Lower ("fof" | "cnf") ->
    advance st; expect st "(";
    let name = name_of st in expect st ",";
    let role = name_of st in expect st ",";
    let f = formula st in
    if peek st = Sym "," then (advance st; skip_balanced st);
    expect st ")"; expect st ".";
    (* cnf clauses, and the few fof formulas with free variables (ILTP
       GEJ056, GEJ057), are closed universally. *)
    let f = match free_vars f with [] -> f | vs -> Quant (true, vs, f) in
    Formula (name, role, f)
  | Lower "include" ->
    advance st; expect st "(";
    let file = match peek st with
      | Lower w when w.[0] = '\'' -> advance st; String.sub w 1 (String.length w - 1)
      | _ -> fail "file name expected" in
    let sel =
      if peek st = Sym "," then begin
        advance st; expect st "[";
        let rec names acc =
          if peek st = Sym "]" then (advance st; List.rev acc)
          else (let n = name_of st in
                if peek st = Sym "," then advance st; names (n :: acc)) in
        Some (names [])
      end else None in
    expect st ")"; expect st ".";
    Include (file, sel)
  | Lower k -> fail "unsupported statement %s" k
  | _ -> fail "statement expected"

let read_file path =
  let ic = try open_in_bin path with Sys_error e -> fail "%s" e in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic; s

(* All formulas of a file, includes expanded: (name, role, formula). *)
let rec load root path sel =
  let st = { toks = tokenize (read_file path); pos = 0 } in
  let rec go acc =
    if peek st = EOF then List.rev acc
    else match statement st with
      | Include (f, s) -> go (List.rev_append (load root (Filename.concat root f) s) acc)
      | Formula (n, r, f) ->
        let keep = match sel with None -> true | Some l -> List.mem n l in
        go (if keep then (n, r, f) :: acc else acc) in
  go []

(* ------------------------------------------------------ equality axioms *)

(* Symbols: (name, is_predicate, arity), in order of first occurrence. *)
let symbols_of fs =
  let seen = Hashtbl.create 64 and acc = ref [] in
  let add s =
    if not (Hashtbl.mem seen s) then (Hashtbl.add seen s (); acc := s :: !acc) in
  let rec tm = function
    | Var _ -> ()
    | Fun (f, ts) -> add (f, false, List.length ts); List.iter tm ts in
  let rec fm = function
    | Pred (p, ts) -> add (p, true, List.length ts); List.iter tm ts
    | Eq (a, b) -> tm a; tm b
    | True | False -> ()
    | Not a -> fm a
    | Bin (_, a, b) -> fm a; fm b
    | Quant (_, _, a) -> fm a in
  List.iter fm fs; List.rev !acc

let rec uses_eq = function
  | Eq _ -> true
  | Pred _ | True | False -> false
  | Not a | Quant (_, _, a) -> uses_eq a
  | Bin (_, a, b) -> uses_eq a || uses_eq b

let conj = function
  | [] -> True
  | f :: fs -> List.fold_left (fun a b -> Bin ("&", a, b)) f fs

(* Reflexivity, symmetry, transitivity, and substitutivity for each
   symbol of positive arity. *)
let eq_axioms syms =
  let v i = Var (Printf.sprintf "X%d" i) and w i = Var (Printf.sprintf "Y%d" i) in
  let all vs f = Quant (true, List.map (function Var x -> x | _ -> assert false) vs, f) in
  let subst (s, is_pred, n) =
    let xs = List.init n v and ys = List.init n w in
    let hyp = conj (List.map2 (fun x y -> Eq (x, y)) xs ys) in
    let concl =
      if is_pred then Bin ("=>", Pred (s, xs), Pred (s, ys))
      else Eq (Fun (s, xs), Fun (s, ys)) in
    all (xs @ ys) (Bin ("=>", hyp, concl)) in
  [ all [v 0] (Eq (v 0, v 0));
    all [v 0; v 1] (Bin ("=>", Eq (v 0, v 1), Eq (v 1, v 0)));
    all [v 0; v 1; v 2]
      (Bin ("=>", Bin ("&", Eq (v 0, v 1), Eq (v 1, v 2)), Eq (v 0, v 2))) ]
  @ List.filter_map (fun ((_, _, n) as s) -> if n > 0 then Some (subst s) else None) syms

(* ------------------------------------------------------------ printing *)

(* Elpi identifiers: letters, digits, _ and -; other characters are
   written _xHH.  Prefixes: t- symbols, d- distinct objects, n- numbers. *)
let mangle w =
  let b = Buffer.create (String.length w + 2) in
  let body, pre = match w.[0] with
    | '\'' -> String.sub w 1 (String.length w - 1), "t-"
    | '"' -> String.sub w 1 (String.length w - 1), "d-"
    | '#' -> String.sub w 1 (String.length w - 1), "n-"
    | '$' -> String.sub w 1 (String.length w - 1), "s-"
    | _ -> w, "t-" in
  Buffer.add_string b pre;
  String.iter (fun c ->
      if is_alnum c then Buffer.add_char b c
      else Buffer.add_string b (Printf.sprintf "_x%02X" (Char.code c))) body;
  Buffer.contents b

(* The printed name of each symbol: the arity is added when the mangled
   name has more than one signature. *)
let namer syms =
  let base (s, _, _) = mangle s in
  let count = Hashtbl.create 64 in
  let signatures b = Option.value ~default:0 (Hashtbl.find_opt count b) in
  List.iter (fun x -> Hashtbl.replace count (base x) (signatures (base x) + 1)) syms;
  let name = Hashtbl.create 64 in
  List.iter (fun ((_, p, n) as x) ->
      let b = base x in
      Hashtbl.add name x
        (if signatures b > 1 then Printf.sprintf "%s-%c%d" b (if p then 'p' else 'f') n
         else b)) syms;
  Hashtbl.find name

let print_problem oc pname comments prems concls syms =
  let name = namer syms in
  let pr fmt = Printf.fprintf oc fmt in
  pr "%% %s, translated by tptp2elpi\n" pname;
  List.iter (pr "%% %s\n") comments;
  pr "accumulate bench.\n\n";
  List.iter (fun ((_, p, n) as x) ->
      let args = String.concat "" (List.init n (fun _ -> "ind -> ")) in
      pr "type %s %s%s.\n" (name x) args (if p then "form" else "ind")) syms;
  let counter = ref 0 in
  let rec tm env = function
    | Var v -> (try List.assoc v env with Not_found -> fail "free variable %s" v)
    | Fun (f, []) -> name (f, false, 0)
    | Fun (f, ts) ->
      "(" ^ String.concat " " (name (f, false, List.length ts) :: List.map (tm env) ts) ^ ")" in
  let buf = Buffer.create 4096 in
  let out = Buffer.add_string buf in
  let rec fm env = function
    | Pred (p, []) -> out (name (p, true, 0))
    | Pred (p, ts) ->
      out "("; out (name (p, true, List.length ts));
      List.iter (fun t -> out " "; out (tm env t)) ts; out ")"
    | Eq (a, b) -> out "(tptp-eq "; out (tm env a); out " "; out (tm env b); out ")"
    | True -> out "top"
    | False -> out "bot"
    | Not a -> out "(neg "; fm env a; out ")"
    | Bin ("<=", a, b) -> fm env (Bin ("=>", b, a))
    | Bin ("<~>", a, b) -> fm env (Not (Bin ("<=>", a, b)))
    | Bin ("~|", a, b) -> fm env (Not (Bin ("|", a, b)))
    | Bin ("~&", a, b) -> fm env (Not (Bin ("&", a, b)))
    | Bin (op, a, b) ->
      let c = List.assoc op [ "&", "and"; "|", "or"; "=>", "imp"; "<=>", "iff" ] in
      out "("; out c; out " "; fm env a; out " "; fm env b; out ")"
    | Quant (_, [], a) -> fm env a
    | Quant (q, v :: vs, a) ->
      incr counter;
      let x = Printf.sprintf "x%d" !counter in
      out "("; out (if q then "all " else "ex "); out x; out "\\ ";
      fm ((v, x) :: env) (Quant (q, vs, a)); out ")" in
  (* Balanced conjunctions keep the formula shallow on large axiom sets. *)
  let rec balanced = function
    | [] -> True
    | [f] -> f
    | fs ->
      let k = List.length fs / 2 in
      let l = List.filteri (fun i _ -> i < k) fs and r = List.filteri (fun i _ -> i >= k) fs in
      Bin ("&", balanced l, balanced r) in
  let goal = match prems, concls with
    | [], [] -> False
    | ps, [] -> Not (balanced ps)
    | [], cs -> balanced cs
    | ps, cs -> Bin ("=>", balanced ps, balanced cs) in
  fm [] goal;
  pr "\nbench-problem %S\n  %s.\n" pname (Buffer.contents buf)

(* ---------------------------------------------------------------- main *)

let () =
  let root = ref None and noeq = ref false and file = ref None and pname = ref None in
  Arg.parse
    [ "-root", Arg.String (fun d -> root := Some d), "DIR  TPTP root for includes";
      "-noeq", Arg.Set noeq, " no equality axioms";
      "-name", Arg.String (fun n -> pname := Some n), "NAME  problem name" ]
    (fun f -> file := Some f) "tptp2elpi [-root DIR] [-noeq] [-name NAME] FILE.p";
  let file = match !file with Some f -> f | None -> prerr_endline "no file"; exit 2 in
  let root = match !root, Sys.getenv_opt "TPTP" with
    | Some d, _ | None, Some d -> d
    | None, None -> Filename.dirname (Filename.dirname (Filename.dirname file)) in
  let pname = match !pname with
    | Some n -> n | None -> Filename.remove_extension (Filename.basename file) in
  try
    let fs = load root file None in
    let is_concl (_, r, _) = r = "conjecture" in
    let prems = List.filter_map (fun ((_, _, f) as s) ->
        if is_concl s then None else Some f) fs in
    let concls = List.filter_map (fun ((_, _, f) as s) ->
        if is_concl s then Some f else None) fs in
    let syms = symbols_of (prems @ concls) in
    let eq = not !noeq && List.exists uses_eq (prems @ concls) in
    let prems = if eq then eq_axioms syms @ prems else prems in
    (* Header lines worth keeping: status and specialist problem class. *)
    let comments =
      read_file file |> String.split_on_char '\n'
      |> List.filter (fun l ->
          List.exists (fun k -> String.length l >= String.length k
                                && String.sub l 0 (String.length k) = k)
            [ "% Status"; "% SPC"; "% Rating" ])
      |> List.map (fun l -> String.sub l 2 (String.length l - 2)) in
    let comments = comments @ (if eq then [ "equality axioms added" ] else []) in
    print_problem stdout pname comments prems concls syms
  with Error e -> Printf.eprintf "tptp2elpi: %s: %s\n" file e; exit 2

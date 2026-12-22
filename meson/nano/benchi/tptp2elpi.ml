(* tptp2elpi: translates a TPTP (or ILTP) problem in fof/cnf syntax into a
   λProlog problem for the nano prover (../nano.elpi) and nanoi.
   From branch meson-nanobench (dde0eb5), changed to read a problem as
   nanoCoP-i does (op_tptp2, leancop_equal): right-associative & and |,
   $true and $false as Otten encodes them, the first conjecture only,
   the equality axioms in his order.

   Usage: tptp2elpi [-root DIR] [-noeq] [-name NAME] FILE.p > FILE.elpi

   - includes are read from DIR (default: $TPTP, else the directory two
     levels above FILE, as in the TPTP and ILTP trees); include selections
     ('file',[n1,n2]) are honoured;
   - quantifiers become HOAS binders: ![X,Y]:F is (all x1\ all x2\ F);
     cnf clauses (and open fof formulas) are closed universally;
   - the problem is (premises => conjecture), or ~premises when there is
     no conjecture (cnf, or fof with negated_conjecture);
   - = is the predicate tptp-eq; when it occurs, the equality axioms
     (reflexivity, symmetry, transitivity, substitutivity for every
     function and predicate) are added to the premises, as leanCoP and
     nanoCoP do; -noeq leaves them out;
   - a symbol f is printed t-f; a name used with two signatures gets its
     arity (t-f-p2, t-f-f1).

   The output starts with "accumulate bench." and a [bench-problem Name F]
   clause, and [bench-noeq Name F0] (F without equality axioms) when
   they were added; bench.elpi holds the driver.  Errors (tff/thf input, syntax)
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
    (* chains of & and | associate to the right, as Otten's xfy operators *)
    let rec chain b =
      if (op = "&" || op = "|") && peek st = Sym op then
        (advance st; Bin (op, b, chain (unit_formula st)))
      else b in
    Bin (op, a, chain b)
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

(* nanoCoP's reading of a formula (op_tptp2): only &, |, =>, <=>, ~ and
   quantifiers; $true is (true___ => true___), $false is
   (false___ & ~false___). *)
let rec cop = function
  | True -> Bin ("=>", Pred ("true___", []), Pred ("true___", []))
  | False -> Bin ("&", Pred ("false___", []), Not (Pred ("false___", [])))
  | Pred _ | Eq _ as a -> a
  | Not a -> Not (cop a)
  | Quant (q, vs, a) -> Quant (q, vs, cop a)
  | Bin ("<=", a, b) -> Bin ("=>", cop b, cop a)
  | Bin ("<~>", a, b) -> Not (Bin ("<=>", cop a, cop b))
  | Bin ("~|", a, b) -> Not (Bin ("|", cop a, cop b))
  | Bin ("~&", a, b) -> Not (Bin ("&", cop a, cop b))
  | Bin (op, a, b) -> Bin (op, cop a, cop b)

(* [conj [a; b; c]] is a & (b & c), as nanoCoP joins the axioms. *)
let rec conj = function
  | [] -> None
  | [f] -> Some f
  | f :: fs -> Option.map (fun g -> Bin ("&", f, g)) (conj fs)

(* nanoCoP's union1: the elements of l1 not in l2, then l2. *)
let union1 l1 l2 = List.filter (fun h -> not (List.mem h l2)) l1 @ l2

(* Predicate and function symbols of positive arity, in nanoCoP's order
   (collect_predfunc, collect_func); = is ("=", 2). *)
let rec collect = function
  | [] -> [], []
  | f :: fs ->
    let p1, f1 = match f with
      | Bin (_, a, b) -> collect [a; b]
      | Not a | Quant (_, _, a) -> collect [a]
      | Pred (p, ts) when ts <> [] -> [ (p, List.length ts) ], collect_fun ts
      | Eq (a, b) -> [ ("=", 2) ], collect_fun [a; b]
      | _ -> [], [] in
    let p2, f2 = collect fs in
    union1 p1 p2, union1 f1 f2
and collect_fun = function
  | [] -> []
  | t :: ts ->
    let f2 = match t with
      | Fun (f, args) when args <> [] -> union1 [ (f, List.length args) ] (collect_fun args)
      | _ -> [] in
    union1 f2 (collect_fun ts)

(* nanoCoP's leancop_equal: when = occurs, F becomes ((E, A) => C) if it
   is (A => C), else (E => F); E is reflexivity, symmetry and
   transitivity, then substitutivity for the predicates, then for the
   functions. *)
let leancop_equal f =
  let preds, funs = collect [f] in
  if not (List.mem ("=", 2) preds) then None else begin
    let preds = List.filter (( <> ) ("=", 2)) preds in
    let x i = Var (Printf.sprintf "X%d" i) and y i = Var (Printf.sprintf "Y%d" i) in
    let name = function Var v -> v | Fun _ -> assert false in
    let subst n concl =
      let xs = List.init n x and ys = List.init n y in
      let hyp = Option.get (conj (List.map2 (fun a b -> Eq (a, b)) xs ys)) in
      Quant (true, List.concat (List.map2 (fun a b -> [ name a; name b ]) xs ys),
             concl hyp xs ys) in
    let basic =
      Bin ("&", Quant (true, [ "X0" ], Eq (x 0, x 0)),
           Bin ("&", Quant (true, [ "X0"; "X1" ], Bin ("=>", Eq (x 0, x 1), Eq (x 1, x 0))),
                Quant (true, [ "X0"; "X1"; "X2" ],
                       Bin ("=>", Bin ("&", Eq (x 0, x 1), Eq (x 1, x 2)), Eq (x 0, x 2))))) in
    let pred (p, n) =
      subst n (fun hyp xs ys -> Bin ("=>", Bin ("&", hyp, Pred (p, xs)), Pred (p, ys))) in
    let func (g, n) =
      subst n (fun hyp xs ys -> Bin ("=>", hyp, Eq (Fun (g, xs), Fun (g, ys)))) in
    let join a b = match b with None -> a | Some b -> Bin ("&", a, b) in
    let e = join (join basic (conj (List.map pred preds))) (conj (List.map func funs)) in
    Some (match f with
        | Bin ("=>", a, c) -> Bin ("=>", Bin ("&", e, a), c)
        | _ -> Bin ("=>", e, f))
  end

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

(* Prints the problem as [bench-problem Name F] and, when equality axioms
   were added, [bench-noeq Name F0] without them. *)
let print_problem oc pname comments syms f f0 =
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
  let rec fm out env = function
    | Pred (p, []) -> out (name (p, true, 0))
    | Pred (p, ts) ->
      out "("; out (name (p, true, List.length ts));
      List.iter (fun t -> out " "; out (tm env t)) ts; out ")"
    | Eq (a, b) -> out "(tptp-eq "; out (tm env a); out " "; out (tm env b); out ")"
    | True -> out "top"
    | False -> out "bot"
    | Not a -> out "(neg "; fm out env a; out ")"
    | Bin (op, a, b) ->
      let c = List.assoc op [ "&", "and"; "|", "or"; "=>", "imp"; "<=>", "iff" ] in
      out "("; out c; out " "; fm out env a; out " "; fm out env b; out ")"
    | Quant (_, [], a) -> fm out env a
    | Quant (q, v :: vs, a) ->
      incr counter;
      let x = Printf.sprintf "x%d" !counter in
      out "("; out (if q then "all " else "ex "); out x; out "\\ ";
      fm out ((v, x) :: env) (Quant (q, vs, a)); out ")" in
  let text f = let b = Buffer.create 4096 in fm (Buffer.add_string b) [] f; Buffer.contents b in
  pr "\nbench-problem %S\n  %s.\n" pname (text f);
  Option.iter (fun f0 -> pr "\nbench-noeq %S\n  %s.\n" pname (text f0)) f0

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
        if is_concl s then None else Some (cop f)) fs in
    (* nanoCoP keeps the first conjecture *)
    let concl = List.find_map (fun ((_, _, f) as s) ->
        if is_concl s then Some (cop f) else None) fs in
    (* (premises => conjecture), or ~premises without a conjecture *)
    let problem = match conj prems, concl with
      | None, None -> fail "empty problem"
      | Some a, None -> Not a
      | None, Some c -> c
      | Some a, Some c -> Bin ("=>", a, c) in
    let with_eq = if !noeq then None else leancop_equal problem in
    let f, f0 = match with_eq with None -> problem, None | Some g -> g, Some problem in
    let syms = symbols_of [ f ] in
    (* Header lines worth keeping: status and specialist problem class. *)
    let comments =
      read_file file |> String.split_on_char '\n'
      |> List.filter (fun l ->
          List.exists (fun k -> String.length l >= String.length k
                                && String.sub l 0 (String.length k) = k)
            [ "% Status"; "% SPC"; "% Rating" ])
      |> List.map (fun l -> String.sub l 2 (String.length l - 2)) in
    let comments = comments @ (if f0 <> None then [ "equality axioms added" ] else []) in
    print_problem stdout pname comments syms f f0
  with Error e -> Printf.eprintf "tptp2elpi: %s: %s\n" file e; exit 2

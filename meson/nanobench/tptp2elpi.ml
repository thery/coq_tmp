(* tptp2elpi: translates a TPTP (or ILTP) problem in fof/cnf syntax into a
   λProlog problem for the nano prover (../nano/nano.elpi) or, with -i,
   for nanoi (../nano/nanoi.elpi).

   Usage: tptp2elpi [-root DIR] [-noeq] [-i] [-name NAME] FILE.p > FILE.elpi

   - includes are read from DIR (default: $TPTP, else the directory two
     levels above FILE, as in the TPTP and ILTP trees); include selections
     ('file',[n1,n2]) are honoured;
   - quantifiers become HOAS binders: ![X,Y]:F is (all x1\ all x2\ F);
     cnf clauses (and open fof formulas) are closed universally;
   - the problem is the formula nanoCoP 2.0 proves (tptp.ml): premises =>
     first conjecture, or ~premises when there is no conjecture (cnf, or
     fof with negated_conjecture), & and | nested to the right;
   - = is the predicate tptp-eq; when it occurs, nanoCoP's equality
     axioms (leancop_equal: reflexivity, symmetry, transitivity,
     substitutivity for every predicate and function, in its order) are
     added to the premises; -noeq leaves them out;
   - a symbol f is printed t-f; a name used with two signatures gets its
     arity (t-f-p2, t-f-f1).

   The output starts with "accumulate bench." and a [bench-problem Name F]
   clause; bench.elpi holds the driver.  With -i (the input of nanoCoP-i):
   $true and $false are read as Otten's atoms (Tptp.truth_atoms), the
   output starts with "accumulate benchi." (benchi.elpi, the driver of
   nanoi) and, when equality axioms were added, a [bench-noeq Name F0]
   clause gives F without them (for the noeq settings).  Errors (tff/thf
   input, syntax) go to stderr with exit code 2. *)

open Tptp

let print_problem oc ~nanoi pname { comments; goal; goal_noeq; syms } =
  let name = namer syms in
  let pr fmt = Printf.fprintf oc fmt in
  pr "%% %s, translated by tptp2elpi\n" pname;
  List.iter (pr "%% %s\n") comments;
  pr "accumulate %s.\n\n" (if nanoi then "benchi" else "bench");
  List.iter (fun ((_, p, n) as x) ->
      let args = String.concat "" (List.init n (fun _ -> "ind -> ")) in
      pr "symb %s : %s%s.\n" (name x) args (if p then "form" else "ind")) syms;
  let counter = ref 0 in
  let rec tm env = function
    | Var v -> (try SMap.find v env with Not_found -> fail "free variable %s" v)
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
      fm out (SMap.add v x env) (Quant (q, vs, a)); out ")" in
  let text f = let b = Buffer.create 4096 in fm (Buffer.add_string b) SMap.empty f; Buffer.contents b in
  pr "\nbench-problem %S\n  %s.\n" pname (text goal);
  if nanoi then Option.iter (fun f0 -> pr "\nbench-noeq %S\n  %s.\n" pname (text f0)) goal_noeq

let () =
  let root = ref None and noeq = ref false and nanoi = ref false
  and file = ref None and pname = ref None in
  Arg.parse
    [ "-root", Arg.String (fun d -> root := Some d), "DIR  TPTP root for includes";
      "-noeq", Arg.Set noeq, " no equality axioms";
      "-i", Arg.Set nanoi, " input of nanoCoP-i, for nanoi (benchi.elpi)";
      "-name", Arg.String (fun n -> pname := Some n), "NAME  problem name" ]
    (fun f -> file := Some f) "tptp2elpi [-root DIR] [-noeq] [-i] [-name NAME] FILE.p";
  let file = match !file with Some f -> f | None -> prerr_endline "no file"; exit 2 in
  let root = Option.value !root ~default:(default_root file) in
  let pname = match !pname with
    | Some n -> n | None -> Filename.remove_extension (Filename.basename file) in
  try print_problem stdout ~nanoi:!nanoi pname
        (problem ~atoms:!nanoi ~root ~noeq:!noeq file)
  with Error e -> Printf.eprintf "tptp2elpi: %s: %s\n" file e; exit 2

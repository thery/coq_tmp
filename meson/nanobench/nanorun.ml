(* nanorun: runs nano (../nano/nano.elpi) on a TPTP (or ILTP) fof/cnf
   problem without a λProlog problem file.  The problem is read by the
   parser of tptp.ml and handed to Elpi as a term, so Elpi parses,
   compiles and type checks only nano.elpi and bench.elpi.

   Usage: nanorun [-root DIR] [-noeq] [-set SETTINGS] [-search] [-max-steps N] [-I DIR]... FILE.p
   (-search: runs nano-search.elpi, the search alone, with bench-search.elpi;
   no step count)

   The query is [tptp-problem Name F, run-problem Name [SETTINGS] F]
   (bench.elpi), SETTINGS in Elpi syntax (default "cut, comp 7"):
   the builtin [tptp-problem] gives the problem's formula.  The symbols of
   the problem (t-f, ...) are global constants declared before Elpi is
   initialized; the connectives and tptp-eq are the program's constants.
   Quantifiers become λ-terms: bound variables are de Bruijn levels, x\ at
   depth d binds level d.  The loading times go to stderr; on success it
   prints the number of extension steps (STEPS) and the CPU time from the
   problem handed to the prover to the end (CPU, seconds).  -max-steps N:
   the search stops at the extension step N + 1 and prints "BUDGET N" (a
   bound in steps, the same on every machine). *)

open Elpi.API
open Tptp

let time = Unix.gettimeofday

(* CPU time when the problem was handed to the prover (see [embed]). *)
let cpu0 = ref 0.

let () =
  let t0 = time () in
  let root = ref None and noeq = ref false and set = ref "cut, comp 7"
  and file = ref None and dirs = ref [] and search = ref false and max_steps = ref 0 in
  Arg.parse
    [ "-root", Arg.String (fun d -> root := Some d), "DIR  TPTP root for includes";
      "-noeq", Arg.Set noeq, " no equality axioms";
      "-set", Arg.Set_string set, "SETTINGS  nanoCoP settings, e.g. \"reo 22, conj, cut\"";
      "-search", Arg.Set search, " nano-search (no certificate, no step count)";
      "-max-steps", Arg.Set_int max_steps, "N  stop after N extension steps (BUDGET N)";
      "-I", Arg.String (fun d -> dirs := d :: !dirs), "DIR  where the .elpi files are" ]
    (fun f -> file := Some f) "nanorun [-root DIR] [-noeq] [-set SETTINGS] [-search] [-max-steps N] [-I DIR]... FILE.p";
  let file = match !file with Some f -> f | None -> prerr_endline "no file"; exit 2 in
  let root = Option.value !root ~default:(default_root file) in
  let pname = Filename.remove_extension (Filename.basename file) in
  let pb = try problem ~root ~noeq:!noeq file
    with Error e -> Printf.eprintf "nanorun: %s: %s\n" file e; exit 2 in
  let t1 = time () in
  let sym = Hashtbl.create 1024 and name = namer pb.syms in
  List.iter (fun s ->
      Hashtbl.replace sym s (RawData.Constants.declare_global_symbol (name s))) pb.syms;
  (* A formula as an Elpi term of type form, at depth [depth]. *)
  let embed ~depth st f =
    let c = (* the program's constants, looked up once *)
      let tbl = List.map (fun s -> s, RawQuery.global_name_to_constant st s)
          [ "and"; "or"; "imp"; "iff"; "neg"; "top"; "bot"; "all"; "ex"; "tptp-eq" ] in
      fun s -> List.assoc s tbl in
    let app k = function
      | [] -> RawData.mkGlobal k
      | x :: xs -> RawData.mkAppGlobal k x xs in
    let rec tm env = function
      | Var v -> RawData.mkBound (SMap.find v env)
      | Fun (f, ts) -> app (Hashtbl.find sym (f, false, List.length ts)) (List.map (tm env) ts) in
    let rec fm d env = function
      | Pred (p, ts) -> app (Hashtbl.find sym (p, true, List.length ts)) (List.map (tm env) ts)
      | Eq (a, b) -> app (c "tptp-eq") [ tm env a; tm env b ]
      | True -> app (c "top") []
      | False -> app (c "bot") []
      | Not a -> app (c "neg") [ fm d env a ]
      | Bin (op, a, b) ->
        let k = List.assoc op [ "&", "and"; "|", "or"; "=>", "imp"; "<=>", "iff" ] in
        app (c k) [ fm d env a; fm d env b ]
      | Quant (_, [], a) -> fm d env a
      | Quant (q, v :: vs, a) ->
        app (c (if q then "all" else "ex"))
          [ RawData.mkLam (fm (d + 1) (SMap.add v d env) (Quant (q, vs, a))) ] in
    let t = fm depth SMap.empty f in
    let t3 = time () in
    Printf.eprintf "LOAD %s tptp %.2f total %.2f\n%!" pname (t1 -. t0) (t3 -. t0);
    cpu0 := Sys.time ();
    st, t, [] in
  let form = { Conversion.ty = TyName "form"; pp_doc = (fun _ () -> ()); constants = [];
               pp = (fun fmt _ -> Format.pp_print_string fmt "<form>");
               embed; readback = (fun ~depth:_ _ _ -> assert false) } in
  let steps = ref 0 in
  let builtin = BuiltIn.declare ~file_name:"nanorun.elpi" [
      LPCode "data form.";        (* also declared by nano.elpi *)
      MLCode (Pred ("tptp-problem",
                    Out (BuiltInData.string, "Name",
                         Out (form, "F", Easy "the problem given to nanorun")),
                    fun _ _ ~depth:_ -> BuiltInPredicate.Notation.(!: pname +! pb.goal)),
              DocAbove);
      MLCode (Pred ("bench-step", Easy "counts an extension step",
                    fun ~depth:_ -> incr steps;
                      if !max_steps > 0 && !steps > !max_steps then raise Exit), DocAbove) ] in
  let elpi = Setup.init ~builtins:[ Elpi.Builtin.std_builtins; builtin ]
      ~file_resolver:(Parse.std_resolver ~paths:(List.rev !dirs) ()) () in
  (* Elpi 4.1.1: the parser and the compiler return their errors. *)
  let ok (x, errs, _) =
    match errs with [] -> x | e :: _ -> prerr_endline (Error.show e); exit 2 in
  let ok1 (r, _) = match r with Ok x -> x | Error e -> prerr_endline (Error.show e); exit 2 in
  let prog = ok (Compile.program ~elpi
      (ok (Parse.program ~elpi (if !search then "bench-search.elpi" else "bench.elpi")))) in
  let goal = ok1 (Parse.query ~elpi ~loc:(Ast.Loc.initial "nanorun")
      ~text:(Printf.sprintf
                (if !search then "tptp-problem Name F, run-problem Name [%s] F."
                 else "tptp-problem Name F, (extended :- bench-step, !) ==> run-problem Name [%s] F.")
                !set)) in
  match (try Execute.once (Compile.optimize (ok1 (Compile.query prog goal)))
         with Exit -> Printf.printf "BUDGET %d\n" !max_steps; exit 1) with
  | Success _ ->
    if not !search then Printf.printf "STEPS %d\n" !steps;
    Printf.printf "CPU %.3f\n" (Sys.time () -. !cpu0)
  | Failure | NoMoreSteps -> exit 1

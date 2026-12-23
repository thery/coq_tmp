(* level2bench: the level-2 bench from bench/LEVEL2.md.  For each lemma of
   mathcomp listed there, the goal is its statement and the lemmas
   given are the lemmas its proof cites.

   Usage (from meson/, see bench/run2.sh):
     ocaml bench/level2bench.ml resolve bench/LEVEL2.md > DIR/Resolve.v
       an Elpi query per name (the lemma, qualified by its file, and each
       cited name, first qualified by the file then alone): prints
       [RES key kind path] with kind [gref] or [abbrev], or [RES key none];
     ocaml bench/level2bench.ml insts bench/LEVEL2.md RESOLVE.log > DIR/Inst.v
       a query per problem of bench/Level2Inst.v: the cited lemmas with head
       variables (a variable that is the head of an atom, [leT] in
       [path.sorted_uniq]: [transitive leT]) and the values of these
       variables in the proof of the problem: [INST key lemma (@lemma _ v)];
     ocaml bench/level2bench.ml gen bench/LEVEL2.md RESOLVE.log INST.log T DIR
       writes DIR/L2_<file>.v: for each lemma whose name is found, an
       attempt of meson and of firstorder with the cited names found (meson
       gets the instances of INST.log in place of a lemma with head
       variables, one per value found, the lemma itself when no value was
       read; firstorder:
       its solver is auto without hints, firstorder+core: auto with the
       hints of core, its default, where mathcomp puts some lemmas)
       (timeout T s), DIR/W2_<file>.v: the same goals with meson_why
       (bench/MesonWhy.v), one file per mathcomp file as for L2 (each goal
       in [Fail (..; fail)]: an error does not stop the file), and DIR/names.txt: lemma, cited names found,
       cited names not found. *)

(* The library loaded: MC_REQUIRE, default [all_boot] (the held-out test of
   BENCH2.md uses [all_boot all_fingroup all_algebra]). *)
let require = match Sys.getenv_opt "MC_REQUIRE" with
  | Some s when s <> "" -> s | _ -> "all_boot"

(* FIRSTORDER=0: no firstorder attempts (they do not depend on the options
   of meson). *)
let firstorder = Sys.getenv_opt "FIRSTORDER" <> Some "0"

let read_lines f =
  let ic = open_in f in
  let rec go acc = match input_line ic with
    | l -> go (l :: acc) | exception End_of_file -> close_in ic; List.rev acc in
  go []

let words s = List.filter (( <> ) "") (String.split_on_char ' ' s)

(* Rows [| f.v | lemma | cited |] of the second table. *)
let rows file =
  List.filter_map (fun l ->
      match List.map String.trim (String.split_on_char '|' l) with
      | [""; f; lem; cited; ""] when Filename.check_suffix f ".v"
                                     && not (String.length cited > 0
                                             && cited.[0] >= '0' && cited.[0] <= '9') ->
          Some (Filename.chop_suffix f ".v", lem, words cited)
      | _ -> None) (read_lines file)

let resolve md =
  Printf.printf "From elpi Require Import elpi.\n\
    From mathcomp Require Import %s.\n\
    Elpi Command resolve.\n\
    Elpi Accumulate lp:{{\n\
    main [str K, str S] :- coq.locate-all S L, res K L.\n\
    pred res i:string, i:list located.\n\
    res K [loc-gref GR|_] :- !, coq.gref->path GR P, coq.gref->id GR Id,\n\
   \  std.string.concat \".\" {std.append P [Id]} N, coq.say \"RES\" K \"gref\" N.\n\
    res K [loc-abbreviation _|_] :- !, coq.say \"RES\" K \"abbrev\".\n\
    res K _ :- coq.say \"RES\" K \"none\".\n\
    }}.\n" require;
  let seen = Hashtbl.create 100 in
  let ident c = match c.[0] with 'a'..'z' | 'A'..'Z' | '_' -> true | _ -> false in
  let ok s = not (String.contains s '\'') && List.for_all (fun c -> c <> "" && ident c)
      (String.split_on_char '.' s) in
  let q s = if ok s && not (Hashtbl.mem seen s) then begin
      Hashtbl.add seen s ();
      Printf.printf "Elpi resolve \"%s\" \"%s\".\n" s s end in
  List.iter (fun (f, lem, cited) ->
      q (f ^ "." ^ lem); q lem;
      List.iter (fun c -> q (f ^ "." ^ c); q c) cited) (rows md)

(* [found log] : name -> (kind, path) *)
let found log =
  let t = Hashtbl.create 100 in
  List.iter (fun l -> match words l with
      | ["RES"; k; "gref"; p] -> Hashtbl.replace t k (`Gref p)
      | ["RES"; k; "abbrev"] -> Hashtbl.replace t k `Abbrev
      | _ -> ()) (read_lines log);
  t

(* [problem look f lem cited]: the full names of the goal and of the cited
   lemmas found ([None]: the goal is not found).  A name is looked up
   qualified by the file, then alone; the goal itself is not given. *)
let problem look f lem cited =
  let key = f ^ "." ^ lem in
  let in_file p = (* mathcomp.<library>.f.<name> *)
    match String.split_on_char '.' p with
    | "mathcomp" :: _ :: f' :: _ :: _ -> f' = f | _ -> false in
  let goal = match look key, look lem with
    | Some (`Gref p), _ -> Some p
    | _, Some (`Gref p) when in_file p -> Some p
    | _ -> None in
  match goal with
  | Some p ->
      (* a cited name: first in the file, then alone *)
      let res c = match look (f ^ "." ^ c) with
        | Some (`Gref p) -> Some (`Gref p)
        | _ -> look c in
      let grefs = List.filter_map (fun c -> match res c with
          | Some (`Gref q) when q <> p -> Some q | _ -> None) cited in
      let missing = List.filter (fun c -> match res c with
          | Some (`Gref _) -> false | _ -> true) cited in
      Some (p, grefs, missing)
  | _ -> None

(* Head variables (bench/Level2Inst.v): one query per problem, for the
   cited lemmas found. *)
let insts md log =
  let t = found log in
  Printf.printf "From mathcomp Require Import %s.\n\
    From Meson Require Import bench.Level2Inst.\n" require;
  List.iter (fun (f, lem, cited) ->
      match problem (Hashtbl.find_opt t) f lem cited with
      | Some (goal, (_ :: _ as grefs), _) ->
          Printf.printf "Elpi level2_inst \"%s.%s\" \"%s\" %s.\n" f lem goal
            (String.concat " " (List.map (Printf.sprintf "\"%s\"") grefs))
      | _ -> ()) (rows md)

(* [inst_table log]: (key, cited) -> the instances ([INST] lines), in order. *)
let inst_table log =
  let t = Hashtbl.create 100 in
  List.iter (fun l -> match String.split_on_char ' ' l with
      | "INST" :: k :: c :: _ :: _ ->
          let pre = String.length ("INST " ^ k ^ " " ^ c ^ " ") in
          let v = String.sub l pre (String.length l - pre) in
          let old = Option.value ~default:[] (Hashtbl.find_opt t (k, c)) in
          Hashtbl.replace t (k, c) (old @ [v])
      | _ -> ()) (read_lines log);
  t

let gen md log ilog timeout dir =
  let t = found log in
  let look s = Hashtbl.find_opt t s in
  let it = inst_table ilog in
  let files = Hashtbl.create 20 and whys = Hashtbl.create 20 and order = ref [] in
  let names = open_out (Filename.concat dir "names.txt") in
  List.iter (fun (f, lem, cited) ->
      let key = f ^ "." ^ lem in
      match problem look f lem cited with
      | Some (goal, grefs, missing) ->
          (* a cited lemma with head variables: its instances read in the
             proof of the goal (bench/Level2Inst.v), else the lemma *)
          let given = List.concat_map (fun p ->
              match Hashtbl.find_opt it (key, p) with
              | Some vs -> vs | None -> ["@" ^ p]) grefs in
          Printf.fprintf names "%s | %s | %s\n" key (String.concat " " grefs)
            (String.concat " " missing);
          let b = match Hashtbl.find_opt files f with
            | Some b -> b
            | None -> let b = Buffer.create 1000 in
                Hashtbl.add files f b; order := f :: !order; b in
          let stmt = Printf.sprintf "Goal ltac:(let t := type of @%s in exact t).\nProof." goal in
          Printf.bprintf b "%s Fail (cut True; [intros _; once (time \"%s meson\" (timeout %s (solve [meson [%s]]))) | ]; fail). Abort.\n"
            stmt key timeout (String.concat "; " given);
          let w = match Hashtbl.find_opt whys f with
            | Some w -> w
            | None -> let w = Buffer.create 1000 in Hashtbl.add whys f w; w in
          Printf.bprintf w "Goal ltac:(let t := type of @%s in exact t).\nProof. intros. Fail (first [timeout 5 (elpi meson_why \"%s\"%s) | idtac \"WHY %s why-timeout\"]; fail). Abort.\n"
            goal key (String.concat "" (List.map (fun p -> " (@" ^ p ^ ")") grefs)) key;
          let using = if grefs = [] then "" else " using " ^ String.concat ", " grefs in
          if firstorder then begin
          Printf.bprintf b "Set Firstorder Solver auto with nocore.\n%s Fail (cut True; [intros _; once (time \"%s firstorder\" (timeout %s (solve [intros; firstorder%s]))) | ]; fail). Abort.\n"
            stmt key timeout using;
          Printf.bprintf b "Set Firstorder Solver auto.\n%s Fail (cut True; [intros _; once (time \"%s firstorder+core\" (timeout %s (solve [intros; firstorder%s]))) | ]; fail). Abort.\n"
            stmt key timeout using end
      | _ -> Printf.fprintf names "%s | NOT FOUND |\n" key)
    (rows md);
  close_out names;
  List.iter (fun f ->
      let oc = open_out (Filename.concat dir ("L2_" ^ f ^ ".v")) in
      Printf.fprintf oc "From Meson Require Import MesonFO.\n\
        From mathcomp Require Import %s.\nSet Printing Width 1000.\n" require;
      Buffer.output_buffer oc (Hashtbl.find files f);
      close_out oc;
      let w = open_out (Filename.concat dir ("W2_" ^ f ^ ".v")) in
      Printf.fprintf w "From Meson Require Import MesonWhy.\n\
        From mathcomp Require Import %s.\nFrom elpi Require Import elpi.\n" require;
      Buffer.output_buffer w (Hashtbl.find whys f);
      close_out w) (List.rev !order)

let () = match Array.to_list Sys.argv with
  | [_; "resolve"; md] -> resolve md
  | [_; "insts"; md; log] -> insts md log
  | [_; "gen"; md; log; ilog; timeout; dir] -> gen md log ilog timeout dir
  | _ -> prerr_endline "usage: see the header of bench/level2bench.ml"; exit 2

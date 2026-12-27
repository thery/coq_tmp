(* The gap set: small goals of the four kinds where mitauto is slower than
   itauto or fails (graph colouring as CNF, random 3-SAT over booleans,
   intuitionistic goals, equivalences), 2 to 4 sizes each.  Writes
   Gap.v (the statements, Stdlib only), mitauto/NAME.v and itauto/NAME.v
   (one file per goal and tool, an untimed warm-up goal first),
   phase/NAME.v (the steps of mitauto timed one by one), goals.txt.
   Run with: ocaml gen.ml   (fixed seeds: the output is always the same) *)

let buf = Buffer.create 100000
let pr fmt = Printf.bprintf buf fmt

type f = A of string | Not of f | And of f list | Or of f list | Imp of f * f
       | Iff of f * f | Fls | Raw of string

let rec show = function
  | A s | Raw s -> s
  | Fls -> "False"
  | Not a -> "~ " ^ atom a
  | And [] -> "True" | And [a] -> show a
  | And l -> String.concat " /\\ " (List.map atom l)
  | Or [] -> "False" | Or [a] -> show a
  | Or l -> String.concat " \\/ " (List.map atom l)
  | Imp (a, b) -> atom a ^ " -> " ^ show b
  | Iff (a, b) -> atom a ^ " <-> " ^ atom b
and atom f = match f with
  | A _ | Fls -> show f
  | _ -> "(" ^ show f ^ ")"

let imps hs c = List.fold_right (fun h c -> Imp (h, c)) hs c
let range a b = List.init (max 0 (b - a + 1)) (fun i -> a + i)

type goal = { name : string; fam : string; binders : string; stmt : string }
let goals = ref []
let add name fam binders stmt = goals := { name; fam; binders; stmt } :: !goals

(* ---- col: the complete graph K_n with n-1 colours (unsatisfiable), as
   CNF: each vertex has a colour (c v 1 \/ .. \/ c v k), adjacent
   vertices differ (~ c u j \/ ~ c v j).  colimp: the same with the
   second kind of clause written c u j -> c v j -> False (the shape of
   the pigeon-hole goals). *)
let c v j = A (Printf.sprintf "c %d %d" v j)
let col n imp =
  let k = n - 1 in
  let some = List.map (fun v -> Or (List.map (c v) (range 1 k))) (range 1 n) in
  let diff = List.concat_map (fun u -> List.concat_map (fun v ->
      List.map (fun j -> if imp then Imp (c u j, Imp (c v j, Fls))
                         else Or [Not (c u j); Not (c v j)]) (range 1 k))
      (range (u + 1) n)) (range 1 n) in
  imps (some @ diff) Fls
let () =
  List.iter (fun n -> add (Printf.sprintf "col%d" n) "col" "(c : nat -> nat -> Prop)" (show (col n false))) [4; 5; 6];
  List.iter (fun n -> add (Printf.sprintf "colimp%d" n) "col" "(c : nat -> nat -> Prop)" (show (col n true))) [4; 5; 6]

(* ---- bsat: random 3-clauses on n variables (3 distinct variables,
   random signs), added until there is no model (checked on all 2^n
   assignments).  bsat: over booleans, one hypothesis is_true (x || negb y
   || z) per clause; psat: the same clauses over Prop (p i \/ ~ p j \/ ..). *)
let ksat k n seed =
  Random.init seed;
  let models = Array.make (1 lsl n) true in
  let left = ref (1 lsl n) and cls = ref [] in
  while !left > 0 do
    let vs = ref [] in
    while List.length !vs < k do
      let v = Random.int n in if not (List.mem v !vs) then vs := v :: !vs done;
    let c = List.map (fun v -> (v, Random.bool ())) !vs in
    cls := c :: !cls;
    Array.iteri (fun m ok ->
      if ok && List.for_all (fun (v, s) -> ((m lsr v) land 1 = 1) <> s) c
      then (models.(m) <- false; decr left)) models
  done;
  List.rev !cls
let blit (v, s) = if s then Printf.sprintf "b %d" v else Printf.sprintf "negb (b %d)" v
let bclause c = Raw ("is_true (" ^ String.concat " || " (List.map blit c) ^ ")")
(* esat: the same with (..) = true: itauto (9.1.0 on cyp92) fails on the
   is_true form ("Leaf tactic cannot prove"), it reads the = true form *)
let eclause c = Raw ("(" ^ String.concat " || " (List.map blit c) ^ ") = true")
let plit (v, s) = let a = A (Printf.sprintf "p %d" v) in if s then a else Not a
(* dsat: the same clauses with Prop connectives on the bool atoms
   is_true (b i): the formula itauto builds from bsat (its reification reads
   ||, negb under is_true as connectives on decidable atoms, Formula.v
   to_formula); for mitauto, a prototype of that reading. *)
let dlit (v, s) = let a = A (Printf.sprintf "is_true (b %d)" v) in if s then a else Not a
let () = List.iter (fun n ->
  let cls = ksat 3 n 7 in
  add (Printf.sprintf "bsat%d" n) "bsat" "(b : nat -> bool)" (show (imps (List.map bclause cls) Fls));
  add (Printf.sprintf "esat%d" n) "bsat" "(b : nat -> bool)" (show (imps (List.map eclause cls) Fls));
  add (Printf.sprintf "psat%d" n) "bsat" "(p : nat -> Prop)"
    (show (imps (List.map (fun c -> Or (List.map plit c)) cls) Fls));
  add (Printf.sprintf "dsat%d" n) "bsat" "(b : nat -> bool)"
    (show (imps (List.map (fun c -> Or (List.map dlit c)) cls) Fls)))
  [8; 12; 16]

(* ---- dns: the double-negation shift on n pairs,
   (a1 -> ~~ b1) /\ .. /\ (an -> ~~ bn) -> ~~ ((a1 -> b1) /\ .. /\ (an -> bn)),
   intuitionistically valid, the atoms not decidable. *)
let a i = A (Printf.sprintf "a %d" i)
let b i = A (Printf.sprintf "b %d" i)
let dns n =
  Imp (And (List.map (fun i -> Imp (a i, Not (Not (b i)))) (range 1 n)),
       Not (Not (And (List.map (fun i -> Imp (a i, b i)) (range 1 n)))))
let () = List.iter (fun n ->
  add (Printf.sprintf "dns%d" n) "dns" "(a b : nat -> Prop)" (show (dns n))) [2; 3; 4]

(* ---- iff: the goals of bench/gen.ml (debruijn, equiv) written with
   <-> instead of its unfolding, and a transitivity chain. *)
let q i = A (Printf.sprintf "q %d" i)
let debruijn n =
  let m = 2 * n + 1 in
  let all = And (List.map q (range 1 m)) in
  let nxt i = if i = m then 1 else i + 1 in
  Imp (And (List.map (fun i -> Imp (Iff (q i, q (nxt i)), all)) (range 1 m)), all)
let equiv n =
  let l = List.fold_left (fun a i -> Iff (a, q i)) (q 1) (range 2 n) in
  let r = List.fold_left (fun a i -> Iff (q i, a)) (q 1) (range 2 n) in
  Iff (l, r)
let trans n = imps (List.map (fun i -> Iff (q i, q (i + 1))) (range 1 (n - 1))) (Iff (q 1, q n))
let () =
  List.iter (fun n -> add (Printf.sprintf "trans%d" n) "iff" "(q : nat -> Prop)" (show (trans n))) [3; 6];
  List.iter (fun n -> add (Printf.sprintf "idebruijn%d" n) "iff" "(q : nat -> Prop)" (show (debruijn n))) [1; 2];
  List.iter (fun n -> add (Printf.sprintf "iequiv%d" n) "iff" "(q : nat -> Prop)" (show (equiv n))) [2; 3]

let goals = List.rev !goals
let write file =
  let oc = open_out file in Buffer.output_buffer oc buf; close_out oc; Buffer.clear buf
let header = "(* Generated by gen.ml: do not edit. *)\n"
let warm tac = pr "Goal forall A B : Prop, A -> (A -> B) -> B.\nProof. intros. %s. Qed.\n\n" tac

let () =
  pr "%sFrom Stdlib Require Import Bool.\nOpen Scope bool_scope.\n\n" header;
  List.iter (fun g -> pr "(* family %s *)\nDefinition %s := forall %s, %s.\n\n" g.fam g.name g.binders g.stmt) goals;
  write "Gap.v";
  let files dir hd tac =
    (try Sys.mkdir dir 0o755 with Sys_error _ -> ());
    List.iter (fun g ->
      pr "%s%s" header hd;
      warm tac;
      pr "Goal %s.\nProof. idtac \"== %s %s\". unfold %s; intros. Time %s. Time Qed.\n"
        g.name g.fam g.name g.name tac;
      write (Filename.concat dir (g.name ^ ".v"))) goals in
  files "mitauto" "From mathcomp Require Import boot.\nFrom ItautoMC Require Import Tactic.\nRequire Import Gap.\n\n" "mitauto";
  (* mitautofix: prototype of two rules of itauto's reading, by unfolding
     first: <-> as a conjunction of two implications (Formula.v to_formula,
     case IFF) and ~ A as A -> False, so that a goal ~ A gives the
     premise A and the goal False (cdcl.ml: gen_conflicts unfolds not,
     then intro_impl flattens the premises) *)
  files "mitautofix" "From mathcomp Require Import boot.\nFrom ItautoMC Require Import Tactic.\nRequire Import Gap.\n\n" "unfold iff, not in *; mitauto";
  files "itauto" "From Cdcl Require Import Itauto.\nRequire Import Gap.\n\n" "itauto idtac";
  (* phase/NAME.v: the steps of [mitauto] one by one (the goals need no
     theory, so one read and one close), then the bare solver in the VM *)
  (try Sys.mkdir "phase" 0o755 with Sys_error _ -> ());
  List.iter (fun g ->
    pr "%sFrom elpi Require Import elpi.\nFrom mathcomp Require Import boot.\nFrom ItautoMC Require Import Form Lit Solver Tactic.\nRequire Import Gap.\n\n" header;
    warm "mitauto";
    pr "Goal %s.\nProof. idtac \"== %s %s\". unfold %s; intros.\n" g.name g.fam g.name g.name;
    pr "idtac \"-- read\". Time elpi mitauto read.\n";
    pr "idtac \"-- vm\". Time (match goal with |- itp_goal _ _ ?t ?n _ => let r := eval vm_compute in (ISolver.solve t n) in idtac end).\n";
    pr "idtac \"-- close+qed\". Time ltac2:(itp_close ()).\nTime Qed.\n";
    write (Filename.concat "phase" (g.name ^ ".v"))) goals;
  (* count/NAME.v: the counters of the search (Count.v), iff unfolded, with the split of the solver (0) and the prototype split (1) *)
  (try Sys.mkdir "count" 0o755 with Sys_error _ -> ());
  List.iter (fun g ->
    pr "%sFrom elpi Require Import elpi.\nFrom mathcomp Require Import boot.\nFrom ItautoMC Require Import Form Lit Solver Tactic.\nRequire Import Gap Count.\n\n" header;
    pr "Goal %s.\nProof. unfold %s; intros. unfold iff in *. elpi mitauto read.\n" g.name g.name;
    List.iter (fun v ->
      pr "Time (match goal with |- itp_goal _ _ ?t ?n _ => let r := eval vm_compute in (stats %d t n) in idtac \"@@ %s split%d\" r end).\n" v g.name v) [0; 1];
    pr "Abort.\n";
    write (Filename.concat "count" (g.name ^ ".v"))) goals;
  List.iter (fun g -> pr "%s %s\n" g.fam g.name) goals;
  write "goals.txt"

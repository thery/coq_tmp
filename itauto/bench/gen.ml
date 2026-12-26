(* The open benchmark set of mitauto: writes Goals.v (the statements, Stdlib
   only), Mitauto.v (each goal by mitauto), Itauto.v (each goal by itauto) and
   Dump.v (the tables read by mitauto, for runs of the bare solver).
   Run with: ocaml gen.ml   (fixed seeds: the output is always the same) *)

let buf = Buffer.create 100000
let pr fmt = Printf.bprintf buf fmt

(* Formulas *)
type f = A of string | Not of f | And of f list | Or of f list | Imp of f * f
       | Tru | Fls | Raw of string

let rec show = function
  | A s | Raw s -> s
  | Tru -> "True" | Fls -> "False"
  | Not a -> "~ " ^ atom a
  | And [] -> "True" | And [a] -> show a
  | And l -> String.concat " /\\ " (List.map atom l)
  | Or [] -> "False" | Or [a] -> show a
  | Or l -> String.concat " \\/ " (List.map atom l)
  | Imp (a, b) -> atom a ^ " -> " ^ show b
and atom f = match f with
  | A _ | Tru | Fls -> show f
  | _ -> "(" ^ show f ^ ")"

let iff a b = And [Imp (a, b); Imp (b, a)]
let imps hs c = List.fold_right (fun h c -> Imp (h, c)) hs c
let range a b = List.init (max 0 (b - a + 1)) (fun i -> a + i)

(* A goal: name, family, binders, statement, theory tactic ("" if none) *)
type goal = { name : string; fam : string; binders : string; stmt : string; theory : string }
let goals = ref []
let add name fam binders stmt theory =
  goals := { name; fam; binders; stmt; theory } :: !goals

(* ---- PH: pigeon_hole P false b n of itauto's benchmark, after cbn
   (pigeons 0..b, holes 0..n): the same formula, same order. *)
let p i k = A (Printf.sprintf "P %d %d" i k)
let ph b n =
  let rec pih b = And [Or (List.map (p b) (List.rev (range 0 n)));
                       if b = 0 then Tru else pih (b - 1)] in
  let rec f2 k i =
    let js = List.filter (fun j -> i < j) (List.rev (range 0 b)) in
    And [(match js with [] -> Tru
          | _ -> And (List.map (fun j -> Imp (p i k, Imp (p j k, Fls))) js));
         if i = 0 then Tru else f2 k (i - 1)] in
  let amo = And (List.map (fun k -> f2 k b) (List.rev (range 0 n))) in
  Imp (And [pih b; amo], Fls)
let () = List.iter (fun b ->
  add (Printf.sprintf "ph%d" b) "ph" "(P : nat -> nat -> Prop)" (show (ph b (b - 1))) "")
  [1; 2; 3; 4; 5]

(* ---- ksat: random k-clauses on n variables (k distinct variables,
   random signs), added until there is no model (checked on all 2^n
   assignments): unsatisfiable, at the threshold for this seed.  Random
   unsatisfiable k-SAT needs many clauses for k >= 6 (k = 6, n = 9: 411
   clauses, 43 s for mitauto; k = 7, n = 9: 872 clauses, out of memory at
   4 GB), hence k <= 5 here and the full family for k = 5..7 (full8: 47 s). *)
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
let lit (v, s) = let a = A (Printf.sprintf "p %d" v) in if s then a else Not a
let () = List.iter (fun (k, n, seed) ->
  let cls = ksat k n seed in
  add (Printf.sprintf "sat%d_%d_%d" k n seed) "ksat" "(p : nat -> Prop)"
    (show (imps (List.map (fun c -> Or (List.map lit c)) cls) Fls)) "")
  [3, 12, 1; 3, 16, 1; 3, 20, 1; 4, 8, 1; 4, 10, 1; 5, 7, 1; 5, 7, 3]

(* ---- full k: the 2^k clauses on k variables (all the sign patterns, in
   binary order): unsatisfiable, every clause needed. *)
let () = List.iter (fun k ->
  let cls = List.init (1 lsl k) (fun m -> List.init k (fun v -> (v, (m lsr v) land 1 = 1))) in
  add (Printf.sprintf "full%d" k) "full" "(p : nat -> Prop)"
    (show (imps (List.map (fun c -> Or (List.map lit c)) cls) Fls)) "")
  [5; 6; 7]

(* ---- ladder n d: X(0,1) \/ .. \/ X(0,n); X(l,i) -> X(l+1,1) \/ .. \/
   X(l+1,n); X(d,i) -> G; goal G.  Clauses of n+1 literals; n^d
   branches. *)
let x l i = A (Printf.sprintf "x %d %d" l i)
let ladder n d =
  let row l = Or (List.map (x l) (range 1 n)) in
  let steps = List.concat_map (fun l -> List.map (fun i -> Imp (x l i, row (l + 1))) (range 1 n))
      (range 0 (d - 1)) in
  let ends = List.map (fun i -> Imp (x d i, A "G")) (range 1 n) in
  imps ((row 0 :: steps) @ ends) (A "G")
let () = List.iter (fun (n, d) ->
  add (Printf.sprintf "ladder%d_%d" n d) "ladder" "(x : nat -> nat -> Prop) (G : Prop)"
    (show (ladder n d)) "")
  [4, 2; 6, 2; 8, 2; 4, 3; 5, 3]

(* ---- intuitionistic goals that need the rule for implications. *)
let q i = A (Printf.sprintf "q %d" i)
(* de Bruijn's formula (ILTP SYJ201+1) on 2n+1 atoms. *)
let debruijn n =
  let m = 2 * n + 1 in
  let all = And (List.map q (range 1 m)) in
  let nxt i = if i = m then 1 else i + 1 in
  Imp (And (List.map (fun i -> Imp (iff (q i) (q (nxt i)), all)) (range 1 m)), all)
(* Equivalences (ILTP SYJ206+1): (..((q1 <-> q2) <-> q3)..<-> qn) <->
   (qn <-> (..<-> (q2 <-> q1))). *)
let equiv n =
  let l = List.fold_left (fun a i -> iff a (q i)) (q 1) (range 2 n) in
  let r = List.fold_left (fun a i -> iff (q i) a) (q 1) (range 2 n) in
  iff l r
(* ~~ (q1 \/ ~ q1) /\ .. /\ (qn \/ ~ qn). *)
let dneg n = Not (Not (And (List.map (fun i -> Or [q i; Not (q i)]) (range 1 n))))
let () =
  List.iter (fun n -> add (Printf.sprintf "debruijn%d" n) "int" "(q : nat -> Prop)" (show (debruijn n)) "") [1; 2; 3];
  List.iter (fun n -> add (Printf.sprintf "equiv%d" n) "int" "(q : nat -> Prop)" (show (equiv n)) "") [2; 3; 4];
  List.iter (fun n -> add (Printf.sprintf "dneg%d" n) "int" "(q : nat -> Prop)" (show (dneg n)) "") [2; 4; 6]

(* ---- theory leaves: booleans (read with their facts, bool.elpi) and lia. *)
let bs n = String.concat " " (List.map (Printf.sprintf "b%d") (range 1 n))
let morgan n =
  Printf.sprintf "negb (%s) = %s"
    (String.concat " && " (List.map (Printf.sprintf "b%d") (range 1 n)))
    (String.concat " || " (List.map (Printf.sprintf "negb b%d") (range 1 n)))
let cases n =
  Printf.sprintf "%s -> 0 <= x <= %d"
    (show (Or (List.map (fun i -> Raw (Printf.sprintf "x = %d" i)) (range 0 n)))) n
let () =
  List.iter (fun n -> add (Printf.sprintf "morgan%d" n) "bool" (Printf.sprintf "(%s : bool)" (bs n)) (morgan n) "") [2; 4; 8];
  add "orb_true" "bool" "(b : bool)" "orb b true = true" "";
  add "andb_diag" "bool" "(b : bool)" "andb b b = b" "";
  add "neg_involutive" "bool" "(b : bool)" "negb (negb b) = b" "";
  add "test_orb" "bool" "(a b : bool)" "(if a || b then negb (negb b && negb a) else negb a && negb b) = true" "";
  add "impl" "int" "(A B C D : Prop)" "((A -> C) -> B) -> (A -> D) -> (D -> C) -> B" "";
  List.iter (fun n -> add (Printf.sprintf "cases%d" n) "lia" "(x : Z)" (cases n) "lia") [2; 4; 6];
  add "l1" "lia" "(x : Z)" "x >= 0 -> x <= 0 -> x <> 0 -> False" "lia";
  add "comb3" "lia" "(p : Prop) (x : Z)" "x >= 0 -> x <= 0 -> (x = 0 -> p) -> p" "lia"

let goals = List.rev !goals
let write file =
  let oc = open_out file in Buffer.output_buffer oc buf; close_out oc; Buffer.clear buf
let header = "(* Generated by gen.ml: do not edit. *)\n"

let () =
  pr "%sFrom Stdlib Require Import ZArith Bool.\n\n" header;
  List.iter (fun g -> pr "(* family %s *)\nDefinition %s := forall %s, %s.\n\n" g.fam g.name g.binders
    (if g.theory = "lia" then "(" ^ g.stmt ^ ")%Z" else g.stmt)) goals;
  write "Goals.v";
  (* one file per goal and tool, after an untimed warm-up goal (the first
     run of a solver in a file pays a one-time cost) *)
  let files dir hd tac =
    (try Sys.mkdir dir 0o755 with Sys_error _ -> ());
    List.iter (fun g ->
      pr "%s%s" header hd;
      pr "Goal forall A B : Prop, A -> (A -> B) -> B.\nProof. intros. %s. Qed.\n\n" (tac "");
      pr "Goal %s.\nProof. idtac \"== %s %s\". unfold %s; intros. Time %s. Time Qed.\n"
        g.name g.fam g.name g.name (tac g.theory);
      write (Filename.concat dir (g.name ^ ".v"))) goals in
  files "mitauto"
    "From mathcomp Require Import boot.\nFrom Stdlib Require Import ZArith Lia.\nFrom ItautoMC Require Import Tactic.\nRequire Import Goals.\n\n"
    (fun t -> if t = "" then "mitauto" else "mitauto " ^ t);
  files "itauto"
    "From Stdlib Require Import ZArith Lia.\nFrom Cdcl Require Import Itauto.\nRequire Import Goals.\n\n"
    (fun t -> if t = "" then "itauto idtac" else "itauto " ^ t);
  pr "%sFrom elpi Require Import elpi.\nFrom mathcomp Require Import boot.\nFrom ItautoMC Require Import Form Lit Tactic.\nRequire Import Goals.\n\n" header;
  List.iter (fun g ->
    pr "Goal %s.\nProof. unfold %s; intros. elpi mitauto read.\nmatch goal with |- itp_goal _ _ ?t ?n _ => let t := eval vm_compute in t in let n := eval vm_compute in n in idtac \"(* %s %s *) Definition t_%s := \" t \". Definition g_%s := \" n \".\" end.\nAbort.\n" g.name g.name g.fam g.name g.name g.name) goals;
  write "Dump.v";
  (* the list of the goals, for the scripts *)
  List.iter (fun g -> pr "%s %s\n" g.fam g.name) goals;
  write "goals.txt"

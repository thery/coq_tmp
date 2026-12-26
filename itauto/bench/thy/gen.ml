(* The theory set of mitauto: goals whose leaves need a theory (lia or
   congruence), from the itauto paper, itauto's test-suite (arith.v) and
   families of our own.  Writes Goals.v (the statements, Stdlib only),
   goals.txt (family, name, theory tactic) and one file per goal and tool
   in mitauto/ and itauto/.  Run with: ocaml gen.ml *)

let goals = ref []
let add fam name tac stmt = goals := (fam, name, tac, stmt) :: !goals
let range a b = List.init (max 0 (b - a + 1)) (fun i -> a + i)
let sep s f l = String.concat s (List.map f l)

(* ---- the paper (Examples 1 and 2, Example 2 with lia too) *)
let () =
  add "paper" "ex1" "lia" "forall (p : Prop) (x : Z), x = 0 -> (x >= 0 -> p) -> p";
  add "paper" "ex2" "congruence"
    "forall (A : Type) (p : Prop) (a b c : A), a = b -> b = c -> (a = c -> p) -> p";
  add "paper" "ex3" "congruence"
    "forall (A : Type) (x y t : A) (p q : Prop), x = y -> p \\/ q -> (p -> y = t) -> (q -> y = t) -> x = t";
  add "paper" "ex3z" "lia"
    "forall (x y t : Z) (p q : Prop), x = y -> p \\/ q -> (p -> y = t) -> (q -> y = t) -> x = t"

(* ---- itauto's test-suite, arith.v (the goals stated without itauto's
   own classes; the axioms of the frame goal become binders) *)
let () =
  add "suite" "l1" "lia" "forall (x : Z), x >= 0 -> x <= 0 -> x <> 0 -> False";
  add "suite" "cc" "congruence"
    "forall (A : Type) (a b c : A) (d e : Z), d >= e -> a = b -> b = c -> a = c";
  add "suite" "comb2" "lia" "forall (p : Prop) (x : Z), p -> (p -> x = 0) -> x = 0";
  add "suite" "comb3" "lia" "forall (p : Prop) (x : Z), x >= 0 -> x <= 0 -> (x = 0 -> p) -> p";
  add "suite" "comp_congr" "congruence"
    "forall (T : Type) (a b c : T) (p : Prop), a = b -> b = c -> (a = c -> p) -> p";
  add "suite" "discr" "congruence"
    "forall (A : Type) (a : A), a :: nil = nil -> a :: nil = a :: nil -> False";
  add "suite" "xy" "lia"
    "forall x y : Z, (x = 0 -> y = 0) -> (x = 1 -> y = 0) -> (~ (x = 0 \\/ x = 1) -> y = 0) -> y = 0";
  add "suite" "frame" "lia" "forall (word stmt : Type) (stackalloc_size : stmt -> Z) (bytes_per_word : Z)
  (list_union : list Z -> list Z -> list Z) (modVars_as_list : stmt -> list Z)
  (rem_framewords : Z) (program_base : word) (pos : Z) (pos0 : Z) (body: stmt)
  (unused_scratch old_argvals old_retvals : list word) (old_ra : word)
  (old_modvarvals ToSplit old_scratch : list word) (argnames retnames: list Z),
  0 <= rem_framewords ->
  rem_framewords + (stackalloc_size body / bytes_per_word +
   Z.of_nat (length argnames + length retnames + 1 +
     length (list_union (modVars_as_list body) argnames))) <=
  Z.of_nat (length ((((((ToSplit ++ old_scratch) ++ old_modvarvals) ++ old_ra :: nil) ++ old_retvals) ++ old_argvals) ++
       unused_scratch)) ->
  bytes_per_word = 4 \\/ bytes_per_word = 8 ->
  0 <= stackalloc_size body / bytes_per_word ->
  length (((((ToSplit ++ old_scratch) ++ old_modvarvals) ++ old_ra :: nil) ++ old_retvals) ++ old_argvals) =
  (length ((((((ToSplit ++ old_scratch) ++ old_modvarvals) ++ old_ra :: nil) ++ old_retvals) ++ old_argvals) ++
      unused_scratch) - Z.to_nat rem_framewords)%nat ->
  length unused_scratch = Z.to_nat rem_framewords ->
  length ((((ToSplit ++ old_scratch) ++ old_modvarvals) ++ old_ra :: nil) ++ old_retvals) =
  (length (((((ToSplit ++ old_scratch) ++ old_modvarvals) ++ old_ra :: nil) ++ old_retvals) ++ old_argvals) -
   length argnames)%nat ->
  length old_argvals = length argnames ->
  length (((ToSplit ++ old_scratch) ++ old_modvarvals) ++ old_ra :: nil) =
  (length ((((ToSplit ++ old_scratch) ++ old_modvarvals) ++ old_ra :: nil) ++ old_retvals) -
   length retnames)%nat ->
  length old_retvals = length retnames ->
  length ((ToSplit ++ old_scratch) ++ old_modvarvals) =
  (length (((ToSplit ++ old_scratch) ++ old_modvarvals) ++ old_ra :: nil) - 1)%nat ->
  length (old_ra :: nil) = 1%nat ->
  length (ToSplit ++ old_scratch) =
  (length ((ToSplit ++ old_scratch) ++ old_modvarvals) -
   length (list_union (modVars_as_list body) argnames))%nat ->
  length old_modvarvals = length (list_union (modVars_as_list body) argnames) ->
  length ToSplit =
  (length (ToSplit ++ old_scratch) - Z.to_nat (stackalloc_size body / bytes_per_word))%nat ->
  length old_scratch = Z.to_nat (stackalloc_size body / bytes_per_word) ->
  length old_scratch = Z.to_nat (stackalloc_size body / bytes_per_word) /\\
  length old_modvarvals = length (list_union (modVars_as_list body) argnames) /\\
  length old_retvals = length retnames /\\
  length old_argvals = length argnames /\\
  length unused_scratch = Z.to_nat rem_framewords"

(* ---- cases: x is one of 0..n (as bench/Goals.v) *)
let () = List.iter (fun n ->
  add "cases" (Printf.sprintf "cases%d" n) "lia"
    (Printf.sprintf "forall x : Z, %s -> 0 <= x <= %d"
       (sep " \\/ " (fun i -> Printf.sprintf "x = %d" i) (range 0 n)) n)) [2; 4; 6]

(* ---- orN: Example 2 of the paper with n cases *)
let () = List.iter (fun n ->
  let ps = List.map (Printf.sprintf "p%d") (range 1 n) in
  add "or" (Printf.sprintf "or%d" n) "lia"
    (Printf.sprintf "forall (x y t : Z) (%s : Prop), x = y -> %s -> %s -> x = t"
       (String.concat " " ps) (String.concat " \\/ " ps)
       (sep " -> " (fun p -> Printf.sprintf "(%s -> y = t)" p) ps))) [2; 4; 8]

(* ---- splitK: k propositional case splits that the theory does not need *)
let () = List.iter (fun k ->
  let pq = List.map (fun i -> Printf.sprintf "p%d q%d" i i) (range 1 k) in
  add "split" (Printf.sprintf "split%d" k) "lia"
    (Printf.sprintf "forall (x : Z) (r %s : Prop), x = 0 -> %s -> (x >= 0 -> r) -> r"
       (String.concat " " pq)
       (sep " -> " (fun i -> Printf.sprintf "(p%d \\/ q%d)" i i) (range 1 k)))) [2; 4; 6];
  List.iter (fun k ->
  let pq = List.map (fun i -> Printf.sprintf "p%d q%d" i i) (range 1 k) in
  add "split" (Printf.sprintf "csplit%d" k) "congruence"
    (Printf.sprintf "forall (A : Type) (a b c : A) (r %s : Prop), a = b -> %s -> b = c -> (a = c -> r) -> r"
       (String.concat " " pq)
       (sep " -> " (fun i -> Printf.sprintf "(p%d \\/ q%d)" i i) (range 1 k)))) [2; 4]

(* ---- small arithmetic case analyses *)
let () =
  add "arith" "total" "lia" "forall (x y : Z) (p : Prop), (x <= y -> p) -> (y <= x -> p) -> p";
  add "arith" "abs" "lia" "forall x y : Z, (0 <= x -> y = x) -> (x < 0 -> y = - x) -> 0 <= y";
  add "arith" "max" "lia"
    "forall x y z : Z, (x <= y -> z = y) -> (y < x -> z = x) -> x <= z /\\ y <= z";
  add "arith" "sign" "lia"
    "forall (x : Z) (n z p : Prop), (x < 0 -> n) -> (x = 0 -> z) -> (0 < x -> p) -> n \\/ z \\/ p";
  add "arith" "interval" "lia"
    "forall (x : Z) (a b c : Prop), (x <= 2 -> a) -> (3 <= x <= 5 -> b) -> (6 <= x -> c) -> (a -> c) -> (b -> c) -> c"

(* ---- no: lia and congruence together (itauto's test-suite,
   no_test_lia.v, there by smt), and two of our own with a propositional
   structure; the theory tactic "smt" is mitauto_smt for mitauto, smt for itauto *)
let () =
  add "no" "no_list" "smt" "forall x : Z, (1 + x :: nil) = (x + 1 :: nil)";
  add "no" "no_pred" "smt" "forall (P : nat -> Prop) (x : nat), P (1 + x)%nat -> P (x + 1)%nat";
  add "no" "no_comm" "smt" "forall x : nat, (1 + x = x + 1)%nat";
  add "no" "no_sub" "smt"
    "forall (x y : nat) (P : nat -> Prop), (x :: nil) = ((y + 1)%nat :: nil) -> P (x - y)%nat -> P 1%nat";
  add "no" "no_f1" "smt" "forall (f : nat -> nat) (m n : nat), f (m + n)%nat = f (n + m)%nat";
  add "no" "no_f2" "smt" "forall (f : nat -> nat) (m n : nat), (2 * f (m + n) = f (n + m) * 2)%nat";
  add "no" "no_f3" "smt" "forall (f : nat -> nat) (m n : nat), n = m -> (2 * f n = f m * 2)%nat";
  add "no" "no_f4" "smt" "forall (f : nat -> nat) (m n : nat), (2 * f (m + n) = f (m + n) + f (n + m))%nat";
  add "no" "no_hg" "smt"
    "forall (h g : Z -> Z) (a d x y : Z), g x = g y -> 0 < d -> a < h (g y) -> a < h (g x) + d";
  add "no" "no_chain" "smt"
    "forall (f : Z -> Z) (x0 x1 x2 x3 x4 : Z), f (x0 + 0) = 0 -> f (x1 + f x0) = 0 -> f (x2 + f x1) = 0 -> f (x3 + f x2) = 0 -> f (x4 + f x3) = 0 -> f x4 = 0";
  add "no" "no_or" "smt"
    "forall (f : Z -> Z) (x y : Z) (p q : Prop), (p -> x = y + 1) -> (q -> x = 1 + y) -> p \\/ q -> f x = f (y + 1)";
  add "no" "no_case" "smt"
    "forall (f : Z -> Z) (x : Z), (x = 0 \\/ x = 1) -> f (x * x) = f x"

(* ---- dec: excluded middle on arithmetic atoms (proved only when the
   atoms are decidable: PRE with DecZ for mitauto, ZArithDec for itauto) *)
let () =
  add "dec" "em_le" "lia" "forall (p : Prop) (x y : Z), (x <= y -> p) -> (~ x <= y -> p) -> p";
  add "dec" "em_eq" "lia" "forall (p : Prop) (x y : Z), (x = y -> p) -> (x <> y -> p) -> p";
  add "dec" "em_nat" "lia" "forall (p : Prop) (x y : nat), (x = y -> p) -> (x <> y -> p) -> p";
  add "dec" "em_two" "lia"
    "forall (p : Prop) (x y : Z), (x <= y -> y <= x -> p) -> (~ x <= y -> p) -> (~ y <= x -> p) -> p";
  add "dec" "em_mixed" "lia"
    "forall (p q : Prop) (x y : Z), (x < y -> p) -> (x = y -> q) -> (~ x <= y -> p) -> (p -> q) -> q"

let goals = List.rev !goals

let write file s = let oc = open_out file in output_string oc s; close_out oc

let () =
  write "Goals.v" ("(* Generated by gen.ml: do not edit. *)\nFrom Stdlib Require Import ZArith Lia.\nOpen Scope list_scope.\nOpen Scope Z_scope.\n\n"
    ^ String.concat "" (List.map (fun (f, n, _, s) ->
        Printf.sprintf "(* family %s *)\nDefinition %s := %s.\n\n" f n s) goals));
  write "goals.txt" (String.concat "" (List.map (fun (f, n, t, _) ->
        Printf.sprintf "%s %s %s\n" f n t) goals));
  (try Unix.mkdir "mitauto" 0o755 with _ -> ()); (try Unix.mkdir "itauto" 0o755 with _ -> ());
  List.iter (fun (f, n, t, _) ->
    let body tool =
      let call = if t = "smt" then (if tool = "mitauto" then "mitauto_smt" else "smt") else tool ^ " " ^ t in
      Printf.sprintf "Goal %s.\nProof. idtac \"== %s %s\". unfold %s; intros. Time %s. Time Qed.\n" n f n n call in
    write (Printf.sprintf "mitauto/%s.v" n)
      ("(* Generated by gen.ml: do not edit. *)\nFrom mathcomp Require Import boot.\nFrom Stdlib Require Import ZArith Lia.\nFrom ItautoMC Require Import Tactic No.\nRequire Import Goals Pre.\nSet Mitauto Trace.\n\nGoal forall (x : Z) (p : Prop), x = 0 -> (x >= 0 -> p) -> p.\nProof. intros. mitauto lia. Qed.\n\n" ^ body "mitauto");
    write (Printf.sprintf "itauto/%s.v" n)
      ("(* Generated by gen.ml: do not edit. *)\nFrom Stdlib Require Import ZArith Lia.\nFrom Cdcl Require Import Itauto NOlia.\nRequire Import Goals Pre.\n\nGoal forall (x : Z) (p : Prop), x = 0 -> (x >= 0 -> p) -> p.\nProof. intros. itauto lia. Qed.\n\n" ^ body "itauto")) goals

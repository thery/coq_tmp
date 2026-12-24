(* Reference results of the examples of intro.ml (in order). Built and run
   by tools/ocaml-intro.sh, with the code of intro.ml in front: in atp.ml
   its names (simplify, default_parser, string_of_exp) are reused by later
   files. Expressions are shown as the OCaml toplevel prints them. *)
let rec show e = match e with
    Var s -> "Var \"" ^ s ^ "\""
  | Const n -> "Const " ^ string_of_int n
  | Add(a,b) -> "Add (" ^ show a ^ ", " ^ show b ^ ")"
  | Mul(a,b) -> "Mul (" ^ show a ^ ", " ^ show b ^ ")";;
let ps name s = Printf.printf "%s | %s\n%!" name s;;
let pl name l = ps name ("[" ^ String.concat "; " (List.map (fun s -> "\"" ^ s ^ "\"") l) ^ "]");;
ps "value" (show (Add(Mul(Const 2,Var "x"),Var "y")));;
let e = Add(Mul(Add(Mul(Const(0),Var "x"),Const(1)),Const(3)), Const(12));;
ps "simplify e" (show (simplify e));;
pl "lex 1" (lex(explode "2*((var_1 + x') + 11)"));;
pl "lex 2" (lex(explode "if (*p1-- == *p2++) then f() else g()"));;
ps "parse x + 1" (show (default_parser "x + 1"));;
ps "parse big" (show (default_parser "(x1 + x2 + x3) * (1 + 2 + 3 * x + y)"));;
ps "string_of_exp1" (string_of_exp1 (default_parser "x + 3 * y"));;
List.iter (fun s -> ps ("print " ^ String.map (fun c -> if c = '\n' then ' ' else c) s) ("<<" ^ string_of_exp 0 (default_parser s) ^ ">>"))
  ["x + 3 * y"; "(x + 3) * y"; "1 + 2 + 3"; "((1 + 2) + 3) + 4";
   "(x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10) *\n  (y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 + y9 + y10)"];;
List.iter (fun s -> ps ("simplify " ^ s) (show (simplify (default_parser s))))
  ["(0 * x + 1) * 3 + 12"; "x + 0"; "0 + x"; "x * 0"; "0 * x"; "1 * x"; "x * 1";
   "2 * 3 + 4"; "(x + 0) * (1 * y) + z * (2 + 3 * 0)"];;

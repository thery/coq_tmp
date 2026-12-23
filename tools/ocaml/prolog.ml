(* Reference results of the prolog.ml examples. *)
open Atp;;
Format.set_margin 100000;;
let p32 = parse "(forall x. P(x) /\\ (G(x) \\/ H(x)) ==> Q(x)) /\\ (forall x. Q(x) /\\ H(x) ==> J(x)) /\\ (forall x. R(x) ==> H(x)) ==> (forall x. P(x) /\\ R(x) ==> J(x))";;
let show name l = print_string (name ^ " | "); List.iter (fun f -> print_fol_formula f; print_string " ") l; print_newline ();;
let () = print_endline ("hornprove p32 | depth " ^ string_of_int (snd (hornprove p32)));;
let () = print_endline ("hornprove nonhorn | " ^ (try string_of_int (snd (hornprove (parse "(p \\/ q) /\\ (~p \\/ q) /\\ (p \\/ ~q) ==> ~(~q \\/ ~q)"))) with Failure s -> s));;
let lerules = ["0 <= X"; "S(X) <= S(Y) :- X <= Y"];;
let () = print_endline ("simpleprolog le1 | " ^ (try ignore (simpleprolog lerules "S(S(0)) <= S(S(S(0)))"); "ok" with Failure s -> s));;
let () = print_endline ("simpleprolog le2 | " ^ (try ignore (simpleprolog lerules "S(S(0)) <= S(0)"); "ok" with Failure s -> s));;
let () = let env = simpleprolog lerules "S(S(0)) <= X" in print_string "apply env X | "; print_fol_formula (Atom(R("=",[Var "X"; apply env "X"]))); print_newline ();;
show "prolog le" (prolog lerules "S(S(0)) <= X");;
let appendrules = ["append(nil,L,L)"; "append(H::T,L,H::A) :- append(T,L,A)"];;
show "append1" (prolog appendrules "append(1::2::nil,3::4::nil,Z)");;
show "append2" (prolog appendrules "append(1::2::nil,Y,1::2::3::4::nil)");;
show "append3" (prolog appendrules "append(X,3::4::nil,1::2::3::4::nil)");;
show "append4" (prolog appendrules "append(X,Y,1::2::3::4::nil)");;
let sortrules =
 ["sort(X,Y) :- perm(X,Y),sorted(Y)"; "sorted(nil)"; "sorted(X::nil)";
  "sorted(X::Y::Z) :- X <= Y, sorted(Y::Z)"; "perm(nil,nil)";
  "perm(X::Y,U::V) :- delete(U,X::Y,Z), perm(Z,V)"; "delete(X,X::Y,Y)";
  "delete(X,Y::Z,Y::W) :- delete(X,Z,W)"; "0 <= X"; "S(X) <= S(Y) :- X <= Y"];;
show "sort" (prolog sortrules "sort(S(S(S(S(0))))::S(0)::0::S(S(0))::S(0)::nil,X)");;

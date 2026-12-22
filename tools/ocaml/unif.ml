(* Reference results of the unif.ml examples. *)
open Atp;;
Format.set_margin 100000;;
let show l = List.iter (fun (s,t) -> printert s; print_string " = "; printert t; print_string "; ") l; print_newline ();;
show (unify_and_apply [parset "f(x,g(y))", parset "f(f(z),w)"]);;
show (unify_and_apply [parset "f(x,y)", parset "f(y,x)"]);;
show (unify_and_apply [parset "x_0", parset "f(x_1,x_1)"; parset "x_1", parset "f(x_2,x_2)"; parset "x_2", parset "f(x_3,x_3)"]);;
(try show (unify_and_apply [parset "f(x,g(y))", parset "f(y,x)"]) with Failure s -> print_endline s);;

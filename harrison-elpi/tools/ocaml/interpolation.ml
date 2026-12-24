(* Reference results of the interpolation.ml examples (in order). *)
open Atp;;
Format.set_margin 100000;;
let pf s fm = print_string (s ^ " | "); print_fol_formula fm; print_string "\n"; Format.print_flush ();;
let pb s b = print_string (s ^ " | " ^ (if b then "true" else "false") ^ "\n");;
let pm s fm = print_string (s ^ " | "); List.iter (fun n -> print_int n; print_string " ") (meson fm); print_string "\n";;
pf "pinterpolate" (pinterpolate (parse "p /\\ q /\\ (p ==> r)") (parse "~r \\/ s ==> ~(q /\\ t) /\\ (q ==> ~r)"));;
let p = prenex (parse "(forall x. R(x,f(x))) /\\ (forall x y. S(x,y) <=> R(x,y) \\/ R(y,x))")
and q = prenex (parse "(forall x y z. S(x,y) /\\ S(y,z) ==> T(x,z)) /\\ ~T(0,0)");;
pf "p" p;; pf "q" q;;
let c = urinterpolate p q;;
pf "urinterpolate" c;;
pm "meson p ==> c" (Imp(p,c));; pm "meson q ==> ~c" (Imp(q,Not c));;
let c = uinterpolate p q;;
pf "uinterpolate" c;;
pm "meson p ==> c" (Imp(p,c));; pm "meson q ==> ~c" (Imp(q,Not c));;
let p = parse "(forall x. exists y. R(x,y)) /\\ (forall x y. S(v,x,y) <=> R(x,y) \\/ R(y,x))"
and q = parse "(forall x y z. S(v,x,y) /\\ S(v,y,z) ==> T(x,z)) /\\ (exists u. ~T(u,u))";;
let c = interpolate p q;;
pf "interpolate 1" c;;
pm "meson p ==> c" (Imp(p,c));; pm "meson q ==> ~c" (Imp(q,Not c));;
let p = parse "(p ==> q /\\ r)" and q = parse "~((q ==> p) ==> s ==> (p <=> q))";;
let c = interpolate p q;;
pf "interpolate 2" c;;
pb "tautology p /\\ q ==> false" (tautology(Imp(And(p,q),False)));;
pb "tautology p ==> c" (tautology(Imp(p,c)));; pb "tautology q ==> ~c" (tautology(Imp(q,Not c)));;
let p = parse "(forall x. exists y. R(x,y)) /\\ (forall x y. S(x,y) <=> R(x,y) \\/ R(y,x))"
and q = parse "(forall x y z. S(x,y) /\\ S(y,z) ==> T(x,z)) /\\ ~T(u,u)";;
pm "meson p /\\ q ==> false" (Imp(And(p,q),False));;
let c = interpolate p q;;
pf "interpolate 3" c;;
pm "meson p ==> c" (Imp(p,c));; pm "meson q ==> ~c" (Imp(q,Not c));;
let p = parse "(forall x. exists y. R(x,y)) /\\ (forall x y. S(x,y) <=> R(x,y) \\/ R(y,x)) /\\ (forall v. R(u,v) ==> Q(v,u))"
and q = parse "(forall x y z. S(x,y) /\\ S(y,z) ==> T(x,z)) /\\ ~T(u,u)";;
pm "meson p /\\ q ==> false" (Imp(And(p,q),False));;
let c = interpolate p q;;
pf "interpolate 4" c;;
pm "meson p ==> c" (Imp(p,c));; pm "meson q ==> ~c" (Imp(q,Not c));;
let test_interp fm =
  let p = generalize(skolemize fm)
  and q = generalize(skolemize(Not fm)) in
  let c = interpolate p q in
  pf "  p" p; pf "  q" q;
  pm "  meson p /\\ q ==> false" (Imp(And(p,q),False)); pm "  meson p ==> c" (Imp(p,c)); pm "  meson q ==> ~c" (Imp(q,Not c)); c;;
pf "test_interp 1" (test_interp (parse "forall x. P(x) ==> exists y. forall z. P(z) ==> Q(y)"));;
pf "test_interp 2" (test_interp (parse "forall y. exists y. forall z. exists a. P(a,x,y,z) ==> P(x,y,z,a)"));;
let p = parse "forall x. L(x,b)"
and q = parse "(forall y. L(b,y) ==> m = y) /\\ ~(m = b)";;
let c = einterpolate p q;;
pf "einterpolate" c;;
pm "meson p ==> c" (Imp(p,c));; pm "meson q ==> ~c" (Imp(q,Not c));;
let p = parse "(forall x. A(x) /\\ C(x) ==> B(x)) /\\ (forall x. D(x) \\/ ~D(x) ==> C(x))"
and q = parse "~(forall x. E(x) ==> A(x) ==> B(x))";;
let c = interpolate p q;;
pf "interpolate 5" c;;
pm "meson p ==> c" (Imp(p,c));; pm "meson q ==> ~c" (Imp(q,Not c));;

(* Reference results of the combining.ml examples (in order), with times. *)
open Atp;;
Format.set_margin 100000;;
let pf s fm = print_string (s ^ " | "); print_fol_formula fm; print_string "\n"; Format.print_flush ();;
let pb s b = print_string (s ^ " | " ^ (if b then "true" else "false") ^ "\n"); flush stdout;;
let timed s f x = let t = Sys.time () in let r = f x in pb s r; Printf.printf "  time %.4f\n%!" (Sys.time () -. t);;
pf "integer_qelim 1" ((integer_qelim ** generalize) (parse "(u + 1 = v /\\ v_1 + 1 = u - 1 /\\ v_2 - 1 = v + 1 /\\ v_3 = v - 1) ==> u = v_3 /\\ ~(v_1 = v_2)"));;
pb "ccvalid 1" (ccvalid (parse "(v_2 = f(v_3) /\\ v_1 = f(u)) ==> ~(u = v_3 /\\ ~(v_1 = v_2))"));;
(* The naive version (all arrangements), as defined first in combining.ml. *)
let nelop_refute_naive vars ldseps = forall (trydps ldseps ** arrangement) (allpartitions vars);;
let nelop1_naive langs fms0 =
  let fms = homogenize langs fms0 in
  let seps = langpartition langs fms in
  let fvlist = map (unions ** map fv) seps in
  let vars = filter (fun x -> length (filter (mem x) fvlist) >= 2) (unions fvlist) in
  nelop_refute_naive vars (zip langs seps);;
let nelop_naive langs fm = forall (nelop1_naive langs) (simpdnf(simplify(Not fm)));;
timed "nelop naive 1" (nelop_naive (add_default [int_lang])) (parse "f(v - 1) - 1 = v + 1 /\\ f(u) + 1 = u - 1 /\\ u + 1 = v ==> false");;
let bell n = length(allpartitions (1--n)) in print_string "bell | "; List.iter (fun n -> print_int n; print_string " ") (map bell (1--10)); print_newline ();;
let ex = [
 "nelop 1", int_lang, "y <= x /\\ y >= x + z /\\ z >= 0 ==> f(f(x) - f(y)) = f(z)";
 "nelop 2", int_lang, "x = y /\\ y >= z /\\ z >= x ==> f(z) = f(x)";
 "nelop 3", int_lang, "a <= b /\\ b <= f(a) /\\ f(a) <= 1 ==> a + b <= 1 \\/ b + f(b) <= 1 \\/ f(f(b)) <= f(a)"];;
List.iter (fun (n, l, s) -> timed n (nelop (add_default [l])) (parse s)) ex;;
List.iteri (fun i f -> pf ("real_qelim " ^ string_of_int (i+1)) f) (map (real_qelim ** generalize)
  [parse "x * y = 0 /\\ z = 0 ==> x = z \\/ y = z"; parse "x * y = 0 /\\ z = 0 ==> x = z"; parse "x * y = 0 /\\ z = 0 ==> y = z"]);;
List.iteri (fun i f -> pf ("integer_qelim " ^ string_of_int (i+2)) f) (map (integer_qelim ** generalize)
  [parse "0 <= x /\\ x < 2 /\\ y = 0 /\\ z = 1 ==> x = y \\/ x = z"; parse "0 <= x /\\ x < 2 /\\ y = 0 /\\ z = 1 ==> x = y"; parse "0 <= x /\\ x < 2 /\\ y = 0 /\\ z = 1 ==> x = z"]);;
let ex = [
 "nelop 4", int_lang, "f(v - 1) - 1 = v + 1 /\\ f(u) + 1 = u - 1 /\\ u + 1 = v ==> false";
 "nelop 5", int_lang, "f(v) = v /\\ f(u) = u - 1 /\\ u = v ==> false";
 "nelop 6", int_lang, "z = f(x - y) /\\ x = z + y /\\ ~(-(y) = -(x - f(f(z)))) ==> false";
 "nelop 7", int_lang, "a + 2 = b ==> f(read(update(A,a,3),b-2)) = f(b - a + 1)";
 "nelop 8", int_lang, "(x = y /\\ z = 1 ==> f(f((x+z))) = f(f((1+y))))";
 "nelop 9", int_lang, "hd(x) = hd(y) /\\ tl(x) = tl(y) /\\ ~(x = nil) /\\ ~(y = nil) ==> f(x) = f(y)";
 "nelop 10", int_lang, "~(f(f(x) - f(y)) = f(z)) /\\ y <= x /\\ y >= x + z /\\ z >= 0 ==> false";
 "nelop 11", int_lang, "(x >= y ==> MAX(x,y) = x) /\\ (y >= x ==> MAX(x,y) = y) ==> x = y + 2 ==> MAX(x,y) = x";
 "nelop 12", int_lang, "x <= g(x) /\\ x >= g(x) ==> x = g(g(g(g(x))))";
 "nelop 13", real_lang, "x^2 =  1 ==> (f(x) = f(-(x)))  ==> (f(x) = f(1))";
 "nelop 14", int_lang, "2 * f(x + y) = 3 * y /\\ 2 * x = y ==> f(f(x + y)) = 3 * x";
 "nelop 15", int_lang, "4 * x = 2 * x + 2 * y /\\ x = f(2 * x - y) /\\ f(2 * y - x) = 3 /\\ f(x) = 4 ==> false"];;
List.iter (fun (n, l, s) -> timed n (nelop (add_default [l])) (parse s)) ex;;

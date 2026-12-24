(* Reference results of the examples of limitations.ml (in order), with CPU
   times. Built and run by tools/ocaml-lim.sh, with the code of
   limitations.ml in front (it is not in atp.ml, whose top-level proof
   robinson_thm would run in every driver). *)
Format.set_margin 100000;;
let tm f = let t = Sys.time () in let r = f () in r, Sys.time () -. t;;
let ps name s = Printf.printf "%s | %s\n%!" name s;;
let pn name n = ps name (string_of_num n);;
let pt name (th, t) =
  print_string (name ^ " | "); print_fol_formula (concl th);
  Format.print_flush (); Printf.printf " | %.4f\n%!" t;;
pn "gform ~(x = 0)" (gform <<~(x = 0)>>);;
pn "gform x = x" (gform <<x = x>>);;
pn "gform 0 < 0" (gform <<0 < 0>>);;
let sdiag s =
  let rec replacex n l =
    match l with
      [] -> if n = 0 then "" else failwith "unmatched quotes"
    | "x"::t when n = 0 -> "`"^s^"'"^replacex n t
    | "`"::t -> "`"^replacex (n + 1) t
    | "'"::t -> "'"^replacex (n - 1) t
    | h::t -> h^replacex n t in
  replacex 0 (explode s);;
let sqdiag s = "let `x' be `"^s^"' in "^s;;
ps "diag p(x)" (sdiag "p(x)");;
ps "diag This string" (sdiag "This string is diag(x)");;
ps "phi diag" (sdiag "P(diag(x))");;
ps "phi qdiag" (sqdiag "P(qdiag(x))");;
ps "diag natural language" (sdiag "The result of substituting the quotation of x for `x' in x \
        has property P");;
ps "dholds prime_form 100" (string_of_bool (dholds undefined (subst("p" |=> numeral(Int 100))
 <<S(S(0)) <= p /\ forall n. n < p ==> (exists x. x <= p /\ p = n * x) ==> n = S(0)>>)));;
ps "dholds prime_form 101" (string_of_bool (dholds undefined (subst("p" |=> numeral(Int 101))
 <<S(S(0)) <= p /\ forall n. n < p ==> (exists x. x <= p /\ p = n * x) ==> n = S(0)>>)));;
ps "classify" (string_of_bool (classify Sigma 1
  <<forall x. x < 2 ==> exists y z. forall w. w < x + 2 ==> w + x + y + z = 42>>));;
let r, t = tm (fun () -> sigma_bound
  <<exists p x. p < x /\ (S(S(0)) <= p /\ forall n. n < p ==> (exists x. x <= p /\ p = n * x) ==> n = S(0)) /\
     ~(x = 0) /\ forall z. z <= x ==> (exists w. w <= x /\ x = z * w) ==> z = S(0) \/ exists x. x <= z /\ z = p * x>>) in
  ps "sigma_bound" (Printf.sprintf "%s | %.4f" (string_of_num r) t);;
let prog_suc = itlist (fun m -> m)
 [(1,Blank) |-> (Blank,Right,2); (2,One) |-> (One,Right,2); (2,Blank) |-> (One,Right,3);
  (3,Blank) |-> (Blank,Left,4); (3,One) |-> (Blank,Left,4); (4,One) |-> (One,Left,4);
  (4,Blank) |-> (Blank,Stay,0)] undefined;;
ps "exec prog_suc [0]" (string_of_int (exec prog_suc [0]));;
ps "exec prog_suc [1]" (string_of_int (exec prog_suc [1]));;
ps "exec prog_suc [19]" (string_of_int (exec prog_suc [19]));;
pt "robeval" (tm (fun () -> robeval <<|S(0) + (S(S(0)) * ((S(0) + S(S(0)) + S(0))))|>>));;
pt "robinson_thm" (robinson_thm, 0.0);;
pt "rob_ne 1" (tm (fun () -> rob_ne <<|S(0) + S(0) + S(0)|>> <<|S(S(0)) * S(S(0))|>>));;
pt "rob_ne 2" (tm (fun () -> rob_ne <<|0 + 0 * S(0)|>> <<|S(S(0)) + 0|>>));;
pt "rob_ne 3" (tm (fun () -> rob_ne <<|S(S(0)) + 0|>> <<|0 + 0 + 0 * 0|>>));;
pt "sigma_prove" (tm (fun () -> sigma_prove
  <<exists p. S(S(0)) <= p /\ forall n. n < p ==> (exists x. x <= p /\ p = n * x) ==> n = S(0)>>));;
let r, t = tm (fun () -> meson
 <<(True(G) <=> ~(|--(G))) /\ Pi(G) /\
   (forall p. Sigma(p) ==> (|--(p) <=> True(p))) /\
   (forall p. True(Not(p)) <=> ~True(p)) /\
   (forall p. Pi(p) ==> Sigma(Not(p)))
   ==> (|--(Not(G)) <=> |--(G))>>) in
  ps "meson godel_1" (Printf.sprintf "%s | %.4f" (String.concat "," (List.map string_of_int r)) t);;
pt "godel_2" (tm (fun () -> prove
 <<(forall p. |--(p) ==> |--(Pr(p))) /\
   (forall p q. |--(imp(Pr(imp(p,q)),imp(Pr(p),Pr(q))))) /\
   (forall p. |--(imp(Pr(p),Pr(Pr(p)))))
   ==> (forall p q. |--(imp(p,q)) /\ |--(p) ==> |--(q)) /\
       (forall p q. |--(imp(q,imp(p,q)))) /\
       (forall p q r. |--(imp(imp(p,imp(q,r)),imp(imp(p,q),imp(p,r)))))
       ==> |--(imp(G,imp(Pr(G),F))) /\ |--(imp(imp(Pr(G),F),G))
           ==> |--(imp(Pr(F),F)) ==> |--(F)>>
 [assume["lob1",<<forall p. |--(p) ==> |--(Pr(p))>>;
         "lob2",<<forall p q. |--(imp(Pr(imp(p,q)),imp(Pr(p),Pr(q))))>>;
         "lob3",<<forall p. |--(imp(Pr(p),Pr(Pr(p))))>>];
  assume["logic",<<(forall p q. |--(imp(p,q)) /\ |--(p) ==> |--(q)) /\
                   (forall p q. |--(imp(q,imp(p,q)))) /\
                   (forall p q r. |--(imp(imp(p,imp(q,r)),
                                      imp(imp(p,q),imp(p,r)))))>>];
  assume ["fix1",<<|--(imp(G,imp(Pr(G),F)))>>;
          "fix2",<<|--(imp(imp(Pr(G),F),G))>>];
  assume["consistency",<<|--(imp(Pr(F),F))>>];
  have <<|--(Pr(imp(G,imp(Pr(G),F))))>> by ["lob1"; "fix1"];
  so have <<|--(imp(Pr(G),Pr(imp(Pr(G),F))))>> by ["lob2"; "logic"];
  so have <<|--(imp(Pr(G),imp(Pr(Pr(G)),Pr(F))))>> by ["lob2"; "logic"];
  so have <<|--(imp(Pr(G),Pr(F)))>> by ["lob3"; "logic"];
  so note("L",<<|--(imp(Pr(G),F))>>) by ["consistency"; "logic"];
  so have <<|--(G)>> by ["fix2"; "logic"];
  so have <<|--(Pr(G))>> by ["lob1"; "logic"];
  so conclude <<|--(F)>> by ["L"; "logic"];
  qed]));;

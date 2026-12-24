(* Reference results of the grobner.ml examples (in order), with the trace
   of Buchberger's algorithm. *)
open Atp;;
let show s = print_string ("grobner_decide | " ^ s ^ " | \n"); let b = grobner_decide (parse s) in print_string ((if b then "true" else "false") ^ "\n@@\n");;
show "a^2 = 2 /\\ x^2 + a*x + 1 = 0 ==> x^4 + 1 = 0";;
show "a^2 = 2 /\\ x^2 + a*x + 1 = 0 ==> x^4 + 2 = 0";;
show "(a * x^2 + b * x + c = 0) /\\ (a * y^2 + b * y + c = 0) /\\ ~(x = y) ==> (a * x * y = c) /\\ (a * (x + y) + b = 0)";;
show "a^2 = 2 /\\ x^2 + a*x + 1 = 0 ==> x^4 + 1 = 0";;
show "a^2 = 2 /\\ x^2 + a*x + 1 = 0 ==> x^4 + 2 = 0";;
show "(a * x^2 + b * x + c = 0) /\\ (a * y^2 + b * y + c = 0) /\\ ~(x = y) ==> (a * x * y = c) /\\ (a * (x + y) + b = 0)";;
show "(y_1 = 2 * y_3) /\\ (y_2 = 2 * y_4) /\\ (y_1 * y_3 = y_2 * y_4) ==> (y_1^2 = y_2^2)";;
show "(x1 = u3) /\\ (x1 * (u2 - u1) = x2 * u3) /\\ (x4 * (x2 - u1) = x1 * (x3 - u1)) /\\ (x3 * u3 = x4 * u2) /\\ ~(u1 = 0) /\\ ~(u3 = 0) ==> (x3^2 + x4^2 = (u2 - x3)^2 + (u3 - x4)^2)";;
show "(u1 * x1 - u1 * u3 = 0) /\\ (u3 * x2 - (u2 - u1) * x1 = 0) /\\ (x1 * x4 - (x2 - u1) * x3 - u1 * x1 = 0) /\\ (u3 * x4 - u2 * x3 = 0) /\\ ~(u1 = 0) /\\ ~(u3 = 0) ==> (2 * u2 * x4 + 2 * u3 * x3 - u3^2 - u2^2 = 0)";;
show "a * x^2 + b * x + c = 0 /\\ 2 * a * x + b = 0 ==> 4*a^2*c-b^2*a = 0";;
show "a * x^2 + b * x + c = 0 /\\ d * x + e = 0 ==> d^2*c-e*d*b+a*e^2 = 0";;
show "a * x^2 + b * x + c = 0 /\\ d * x^2 + e * x + f = 0 ==> d^2*c^2-2*d*c*a*f+a^2*f^2-e*d*b*c-e*b*a*f+a*e^2*c+f*d*b^2 = 0";;
show "y * (c * x + d) = a * x + b ==> x * (c * y - a) = b - d * y";;
show "a = c^2 /\\ b = a + d^2 /\\ (b^3 - a^3) * e^2 + 1 = 0 ==> (a * d * e)^2 + (c^2 * d * e)^2 + (c * d^2 * e)^2 + (b * d * e)^2 + 1 = 0";;
show "b = 1 + d^2 /\\ (b^3 - 1) * e^2 + 1 = 0 ==> 2 * (d * e)^2 + (d^2 * e)^2 + (b * d * e)^2 + 1 = 0";;
show "a = c^2 /\\ b^3 = a^3 + d^2 /\\ (b - a) * e^2 + 1 = 0 ==> c^2 * b + a^2 + b^2 + (e * d)^2 = 0";;
show "a = c^2 /\\ b^3 = a^3 + d^2 /\\ (b - a) * e^2 + 1 = 0 ==> c^2 * b = -(a^2 + b^2 + (e * d)^2)";;
show "a = c^2 /\\ b^3 = a^3 + d^2 /\\ (b - a) * e^2 + 1 = 0 ==> c^6 * b^3 = -(a^2 + b^2 + (e * d)^2)^3";;
show "a = c^2 /\\ b^3 = a^3 + d^2 /\\ (b - a) * e^2 + 1 = 0 ==> c^6 * (c^6 + d^2) + (a^2 + b^2 + (e * d)^2)^3 = 0";;
show "(y - x) * s^2 = 1 /\\ (x - y) * t^2 = 1 ==> s^2 + t^2 = 0";;

(* Prelude of the measuring build (tools/num-sizes.sh), put just after
   Harrison's initialization.ml (which opens Num): the arithmetic of Num is
   shadowed by versions that record the size in bits of every result
   ("result": largest numerator or denominator, the fraction reduced) and of
   the products that a rational arithmetic on machine integers would form
   before reducing ("raw": a/b + c/d needs a*d, c*b and b*d). *)
let nw_result = ref 0 and nw_raw = ref 0 and nw_ops = ref 0
let nw_bits_big b = Big_int.num_bits_big_int (Big_int.abs_big_int b)
let nw_parts n = match n with
  | Int i -> nw_bits_big (Big_int.big_int_of_int i), 1
  | Big_int b -> nw_bits_big b, 1
  | Ratio r -> let r = Ratio.normalize_ratio r in
      nw_bits_big (Ratio.numerator_ratio r), nw_bits_big (Ratio.denominator_ratio r)
let nw_note raw r =
  incr nw_ops;
  let a, b = nw_parts r in
  if max a b > 62 && max a b > !nw_result then Printf.printf "NUMSIZE-NEW-MAX %d bits\n%!" (max a b);
  nw_result := max !nw_result (max a b); nw_raw := max !nw_raw (max raw (max a b)); r
let nw_add x y = let a, b = nw_parts x and c, d = nw_parts y in
  max (max (a + d) (c + b) + 1) (b + d)
let nw_mul x y = let a, b = nw_parts x and c, d = nw_parts y in max (a + c) (b + d)
let nw_div x y = let a, b = nw_parts x and c, d = nw_parts y in max (a + d) (b + c)
let ( +/ ) x y = nw_note (nw_add x y) (Num.( +/ ) x y)
let ( -/ ) x y = nw_note (nw_add x y) (Num.( -/ ) x y)
let ( */ ) x y = nw_note (nw_mul x y) (Num.( */ ) x y)
let ( // ) x y = nw_note (nw_div x y) (Num.( // ) x y)
let ( **/ ) x y = nw_note 0 (Num.( **/ ) x y)
let add_num = ( +/ ) and sub_num = ( -/ ) and mult_num = ( */ ) and div_num = ( // )
let power_num = ( **/ )
let minus_num x = nw_note 0 (Num.minus_num x)
let abs_num x = nw_note 0 (Num.abs_num x)
let quo_num x y = nw_note 0 (Num.quo_num x y)
let mod_num x y = nw_note 0 (Num.mod_num x y)
let num_of_string s = nw_note 0 (Num.num_of_string s)
let nw_report name =
  Printf.printf "NUMSIZE %s: %d operations, largest result %d bits, largest raw product %d bits\n%!"
    name !nw_ops !nw_result !nw_raw

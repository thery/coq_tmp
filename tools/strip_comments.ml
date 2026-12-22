(* Remove (nested) OCaml comments from stdin, outside string literals. *)
let src = In_channel.input_all stdin
let n = String.length src
let rec go i depth =
  if i >= n then ()
  else if i + 1 < n && src.[i] = '(' && src.[i + 1] = '*' then go (i + 2) (depth + 1)
  else if depth > 0 && i + 1 < n && src.[i] = '*' && src.[i + 1] = ')' then go (i + 2) (depth - 1)
  else if depth = 0 && src.[i] = '"' then (print_char '"'; str (i + 1))
  else begin
    if depth = 0 || src.[i] = '\n' then print_char src.[i];
    go (i + 1) depth
  end
and str i =
  print_char src.[i];
  if src.[i] = '\\' then (print_char src.[i + 1]; str (i + 2))
  else if src.[i] = '"' then go (i + 1) 0
  else str (i + 1)
let () = go 0 0

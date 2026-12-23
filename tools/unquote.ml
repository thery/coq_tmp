(* Turn one of Harrison's .ml files into plain OCaml for a batch build:
   <<|s|>> becomes (secondary_parser "s"), <<s>> becomes (default_parser "s"),
   the START_INTERACTIVE ... END_INTERACTIVE example sections and the
   toplevel #directives are dropped.
   Usage: ocaml tools/unquote.ml [-keep] < in.ml > out.ml
   With -keep the example sections are kept (only their two marker lines
   are dropped), to run the examples of a file (tools/num-sizes.sh). *)

let keep = Array.length Sys.argv > 1 && Sys.argv.(1) = "-keep"
let src = In_channel.input_all stdin
let n = String.length src
let out = Buffer.create n
let starts i s = i + String.length s <= n && String.sub src i (String.length s) = s

(* Index of the closing ">>" of a quotation whose text starts at i. *)
let rec close i = if starts i ">>" then i else close (i + 1)

(* Index just after the line holding "END_INTERACTIVE;;". *)
let rec skip_interactive i =
  if starts i "END_INTERACTIVE;;" then String.index_from src i '\n' + 1
  else skip_interactive (i + 1)

(* Index just after the line starting at i. *)
let next_line i = String.index_from src i '\n' + 1

(* Copy an OCaml string literal unchanged, honouring backslash escapes. *)
let rec string_lit i =
  Buffer.add_char out src.[i];
  if src.[i] = '\\' then (Buffer.add_char out src.[i + 1]; string_lit (i + 2))
  else if src.[i] = '"' then i + 1
  else string_lit (i + 1)

let quote s =
  let l = String.length s in
  if l >= 2 && s.[0] = '|' && s.[l - 1] = '|' then
    Printf.sprintf "(secondary_parser \"%s\")" (String.escaped (String.sub s 1 (l - 2)))
  else Printf.sprintf "(default_parser \"%s\")" (String.escaped s)

let rec go i =
  if i >= n then ()
  else if starts i "START_INTERACTIVE;;" then
    go (if keep then next_line i else skip_interactive i)
  else if keep && starts i "END_INTERACTIVE;;" then go (next_line i)
  else if src.[i] = '#' && (i = 0 || src.[i - 1] = '\n') then
    go (String.index_from src i '\n' + 1)
  else if starts i "<<" then begin
    let j = close (i + 2) in
    Buffer.add_string out (quote (String.sub src (i + 2) (j - i - 2)));
    go (j + 2)
  end
  else if src.[i] = '"' then (Buffer.add_char out '"'; go (string_lit (i + 1)))
  else (Buffer.add_char out src.[i]; go (i + 1))

let () = go 0; print_string (Buffer.contents out)

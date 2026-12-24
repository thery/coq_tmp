#!/bin/sh
# Build and run the reference driver of limitations.ml (tools/ocaml/limitations.ml),
# with the code of limitations.ml in front: it is not in atp.ml, whose
# top-level proof robinson_thm would run at the start of every driver.
set -e
eval $(opam env --root=/home/thery/opam-rocq.9.1.0 --switch=native 2>/dev/null)
cd "$(dirname "$0")/.."
[ -f ocaml-build/atp.cmx ] || tools/build-ocaml.sh
cd ocaml-build
(echo "open Atp;;"; echo 'let t_lim0 = Sys.time ();;'
 ocaml ../tools/unquote.ml < ../ocaml-src/x/OCaml/limitations.ml
 echo 'let () = Printf.printf "module init (robinson_thm) %.4f\n%!" (Sys.time () -. t_lim0);;'
 ocaml ../tools/unquote.ml < ../tools/ocaml/limitations.ml) > drv_limitations.ml
ocamlfind ocamlopt -package num,unix -linkpkg -w -a atp.cmx drv_limitations.ml -o drv_limitations 2>&1 | grep -v WARNING >&2 || true
./drv_limitations | grep -v '^Searching'

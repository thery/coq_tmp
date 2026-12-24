#!/bin/sh
# Build and run the reference driver of intro.ml (tools/ocaml/intro.ml),
# with the code of intro.ml in front: in atp.ml its names (simplify,
# default_parser, string_of_exp) are reused by later files. The first
# printer, shadowed by the second one in intro.ml, is kept as string_of_exp1.
set -e
eval $(opam env --root=/home/thery/opam-rocq.9.1.0 --switch=native 2>/dev/null)
cd "$(dirname "$0")/.."
[ -f ocaml-build/atp.cmx ] || tools/build-ocaml.sh
cd ocaml-build
(echo "open Atp;;"
 ocaml ../tools/unquote.ml < ../ocaml-src/x/OCaml/intro.ml |
   sed '/^(\* Somewhat better attempt/i let string_of_exp1 = string_of_exp;;'
 cat ../tools/ocaml/intro.ml) > drv_intro.ml
ocamlfind ocamlopt -package num,unix -linkpkg -w -a atp.cmx drv_intro.ml -o drv_intro 2>&1 | grep -v WARNING >&2 || true
./drv_intro

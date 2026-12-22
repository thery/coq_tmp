#!/bin/sh
# Compile and run one driver of tools/ocaml/ against Harrison's library.
set -e
eval $(opam env --root=/home/thery/opam-rocq.9.1.0 --switch=native 2>/dev/null)
cd "$(dirname "$0")/.."
[ -f ocaml-build/atp.cmx ] || tools/build-ocaml.sh
cp tools/ocaml/$1.ml ocaml-build/drv_$1.ml; rm -f ocaml-build/drv_$1
cd ocaml-build
ocamlfind ocamlopt -package num,unix -linkpkg -w -a atp.cmx drv_$1.ml -o drv_$1 2>&1 | grep -v WARNING >&2 || true
d=$1; shift
ulimit -v 8000000; nice -n 19 timeout 1800 ./drv_$d "$@"

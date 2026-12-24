#!/bin/sh
# Build Harrison's OCaml code (first chapters) as a library, from a
# preprocessed copy in ocaml-build/ (ocaml-src/ itself is never run).
set -e
eval $(opam env --root=/home/thery/opam-rocq.9.1.0 --switch=native 2>/dev/null)
cd "$(dirname "$0")/.."
SRC=ocaml-src/x/OCaml
FILES="initialization lib intro formulas prop propexamples defcnf dp stal bdd fol skolem
       herbrand unif tableaux resolution prolog meson skolems equal cong rewrite
       order completion eqelim paramodulation decidable qelim cooper complex real grobner geom
       interpolation combining lcf lcfprop folderived lcffol tactics"
mkdir -p ocaml-build
: > ocaml-build/atp.ml
for f in $FILES; do ocaml tools/unquote.ml < $SRC/$f.ml >> ocaml-build/atp.ml; done
# tactics.ml: `cases` is a partial application, whose type cannot be
# generalised in a compiled module (value restriction): eta-expanded.
sed -i 's/^let cases = disj_elim_tac "";;/let cases fm = disj_elim_tac "" fm;;/' ocaml-build/atp.ml
cd ocaml-build
ocamlfind ocamlopt -package num -w -a -c atp.ml

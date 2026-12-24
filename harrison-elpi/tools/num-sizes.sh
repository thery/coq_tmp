#!/bin/sh
# Sizes of the numbers met by Harrison's chapter 5 code on the book's
# examples: tools/num-sizes.sh FILE... (default: cooper complex real grobner
# geom interpolation combining). Builds Harrison's library with the
# measuring prelude tools/ocaml/numwatch.ml in ocaml-build/watch/, then runs
# the example sections of each FILE (kept by unquote.ml -keep) and prints
# the largest number in bits ("NUMSIZE" lines; a 63-bit Elpi int holds
# 62 bits). A file still running after TIMEOUT seconds (default 1200)
# prints its sizes so far.
set -e
eval $(opam env --root=/home/thery/opam-rocq.9.1.0 --switch=native 2>/dev/null)
cd "$(dirname "$0")/.."
SRC=ocaml-src/x/OCaml
FILES="initialization lib intro formulas prop propexamples defcnf dp fol skolem
       herbrand unif tableaux resolution prolog meson skolems equal cong rewrite
       order completion eqelim paramodulation decidable qelim cooper complex real
       grobner geom interpolation combining"
W=ocaml-build/watch
mkdir -p $W
if [ ! -f $W/atp.cmx ]; then
  : > $W/atp.ml
  for f in $FILES; do
    ocaml tools/unquote.ml < $SRC/$f.ml >> $W/atp.ml
    [ $f = initialization ] && cat tools/ocaml/numwatch.ml >> $W/atp.ml
  done
  (cd $W && ocamlfind ocamlopt -package num -w -a -c atp.ml 2>&1 | grep -v WARNING >&2 || true)
fi
for f in ${@:-cooper complex real grobner geom interpolation combining}; do
  { echo 'open Atp;;'
    echo 'let () = at_exit (fun () -> nw_report "'$f'");;'
    echo 'let () = Sys.set_signal Sys.sigterm (Sys.Signal_handle (fun _ -> print_string "(stopped by timeout) "; exit 2));;'
    ocaml tools/unquote.ml -keep < $SRC/$f.ml; } > $W/ex_$f.ml
  (cd $W && ocamlfind ocamlopt -package num,unix -linkpkg -w -a atp.cmx ex_$f.ml -o ex_$f 2>&1 | grep -v WARNING >&2 || true)
  (ulimit -v 4000000; cd $W && nice -n 19 timeout ${TIMEOUT:-1200} ./ex_$f > ex_$f.log 2>&1 || true)
  grep NUMSIZE $W/ex_$f.log
done

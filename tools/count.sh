#!/bin/sh
# Lines of code without blank lines and comment-only lines:
# tools/count.sh ocaml FILE (Harrison's file, example sections dropped) or
# tools/count.sh elpi FILE.
eval $(opam env --root=/home/thery/opam-rocq.9.1.0 --switch=native 2>/dev/null)
cd "$(dirname "$0")/.."
case $1 in
  ocaml) ocaml tools/unquote.ml < ocaml-src/x/OCaml/$2.ml | ocaml tools/strip_comments.ml | grep -v '^\s*$' | wc -l ;;
  elpi) grep -v '^\s*$' $2 | grep -v '^\s*%' | wc -l ;;
esac

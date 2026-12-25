# What the scripts of nanobench share, sourced after setting here (this
# directory), WORK (the scratch directory) and MEM (memory limit, KB).
eval "$(opam env --root=$HOME/opam-rocq.9.1.0 --switch=${SWITCH:-rocq92-tofix} --set-switch 2>/dev/null)"

# [build_translator]: builds WORK/tptp2elpi from the sources here (a
# binary left in WORK could translate with an older reading).
build_translator () {
  mkdir -p "$WORK/build"
  cp "$here/tptp.ml" "$here/tptp2elpi.ml" "$WORK/build/"
  (cd "$WORK/build" && ocamlfind ocamlopt -package str -o "$WORK/tptp2elpi" tptp.ml tptp2elpi.ml) > /dev/null
}

# [translate ROOT PATH DRIVER]: the problem ROOT/PATH translated for nanoi
# (tptp2elpi -i), accumulating DRIVER instead of benchi.
translate () {
  (ulimit -s unlimited; ulimit -v "$MEM"; "$WORK/tptp2elpi" -i -root "$1" "$1/$2") |
    sed "s/^accumulate benchi\./accumulate $3./"
}

# [usage FILE]: "seconds s MB MB", the last line of a /usr/bin/time -f '%e %M' file.
usage () { tail -1 "$1" | awk '{printf "%s s %d MB", $1, $2/1024}'; }

# [assumptions LOG]: closed, or axioms:NAMES, read from the output of
# Print Assumptions in the Rocq log LOG.
assumptions () {
  if grep -q "Closed under the global context" "$1"; then echo closed
  else echo "axioms:$(sed -n '/^Axioms:/,$p' "$1" | grep -o '^[A-Za-z_][A-Za-z0-9_.]* :' | tr -d ' :' | tr '\n' ' ')"; fi
}

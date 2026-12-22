#!/bin/bash
# Runs nano on a problem list (see select.sh) and appends one line per
# problem to OUT:  path status result prover-seconds wall-seconds
#   result: proved | failed (no proof up to nano's path-length limit) |
#           timeout (CPU limit) | memout | error | transl (not translated)
# Usage: ./run.sh LIBRARY_ROOT LIST OUT
#   MODE  term (default): nanorun gives the problem to Elpi as a term;
#         file: tptp2elpi writes a λProlog problem file, run by elpi.
#   TIMEOUT  CPU seconds per problem (default 10); JOBS parallel runs
#   (default 4); WORK scratch directory (default ~/claudeExp/tptp/work);
#   KEEP=1 keeps the translated problems in WORK/elpi (MODE=file).
# Each run: nice -n 19, ulimit -v 8000000 (8 GB), ulimit -t TIMEOUT.
set -e
here=$(cd "$(dirname "$0")" && pwd)
export MODE=${MODE:-term} TIMEOUT=${TIMEOUT:-10} WORK=${WORK:-$HOME/claudeExp/tptp/work}
eval "$(opam env --switch=native 2>/dev/null)"

# One problem: $1 root, $2 path, $3 status.
one () {
  local root=$1 p=$2 s=$3 n out t0 t1 wall r rt cmd
  n=$(basename "$p" .p)
  if [ "$MODE" = term ]; then
    cmd=("$WORK/nanorun" -I ../nano -I . -root "$root" "$root/$p")
  else
    out=$WORK/elpi/$n.elpi
    # the translator recurses on the size of the problem: no stack limit
    if ! (ulimit -s unlimited; ulimit -v 8000000; timeout 120 "$WORK/tptp2elpi" -root "$root" "$root/$p" > "$out" 2> "$WORK/log/$n.transl"); then
      echo "$p $s transl - -"; return
    fi
    cmd=(elpi -I ../nano -I . -exec run "$out")
  fi
  t0=$(date +%s.%N)
  r=$( (ulimit -s unlimited; ulimit -v 8000000; ulimit -t "$TIMEOUT"
        cd "$here" && timeout $((3 * TIMEOUT + 30)) nice -n 19 "${cmd[@]}") 2>&1; echo "rc=$?")
  t1=$(date +%s.%N)
  printf '%s\n' "$r" > "$WORK/log/$n.log"
  [ -n "$KEEP" ] || [ -z "$out" ] || rm -f "$out"
  rt=$(printf '%s\n' "$r" | awk '/^RESULT /{ print $3, $4 }')
  wall=$(echo "$t1 $t0" | awk '{ printf "%.2f", $1 - $2 }')
  if [ -n "$rt" ]; then echo "$p $s $rt $wall"
  elif printf '%s' "$r" | grep -q -i -E 'out of memory|stack overflow'; then echo "$p $s memout - $wall"
  elif printf '%s' "$r" | grep -q -E 'rc=(124|137|152)$'; then echo "$p $s timeout - $wall"
  else echo "$p $s error - $wall"; fi
}
export -f one; export here

[ $# -eq 3 ] || { echo "usage: $0 ROOT LIST OUT"; exit 2; }
root=$(cd "$1" && pwd); list=$2; res=$3
mkdir -p "$WORK/elpi" "$WORK/log" "$WORK/build"
cp "$here/tptp.ml" "$here/tptp2elpi.ml" "$here/nanorun.ml" "$WORK/build/"
(cd "$WORK/build" &&
 ocamlfind ocamlopt -package str -o "$WORK/tptp2elpi" tptp.ml tptp2elpi.ml &&
 ocamlfind ocamlopt -package elpi,unix -linkpkg -o "$WORK/nanorun" tptp.ml nanorun.ml) >/dev/null
: > "$res"
xargs -a "$list" -P "${JOBS:-4}" -L 1 bash -c 'one "$0" "$1" "$2"' "$root" >> "$res"
"$here/summary.sh" "$res"

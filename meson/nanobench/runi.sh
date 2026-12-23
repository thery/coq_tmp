#!/bin/bash
# Runs nanoi on a problem list ("path status" lines) with Otten's strategy
# schedule (nanocopi.sh): stage k gets TIMEOUT·share/111 + 1 CPU seconds;
# a proof ends the run, so does a failure of a complete stage (1, 12).
# Appends one line per problem to OUT (the columns of run.sh):
#   path status result cpu-seconds wall-seconds stage
#   result: proved | failed (a complete stage ended without proof) |
#           timeout | memout | error | transl (not translated)
# Usage: ./run.sh LIBRARY_ROOT LIST OUT
#   TIMEOUT seconds (default 10); JOBS parallel runs (default 2); WORK
#   scratch directory (default ~/claudeExp/tptp/work-nanoi); KEEP=1 keeps
#   the translated problems in WORK/elpi.
#   SEARCH=1 runs ../nano/nanoi-search.elpi, the search alone (benchi-search.elpi).
# Each run: nice -n 19, ulimit -v $MEM (default 4000000, 4 GB), ulimit -t per stage.
set -e
here=$(cd "$(dirname "$0")" && pwd)
export TIMEOUT=${TIMEOUT:-10} WORK=${WORK:-$HOME/claudeExp/tptp/work-nanoi} MEM=${MEM:-4000000} SEARCH
eval "$(opam env --root=$HOME/opam-rocq.9.1.0 --switch=${SWITCH:-rocq92-tofix} --set-switch 2>/dev/null)"

# stage, share (%), complete (y/n), as in nanocopi.sh
STAGES="1:15:y 2:10:n 3:5:n 4:5:n 5:10:n 6:10:n 7:10:n 8:10:n 9:10:n 10:5:n 11:5:n 12:99:y"

# One problem: $1 root, $2 path, $3 status.
one () {
  local root=$1 p=$2 s=$3 n out t0 t1 r st k share comp tl res=timeout stage=- cpu=0
  n=$(basename "$p" .p)
  out=$WORK/elpi/$n.elpi
  if ! (ulimit -s unlimited; ulimit -v "$MEM"; timeout 120 "$WORK/tptp2elpi" -i -root "$root" "$root/$p" > "$out" 2> "$WORK/log/$n.transl"); then
    echo "$p $s transl - - -"; return
  fi
  [ -z "$SEARCH" ] || sed -i 's/^accumulate benchi\./accumulate benchi-search./' "$out"
  : > "$WORK/log/$n.log"
  t0=$(date +%s.%N)
  for st in $STAGES; do
    IFS=: read -r k share comp <<< "$st"
    tl=$((share * TIMEOUT / 111 + 1))
    r=$( (ulimit -v "$MEM"; ulimit -t "$tl"
          cd "$here" && timeout $((3 * tl + 30)) nice -n 19 \
            elpi -I ../nano -I . -exec run "$out" -- "$k") 2>&1; echo "rc=$?")
    printf 'stage %s\n%s\n' "$k" "$r" >> "$WORK/log/$n.log"
    case "$r" in
      *"RESULT $n proved"*) res=proved; stage=$k
        cpu=$(printf '%s\n' "$r" | awk '/^RESULT /{ print $4 }'); break ;;
      *"RESULT $n failed"*) if [ "$comp" = y ]; then res=failed; stage=$k; break; fi ;;
      *"out of memory"*|*"tack overflow"*) res=memout; stage=$k; break ;;
      *rc=124*|*rc=137*|*rc=152*) ;;
      *"RESULT"*) ;;
      *) res=error; stage=$k; break ;;
    esac
  done
  t1=$(date +%s.%N)
  [ -n "$KEEP" ] || rm -f "$out"
  echo "$p $s $res $cpu $(echo "$t1 $t0" | awk '{ printf "%.2f", $1 - $2 }') $stage"
}
export -f one; export here STAGES

[ $# -eq 3 ] || { echo "usage: $0 ROOT LIST OUT"; exit 2; }
root=$(cd "$1" && pwd); list=$2; res=$3
mkdir -p "$WORK/elpi" "$WORK/log"
mkdir -p "$WORK/build"
cp "$here/tptp.ml" "$here/tptp2elpi.ml" "$WORK/build/"
(cd "$WORK/build" && ocamlfind ocamlopt -package str -o "$WORK/tptp2elpi" tptp.ml tptp2elpi.ml) >/dev/null
: > "$res"
xargs -a "$list" -P "${JOBS:-2}" -L 1 bash -c 'one "$0" "$1" "$2"' "$root" >> "$res"
"$here/summary.sh" "$res"

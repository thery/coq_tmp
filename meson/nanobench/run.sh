#!/bin/bash
# Runs nano on a problem list (see select.sh) and appends one line per
# problem to OUT:  path status result prover-seconds wall-seconds entry steps
#   result: proved | failed (a complete search ended without proof) |
#           timeout | memout | error | transl (not translated)
#   entry: the number (1-20) of the schedule entry that ended the run;
#   steps: its number of extension steps (term mode; - otherwise).
# Usage: ./run.sh LIBRARY_ROOT LIST OUT
#   MODE  term (default): nanorun gives the problem to Elpi as a term;
#         file: tptp2elpi writes a λProlog problem file, run by elpi with
#         nanoCoP's default settings [cut, comp 7] only.
#   SET   (term mode) one setting for the whole time, e.g. SET="noeq,scut"
#         or SET="reo 22,conj,cut"; default: nanoCoP's strategy schedule.
#   SEARCH=1  (term mode) runs ../nano/nano-search.elpi, the search alone
#         (no certificate; no step column).
#   TIMEOUT  seconds (default 10); JOBS parallel runs (default 4); WORK
#   scratch directory (default ~/claudeExp/tptp/work); KEEP=1 keeps the
#   translated problems in WORK/elpi (MODE=file); MEM memory limit in KB
#   (default 8000000).
# Each run: nice -n 19, ulimit -v MEM, ulimit -t (CPU seconds).
set -e
here=$(cd "$(dirname "$0")" && pwd)
export MEM=${MEM:-8000000} MODE=${MODE:-term} TIMEOUT=${TIMEOUT:-10} WORK=${WORK:-$HOME/claudeExp/tptp/work} SET SEARCH
eval "$(opam env --root=$HOME/opam-rocq.9.1.0 --switch=${SWITCH:-rocq92-tofix} --set-switch 2>/dev/null)"

# nanoCoP's strategy schedule (nanocop.sh): settings, complete (y/n), share
# of the time limit in %.  An entry runs for share * TIMEOUT / 111 + 1 CPU
# seconds; a proof ends the run, so does a failure of a complete entry.
# As Otten's nanocop.sh under our runner of it, the whole run is cut at
# TIMEOUT + 15 seconds (wall).
export SCHEDULE='cut,comp 7|y|15
reo 22,conj,cut|n|20
scut|n|10
scut,cut|n|5
noeq,scut|n|5
reo 20,conj,cut|n|10
reo 30,conj,scut,cut|n|10
reo 34,conj,scut,cut|n|5
reo 33,conj,scut,cut|n|3
noeq,reo 64,cut|n|3
reo 12,scut,cut|n|3
reo 16,scut,cut|n|2
reo 2,cut|n|2
reo 5,cut|n|1
reo 6,scut|n|1
reo 8,scut|n|1
reo 42,scut|n|1
reo 48,cut|n|1
reo 64,scut|n|1
|y|99'

# [verdict]: reads the output of a run (ending with "rc=CODE") on stdin;
# prints "proved T N", "failed T N" (T seconds, N extension steps, none in
# file mode), or how it ended (memout, timeout, error).
verdict () {
  local r; r=$(cat)
  if printf '%s\n' "$r" | grep -q '^RESULT '; then
    printf '%s\n' "$r" | awk '/^RESULT /{ r = $3 " " $4 } /^STEPS /{ n = $2 } END { print r, n }'
  elif printf '%s' "$r" | grep -q -i -E 'out of memory|stack overflow'; then echo memout
  elif printf '%s' "$r" | grep -q -E 'rc=(124|137|152)$'; then echo timeout
  else echo error; fi
}

# [attempt ROOT PATH SETTING CPU WALL]: one nanorun, its verdict.
attempt () {
  local root=$1 p=$2 st=$3 cpu=$4 wall=$5 noeq= r n
  n=$(basename "$p" .p)
  case ",$st," in
    *,noeq,*) noeq=-noeq; st=$(echo "$st" | sed 's/noeq,\{0,1\}//; s/,$//') ;;
  esac
  r=$( (ulimit -s unlimited; ulimit -v "$MEM"; ulimit -t "$cpu"
        cd "$here" && timeout "$wall" nice -n 19 "$WORK/nanorun" -I ../nano -I . \
          $noeq ${SEARCH:+-search} -set "$(echo "$st" | sed 's/,/, /g')" -root "$root" "$root/$p") 2>&1
       echo "rc=$?")
  printf '%s\n' "$r" >> "$WORK/log/$n.log"
  printf '%s\n' "$r" | verdict
}

# One problem: $1 root, $2 path, $3 status.
one () {
  local root=$1 p=$2 s=$3 n out t0 r t k st comp pc cpu left res=timeout pt=- last=- ns=- sn
  n=$(basename "$p" .p)
  : > "$WORK/log/$n.log"
  t0=$(date +%s.%N)
  if [ "$MODE" = term ] && [ -n "$SET" ]; then
    read -r res pt ns <<< "$(attempt "$root" "$p" "$SET" "$TIMEOUT" $((3 * TIMEOUT + 30)))"
    last=1
  elif [ "$MODE" = term ]; then
    k=0
    while IFS='|' read -r st comp pc; do
      k=$((k + 1))
      left=$(echo "$t0 $(date +%s.%N) $TIMEOUT" | awk '{ printf "%d", $3 + 15 - ($2 - $1) }')
      [ "$left" -gt 0 ] || break
      cpu=$((pc * TIMEOUT / 111 + 1))
      read -r r t sn <<< "$(attempt "$root" "$p" "$st" "$cpu" "$left")"
      case $r in
        proved) res=proved; pt=$t; ns=$sn; last=$k; break ;;
        failed) if [ "$comp" = y ]; then res=failed; pt=$t; ns=$sn; last=$k; break; fi ;;
        memout|error) res=$r; last=$k ;;
      esac
    done <<< "$SCHEDULE"
  else
    out=$WORK/elpi/$n.elpi
    # the translator recurses on the size of the problem: no stack limit
    if ! (ulimit -s unlimited; ulimit -v "$MEM"; timeout 120 "$WORK/tptp2elpi" -root "$root" "$root/$p" > "$out" 2> "$WORK/log/$n.transl"); then
      echo "$p $s transl - - -"; return
    fi
    r=$( (ulimit -s unlimited; ulimit -v "$MEM"; ulimit -t "$TIMEOUT"
          cd "$here" && timeout $((3 * TIMEOUT + 30)) nice -n 19 elpi -I ../nano -I . -exec run "$out") 2>&1; echo "rc=$?")
    printf '%s\n' "$r" > "$WORK/log/$n.log"
    [ -n "$KEEP" ] || rm -f "$out"
    read -r res pt <<< "$(printf '%s\n' "$r" | verdict)"
    last=1
  fi
  case $res in proved|failed) ;; *) pt=- ns=- ;; esac
  echo "$p $s $res $pt $(echo "$(date +%s.%N) $t0" | awk '{ printf "%.2f", $1 - $2 }') $last ${ns:--}"
}
export -f one attempt verdict; export here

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

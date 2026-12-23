#!/bin/bash
# Checks with Rocq (fcheck, MesonFCheck.v) the certificates of the
# problems proved in a results file of nanobench/run.sh (branch
# meson-nanofaith), with the settings of the schedule entry that proved
# each; one line per problem: path, ok | FAIL | none (no certificate),
# then the conversion (search + translation + printing) and the Rocq
# check, each as seconds and peak memory in MB.
# Usage: ./rocq.sh LIBRARY_ROOT RESULTS [FIRST [LAST]]  (lines of proved
# problems FIRST to LAST, default all)
#   NANO   nano directory (default: ../nano, from meson-nanofaith)
#   MEM    memory limit of each run in KB (default 4000000)
#   CTIME, RTIME  time limits of the conversion and of Rocq (60, 300 s)
here=$(cd "$(dirname "$0")" && pwd)
MESON=$(cd "$here/.." && pwd)
NANO=${NANO:-$here/../nano}
WORK=${WORK:-$HOME/claudeExp/tptp/work-fcheck}
MEM=${MEM:-4000000} CTIME=${CTIME:-60} RTIME=${RTIME:-300}
eval "$(opam env --root=$HOME/opam-rocq.9.1.0 --switch=${SWITCH:-rocq92-tofix} --set-switch 2>/dev/null)"
root=$(cd "$1" && pwd)
mkdir -p "$WORK/rocq" "$WORK/build"
# The translator is built at each run (a stale binary in WORK would
# translate with an older reading).
cp "$NANO/../nanobench/tptp.ml" "$NANO/../nanobench/tptp2elpi.ml" "$WORK/build/"
(cd "$WORK/build" && ocamlfind ocamlopt -package str -o "$WORK/tptp2elpi" tptp.ml tptp2elpi.ml) > /dev/null
grep ' proved ' "$2" | sed -n "${3:-1},${4:-\$}p" | while read -r p _ _ _ _ entry _; do
  n=$(basename "$p" .p); v=$WORK/rocq/$(echo "$n" | tr '+.-' '___').v
  noeq=; case $entry in 5|10) noeq=-noeq ;; esac
  (ulimit -s unlimited; ulimit -v "$MEM"; "$WORK/tptp2elpi" $noeq -root "$root" "$root/$p") > "$WORK/rocq/$n.elpi"
  (ulimit -v "$MEM"; cd "$here" && /usr/bin/time -f '%e %M' -o "$v.ctime" timeout "$CTIME" nice -n 19 \
     elpi -I "$NANO" -I . -exec rocq "$WORK/rocq/$n.elpi" -- "$entry" 2>/dev/null) > "$v"
  conv=$(awk '{printf "%s s %d MB", $1, $2/1024}' "$v.ctime" 2>/dev/null | tail -1)
  if ! grep -q '^Proof' "$v"; then echo "$p none conversion $conv"; continue; fi
  if (ulimit -v "$MEM"; /usr/bin/time -f '%e %M' -o "$v.rtime" timeout "$RTIME" nice -n 19 \
        rocq compile -Q "$MESON" Meson "$v" > "$v.log" 2>&1)
  then r=ok; else r=FAIL; fi
  echo "$p $r conversion $conv rocq $(awk '{printf "%s s %d MB", $1, $2/1024}' "$v.rtime" | tail -1)"
done

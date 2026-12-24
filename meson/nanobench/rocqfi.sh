#!/bin/bash
# Checks with Rocq (ficheck of MesonFICheck.v) the first-order
# certificates of the problems proved in a results file of runi.sh, with
# the settings of the stage that proved each; one line per problem:
# path, then ok (Rocq accepts), FAIL (Rocq rejects), none (no proof found
# again within the time limit), nocert (the translator gives no
# certificate), then the conversion (search + translation + printing) and
# the Rocq check, each as seconds and peak memory in MB.
# Usage: ./rocqfi.sh LIBRARY_ROOT RESULTS [FIRST [LAST]]  (lines of proved
# problems FIRST to LAST, default all)
#   MESON  the meson directory, compiled (default ..)
#   MEM    memory limit of each run in KB (default 4000000)
#   CTIME, RTIME  time limits of the conversion and of Rocq (300, 600 s)
here=$(cd "$(dirname "$0")" && pwd)
WORK=${WORK:-$HOME/claudeExp/tptp/work-nanoi-fi}
MESON=${MESON:-$here/..}
MEM=${MEM:-4000000} CTIME=${CTIME:-300} RTIME=${RTIME:-600}
eval "$(opam env --root=$HOME/opam-rocq.9.1.0 --switch=${SWITCH:-rocq92-tofix} --set-switch 2>/dev/null)"
root=$(cd "$1" && pwd)
mkdir -p "$WORK/rocq" "$WORK/build"
# The TPTP translator is built at each run (a stale binary in WORK would
# translate with an older reading).
cp "$here/tptp.ml" "$here/tptp2elpi.ml" "$WORK/build/"
(cd "$WORK/build" && ocamlfind ocamlopt -package str -o "$WORK/tptp2elpi" tptp.ml tptp2elpi.ml) > /dev/null
grep ' proved ' "$2" | sed -n "${3:-1},${4:-\$}p" | while read -r p _ _ _ _ stage _; do
  n=$(basename "$p" .p); v=$WORK/rocq/$(echo "$n" | tr '+.-' '___').v
  (ulimit -s unlimited; ulimit -v "$MEM"; "$WORK/tptp2elpi" -i -root "$root" "$root/$p") |
    sed "s/^accumulate benchi\./accumulate benchfi./" > "$WORK/rocq/$n.elpi"
  (ulimit -v "$MEM"; cd "$here" && /usr/bin/time -f '%e %M' -o "$v.ctime" timeout "$CTIME" nice -n 19 \
     elpi -I . -exec rocq "$WORK/rocq/$n.elpi" -- "$stage" 2>/dev/null) |
    sed -n '/^From mathcomp/,/^Proof\|^NOCERT/p' > "$v"
  conv=$(tail -1 "$v.ctime" | awk '{printf "%s s %d MB", $1, $2/1024}')
  if grep -q '^NOCERT' "$v"; then echo "$p nocert conversion $conv"; continue; fi
  if ! grep -q '^Proof' "$v"; then echo "$p none conversion $conv"; continue; fi
  if (ulimit -v "$MEM"; /usr/bin/time -f '%e %M' -o "$v.rtime" timeout "$RTIME" nice -n 19 \
        rocq compile -Q "$MESON" Meson "$v" > "$v.log" 2>&1)
  then r=ok; else r=FAIL; fi
  echo "$p $r conversion $conv rocq $(tail -1 "$v.rtime" | awk '{printf "%s s %d MB", $1, $2/1024}')"
done

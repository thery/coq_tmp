#!/bin/bash
# Checks with Rocq (icheck of MesonIConn.v, branch meson-sound) the
# certificates of the propositional problems proved in a results file of
# run.sh, with the settings of the stage that proved each; one line per
# problem: path, ok | FAIL | none (no certificate), then the conversion
# (search + translation + printing) and the Rocq check, each as seconds
# and peak memory in MB.
# Usage: ./rocq.sh LIBRARY_ROOT RESULTS
#   MESON  the meson directory of meson-sound, compiled
#          (default ~/git/coq_tmp-meson-sound/meson)
#   MEM    memory limit of each run in KB (default 4000000)
here=$(cd "$(dirname "$0")" && pwd)
WORK=${WORK:-$HOME/claudeExp/tptp/work-nanoi}
MESON=${MESON:-$HOME/git/coq_tmp-meson-sound/meson}
MEM=${MEM:-4000000}
eval "$(opam env --switch=native 2>/dev/null)"
root=$(cd "$1" && pwd)
mkdir -p "$WORK/rocq"
grep ' proved ' "$2" | while read -r p _ _ stage _; do
  n=$(basename "$p" .p); v=$WORK/rocq/$(echo "$n" | tr '+.-' '___').v
  (ulimit -s unlimited; ulimit -v "$MEM"; "$WORK/tptp2elpi" -root "$root" "$root/$p") > "$WORK/rocq/$n.elpi"
  (ulimit -v "$MEM"; cd "$here" && /usr/bin/time -f '%e %M' -o "$v.ctime" timeout 300 nice -n 19 elpi -I .. -I . -exec rocq "$WORK/rocq/$n.elpi" -- "$stage" 2>/dev/null) |
    sed -n '/^From mathcomp/,/^Proof/p' > "$v"
  conv=$(awk '{printf "%s s %d MB", $1, $2/1024}' "$v.ctime" 2>/dev/null)
  if ! grep -q '^Proof' "$v"; then echo "$p none conversion $conv"; continue; fi
  if (ulimit -v "$MEM"; /usr/bin/time -f '%e %M' -o "$v.rtime" timeout 600 nice -n 19 rocq compile -Q "$MESON" Meson "$v" > "$v.log" 2>&1)
  then r=ok; else r=FAIL; fi
  echo "$p $r conversion $conv rocq $(awk '{printf "%s s %d MB", $1, $2/1024}' "$v.rtime")"
done

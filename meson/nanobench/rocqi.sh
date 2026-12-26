#!/bin/bash
# Checks with Rocq the certificates of the propositional problems proved in
# a results file of runi.sh, with the settings of the stage that proved
# each: each problem becomes a Rocq lemma, the formula as a proposition
# over Prop variables, proved by MesonNanoI.nanoi_propp_sound (icheckp,
# then the finite model property, no axiom); one line per problem: path,
# ok | FAIL | none (no certificate), then the conversion (search +
# translation + printing) and the Rocq check, each as seconds and peak
# memory in MB, then closed | axioms:NAMES (Print Assumptions of the
# lemma).
# Usage: ./rocqi.sh LIBRARY_ROOT RESULTS
#   MESON  the meson directory, compiled (default ..)
#   MEM    memory limit of each run in KB (default 4000000)
here=$(cd "$(dirname "$0")" && pwd)
WORK=${WORK:-$HOME/claudeExp/tptp/work-nanoi}
MESON=${MESON:-$here/..}
MEM=${MEM:-4000000}
. "$here/lib.sh"
root=$(cd "$1" && pwd)
mkdir -p "$WORK/rocq"
build_translator
grep ' proved ' "$2" | while read -r p _ _ _ _ stage _; do
  n=$(basename "$p" .p); v=$WORK/rocq/$(echo "$n" | tr '+.-' '___').v
  translate "$root" "$p" benchi > "$WORK/rocq/$n.elpi"
  (ulimit -v "$MEM"; cd "$here" && /usr/bin/time -f '%e %M' -o "$v.ctime" timeout 300 nice -n 19 elpi -I . -exec rocq "$WORK/rocq/$n.elpi" -- "$stage" 2>/dev/null) |
    sed -n '/^From mathcomp/,/^Qed/p' > "$v"
  conv=$(usage "$v.ctime")
  if ! grep -q '^Qed' "$v"; then echo "$p none conversion $conv"; continue; fi
  echo "Print Assumptions ok." >> "$v"
  if (ulimit -v "$MEM"; /usr/bin/time -f '%e %M' -o "$v.rtime" timeout 600 nice -n 19 rocq compile -Q "$MESON" Meson -Q "$MESON/../prep" Prep "$v" > "$v.log" 2>&1)
  then r=ok; else r=FAIL; fi
  echo "$p $r conversion $conv rocq $(usage "$v.rtime") $(assumptions "$v.log")"
done

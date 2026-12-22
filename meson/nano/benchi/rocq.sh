#!/bin/bash
# Checks with Rocq (icheck of MesonIConn.v, branch meson-sound) the
# certificates of the propositional problems proved in a results file of
# run.sh, with the settings of the stage that proved each; one line per
# problem: path, ok | FAIL | none (no certificate).
# Usage: ./rocq.sh LIBRARY_ROOT RESULTS
#   MESON  the meson directory of meson-sound, compiled
#          (default ~/git/coq_tmp-meson-sound/meson)
here=$(cd "$(dirname "$0")" && pwd)
WORK=${WORK:-$HOME/claudeExp/tptp/work-nanoi}
MESON=${MESON:-$HOME/git/coq_tmp-meson-sound/meson}
eval "$(opam env --switch=native 2>/dev/null)"
root=$(cd "$1" && pwd)
mkdir -p "$WORK/rocq"
grep ' proved ' "$2" | while read -r p _ _ stage _; do
  n=$(basename "$p" .p); v=$WORK/rocq/$(echo "$n" | tr '+.-' '___').v
  (ulimit -s unlimited; ulimit -v 8000000; "$WORK/tptp2elpi" -root "$root" "$root/$p") > "$WORK/rocq/$n.elpi"
  (ulimit -v 8000000; cd "$here" && timeout 300 nice -n 19 elpi -I .. -I . -exec rocq "$WORK/rocq/$n.elpi" -- "$stage" 2>/dev/null) |
    sed -n '/^From mathcomp/,/^Proof/p' > "$v"
  if ! grep -q '^Proof' "$v"; then echo "$p none"; continue; fi
  if (ulimit -v 8000000; timeout 600 nice -n 19 rocq compile -Q "$MESON" Meson "$v" > "$v.log" 2>&1)
  then echo "$p ok"; else echo "$p FAIL"; fi
done

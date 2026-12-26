#!/bin/bash
# Proves with Rocq, by the tactic nanoi (MesonNanoI.v), the problems
# proved in a results file of runi.sh, each at the stage that proved it:
# the problem becomes a Rocq lemma over a type T (rocqfo.elpi), nanoi
# searches again inside Rocq, then its first-order proof is rebuilt as a
# Rocq proof term (nanocheck/nanoi-rebuild.elpi) or its propositional
# certificate checked with icheck; no axiom.  TACTIC=nanoi_kripke: the
# tactic nanoi_kripke (MesonNanoIKripke.v) instead, nanoi's certificate
# checked by ficheck (axiom: classic).  One line per problem:
#   path ok|FAIL|none seconds MB closed|axioms:NAMES [cause]
# (none: no Rocq statement; closed|axioms: Print Assumptions of the
# lemma; FAIL: the first error line of Rocq).
# Usage: ./rocqfo.sh LIBRARY_ROOT RESULTS
#   MESON  the meson directory, compiled (default ..)
#   MEM    memory limit of each run in KB (default 4000000)
#   TLIM   seconds per problem (default 300), and 120 s for the Rocq
#          statement: caps for the protection of the machine (a problem
#          stopped by one is FAIL, its first error line empty)
#   TACTIC nanoi (default) or nanoi_kripke
#   WORK   scratch directory (default ~/claudeExp/tptp/work-nanoi-fcheck,
#          ~/claudeExp/tptp/work-nanoi-kripke for nanoi_kripke)
here=$(cd "$(dirname "$0")" && pwd)
TACTIC=${TACTIC:-nanoi}
if [ "$TACTIC" = nanoi ]; then WORK=${WORK:-$HOME/claudeExp/tptp/work-nanoi-fcheck}
else WORK=${WORK:-$HOME/claudeExp/tptp/work-nanoi-kripke}; fi
MESON=${MESON:-$here/..}
MEM=${MEM:-4000000}
TLIM=${TLIM:-300}
. "$here/lib.sh"
root=$(cd "$1" && pwd)
mkdir -p "$WORK/rocqfo"
build_translator
grep ' proved ' "$2" | while read -r p _ _ _ _ stage _; do
  n=$(basename "$p" .p); e=$WORK/rocqfo/$n.elpi; v=$WORK/rocqfo/$(echo "$n" | tr '+.-' '___').v
  translate "$root" "$p" rocqfo > "$e"
  (ulimit -v "$MEM"; cd "$here" && timeout 120 nice -n 19 elpi -I . -exec rocqfo "$e" -- "$stage" "$TACTIC" 2>/dev/null) > "$v"
  if ! grep -q 'Qed\.' "$v"; then echo "$p none"; continue; fi
  echo "Print Assumptions ok." >> "$v"
  if (ulimit -v "$MEM"; /usr/bin/time -f '%e %M' -o "$v.time" timeout "$TLIM" nice -n 19 rocq compile -Q "$MESON" Meson -Q "$MESON/../prep" Prep "$v" > "$v.log" 2>&1)
  then r=ok; cause=; else r=FAIL; cause=$(grep -m1 -A1 '^Error' "$v.log" | tr '\n' ' ' | cut -c1-160); fi
  echo "$p $r $(usage "$v.time") $(assumptions "$v.log") $cause"
done

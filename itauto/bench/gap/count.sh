#!/bin/sh
# count.sh: the counters of Count.v for each goal of goals.txt (iff
# unfolded), with the split of the solver (split0) and the prototype split
# (split1), one line each:
#   name splitV (code, units, decisions, arrow sub-searches, steps, clauses, arrows) seconds
# The counters are exact; the seconds are one run (VM run of the counting
# copy, pinned on CPU 0).  Work files in ~/claudeExp/itauto-gap-work/run-count.
here=$(cd "$(dirname "$0")" && pwd); src=$here/../../src
load=$(cut -d' ' -f1 /proc/loadavg | cut -d. -f1)
if [ "$load" -ge 10 ]; then echo "load $load >= 10, not run"; exit 1; fi
w=$HOME/claudeExp/itauto-gap-work/run-count
mkdir -p "$w" && cp "$here"/Gap.v "$here"/Count.v "$here"/count/*.v "$w" || exit 1
cd "$w" || exit 1
eval "$(opam env --root=/home/thery/opam-rocq.9.1.0 --switch=rocq92-tofix --set-switch)"
ulimit -v 4000000
rocq c -q Gap.v && rocq c -q -w -all -R "$src" ItautoMC Count.v || exit 1
while read fam name; do
  if [ -n "$ONLY" ] && ! echo " $ONLY " | grep -q " $name "; then continue; fi
  nice -n 19 taskset -c 0 rocq c -q -w -all -R "$src" ItautoMC $name.v 2>&1 |
    tr '\n' ' ' | sed 's/@@/\n/g; s/Finished transaction in \([0-9.]*\) secs ([^)]*) *([^)]*)/\1/g; s/%uint63//g; s/  */ /g' |
    grep -v '^ *$' | awk '{ for (i = 1; i <= NF; i++) if ($i ~ /^0x/) { $i = sprintf("%d", strtonum($i)) } ; print }'
  echo
done < "$here"/goals.txt

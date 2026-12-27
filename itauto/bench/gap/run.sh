#!/bin/sh
# run.sh TOOL [N]: each goal of the gap set (goals.txt) by TOOL, one file
# per goal, N runs (default 3), pinned on CPU 0; one line per goal and run:
#   family name times            (or FAIL and the first error line)
# TOOL: mitauto, mitautofix (iff and not unfolded first), phase (the steps of mitauto, each
# time after its label), count (the counters of Count.v) on rocq92-tofix with ../../src; itauto on cyp92.
# ONLY="name1 name2": only these goals.  OPEN=1: the open set of ../ (Goals.v,
# goals.txt, ../mitauto, ../itauto) instead of the gap set.  Work files in
# ~/claudeExp/itauto-gap-work/run-TOOL.  SRC=dir: the mitauto sources (default ../../src).
tool=$1; n=${2:-3}; here=$(cd "$(dirname "$0")" && pwd); src=${SRC:-$here/../../src}
case $tool in
  mitauto|mitautofix|phase|count) sw=rocq92-tofix; args="-R $src ItautoMC" ;;
  itauto) sw=cyp92; args="" ;;
  *) echo "usage: run.sh mitauto|mitautofix|itauto|phase|count [N]"; exit 1 ;;
esac
load=$(cut -d' ' -f1 /proc/loadavg | cut -d. -f1)
if [ "$load" -ge 10 ]; then echo "load $load >= 10, not run"; exit 1; fi
sd=$here; stm=Gap; [ -n "$OPEN" ] && { sd=$here/..; stm=Goals; }
w=$HOME/claudeExp/itauto-gap-work/run-$tool$OPEN
mkdir -p "$w" && cp "$sd"/$stm.v "$sd"/$tool/*.v "$w" || exit 1
cd "$w" || exit 1
eval "$(opam env --root=/home/thery/opam-rocq.9.1.0 --switch=$sw --set-switch)"
ulimit -v 4000000
rocq c -q $stm.v || exit 1
if [ "$tool" = count ]; then cp "$here"/Count.v . && rocq c -q -w -all $args Count.v || exit 1; fi
while read fam name; do
  if [ -n "$ONLY" ] && ! echo " $ONLY " | grep -q " $name "; then continue; fi
  for r in $(seq 1 "$n"); do
    out=$(nice -n 19 taskset -c 0 rocq c -q -w -all $args $name.v 2>&1)
    t=$(echo "$out" | grep -E '^-- |Finished transaction' |
        sed 's/^-- \(.*\)/\1:/; s/Finished transaction in \([0-9.]*\) secs.*/\1/' | tr '\n' ' ')
    case "$out" in
      *rror*) echo "$fam $name FAIL $(echo "$out" | grep -m1 -A1 rror | tr '\n' ' ' | cut -c1-160)" ;;
      *) echo "$fam $name $t" ;;
    esac
  done
done < "$sd"/goals.txt

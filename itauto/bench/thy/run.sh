#!/bin/sh
# run.sh TOOL [SRC]: each goal of the theory set (goals.txt) by TOOL (mitauto
# or itauto), one file per goal, pinned on CPU ${CPU:-9}; one line per goal:
#   family name theory-clauses tactic-seconds Qed-seconds   (or FAIL)
# The theory clauses are the lines printed by [Set Mitauto Trace] (mitauto only;
# a dash for itauto).  mitauto runs on the switch rocq92-tofix with the
# sources SRC (default ../../src), itauto on cyp92.  Work files go to
# ~/claudeExp/itauto-feat-work/thy-TOOL.  SKIP="name ..." skips goals;
# PRE="..." is the prelude Pre.v that every goal file loads (e.g.
# PRE="From ItautoMC Require Export DecZ.", empty by default).
tool=$1; here=$(cd "$(dirname "$0")" && pwd); src=${2:-$here/../../src}
case $tool in
  mitauto) sw=rocq92-tofix; args="-R $src ItautoMC" ;;
  itauto) sw=cyp92; args="" ;;
  *) echo "usage: run.sh mitauto|itauto [SRC]"; exit 1 ;;
esac
load=$(cut -d' ' -f1 /proc/loadavg | cut -d. -f1)
if [ "$load" -ge 10 ]; then echo "load $load >= 10, not run"; exit 1; fi
w=$HOME/claudeExp/itauto-feat-work/thy-$tool
mkdir -p "$w" && cp "$here"/Goals.v "$here"/$tool/*.v "$w" || exit 1
cd "$w" || exit 1
eval "$(opam env --root=/home/thery/opam-rocq.9.1.0 --switch=$sw --set-switch)"
ulimit -v 4000000
printf "%s\n" "$PRE" > Pre.v
rocq c -q Goals.v && rocq c -q $args Pre.v || exit 1
while read fam name tac; do
  if [ -n "$SKIP" ] && echo " $SKIP " | grep -q " $name "; then echo "$fam $name SKIP"; continue; fi
  out=$(nice -n 19 taskset -c ${CPU:-9} rocq c -q -w -all $args $name.v 2>&1)
  t=$(echo "$out" | grep 'Finished transaction' | awk '{print $4}' | tr '\n' ' ')
  n=$(echo "$out" | sed -n '/^== /,$p' | grep -c 'mitauto: theory clause')
  [ $tool = itauto ] && n=-
  case "$out" in *rror*) echo "$fam $name FAIL" ;; *) echo "$fam $name $n $t" ;; esac
done < "$here"/goals.txt

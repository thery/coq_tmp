#!/bin/sh
# run.sh TOOL [SRC]: each goal of the open set (goals.txt) by TOOL (mitauto or
# itauto), one file per goal, pinned on CPU 7; prints one line per goal:
#   family name tactic-seconds Qed-seconds   (or FAIL; SKIP for the goals
# listed in skip-TOOL.txt: itauto on equiv4 ran over 500 s, stopped).
# mitauto runs on the switch rocq92-tofix with the sources SRC (default ../src),
# itauto on cyp92.  Work files go to ~/claudeExp/itauto-work/run-TOOL.
tool=$1; here=$(cd "$(dirname "$0")" && pwd); src=${2:-$here/../src}
case $tool in
  mitauto) sw=rocq92-tofix; args="-R $src ItautoMC" ;;
  itauto) sw=cyp92; args="" ;;
  *) echo "usage: run.sh mitauto|itauto [SRC]"; exit 1 ;;
esac
load=$(cut -d' ' -f1 /proc/loadavg | cut -d. -f1)
if [ "$load" -ge 10 ]; then echo "load $load >= 10, not run"; exit 1; fi
w=$HOME/claudeExp/itauto-work/run-$tool
mkdir -p "$w" && cp "$here"/Goals.v "$here"/$tool/*.v "$w" || exit 1
cd "$w" || exit 1
eval "$(opam env --root=/home/thery/opam-rocq.9.1.0 --switch=$sw --set-switch)"
ulimit -v 4000000
rocq c -q Goals.v || exit 1
while read fam name; do
  if [ -f "$here"/skip-$tool.txt ] && grep -qx "$name" "$here"/skip-$tool.txt; then echo "$fam $name SKIP"; continue; fi
  out=$(nice -n 19 taskset -c 7 rocq c -q -w -all $args $name.v 2>&1)
  t=$(echo "$out" | grep 'Finished transaction' | awk '{print $4}' | tr '\n' ' ')
  case "$out" in *rror*) echo "$fam $name FAIL" ;; *) echo "$fam $name $t" ;; esac
done < "$here"/goals.txt

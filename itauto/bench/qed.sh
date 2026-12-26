#!/bin/sh
# qed.sh [R] [SRC]: where the Qed time of mitauto goes, on the open set.
# For each goal (goals.txt) and variant v of QedProf.v (1: rest, 2: +
# meaning, 3: + solver), one process pinned on CPU $CPU (default 9), R
# rounds (default 3); prints "family name v tactic-s Qed-s" per run.
# Per goal: rest = Qed(1), meaning = Qed(2) - Qed(1), solver = Qed(3) -
# Qed(2).  Work files go to ~/claudeExp/itauto-work/run-qed.
here=$(cd "$(dirname "$0")" && pwd); src=${2:-$here/../src}; cpu=${CPU:-9}
load=$(cut -d' ' -f1 /proc/loadavg | cut -d. -f1)
if [ "$load" -ge 10 ]; then echo "load $load >= 10, not run"; exit 1; fi
w=$HOME/claudeExp/itauto-work/run-qed
mkdir -p "$w" && cp "$here"/Goals.v "$here"/QedProf.v "$w" && cd "$w" || exit 1
eval "$(opam env --root=/home/thery/opam-rocq.9.1.0 --switch=rocq92-tofix --set-switch)"
ulimit -v 4000000
r="-R $src ItautoMC"
rocq c -q Goals.v && rocq c -q -w -all $r QedProf.v || exit 1
while read fam name; do
  for v in 1 2 3; do
    case $v in 3) t=mitauto ;; *) t=mitauto$v ;; esac
    sed -e "s/^From ItautoMC Require Import Tactic\(.*\)\./From ItautoMC Require Import Tactic\1.\nRequire Import QedProf./" \
        -e "s/Time mitauto\([ .]\)/Time $t\1/" "$here"/mitauto/$name.v > ${name}_$v.v
  done
done < "$here"/goals.txt
i=0; while [ $i -lt ${1:-3} ]; do i=$((i+1))
  while read fam name; do for v in 1 2 3; do
    out=$(nice -n 19 taskset -c $cpu rocq c -q -w -all $r ${name}_$v.v 2>&1)
    t=$(echo "$out" | grep 'Finished transaction' | awk '{print $4}' | tr '\n' ' ')
    case "$out" in *rror*) echo "$fam $name $v FAIL" ;; *) echo "$fam $name $v $t" ;; esac
  done; done < "$here"/goals.txt
done

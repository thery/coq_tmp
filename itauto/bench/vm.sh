#!/bin/sh
# vm.sh SRC [proto]: the bare solver of the sources SRC (a src/ directory
# of itauto-mc, built) in the virtual machine on the tables of the open
# set (Tables.v, made by dump.sh), pinned on CPU 7; one line per goal:
#   family name seconds code   (code 0: proved, 2: stuck at a leaf, 3: out of fuel).
# With "proto": the prototypes of Proto.v instead, one column per
# variant (solver, watched literals, binary clauses apart, option queue).
# With "profile": the clause-length profile of each goal (Proto.v profile).
src=$1; mode=$2; here=$(cd "$(dirname "$0")" && pwd)
load=$(cut -d' ' -f1 /proc/loadavg | cut -d. -f1)
if [ "$load" -ge 10 ]; then echo "load $load >= 10, not run"; exit 1; fi
w=$HOME/claudeExp/itauto-work/run-vm; mkdir -p "$w"; cd "$w" || exit 1
eval "$(opam env --root=/home/thery/opam-rocq.9.1.0 --switch=rocq92-tofix --set-switch)"
ulimit -v 4000000
{
  if [ "$mode" = proto ] || [ "$mode" = profile ]; then
    sed -n '/^From/,$p' "$here"/Proto.v
    if [ "$mode" = proto ]; then vs="0 1 2 3"; else vs="p"; fi
  else
    echo "From mathcomp Require Import boot."
    echo "From ItautoMC Require Import Form Lit Num NumInt Solver."
    echo "Module IS := Make IntNum."
    echo "Definition code {T} (r : result T) := match r with Valid [::] => 0 | Valid _ => 1 | Stuck _ => 2 | OutOfFuel => 3 end."
    vs="x"
  fi
  grep -v '^(\* Generated' "$here"/Tables.v
  echo 'Eval vm_compute in code (IS.solve t_ph1 g_ph1).'
  while read fam name; do
    for v in $vs; do
      echo "idtac \"== $fam $name $v\"."
      if [ "$v" = x ]; then echo "Time Eval vm_compute in code (IS.solve t_$name g_$name)."
      elif [ "$v" = p ]; then echo "Eval vm_compute in profile t_$name g_$name."
      else echo "Time Eval vm_compute in code (psolve $v t_$name g_$name)."; fi
    done
  done < "$here"/goals.txt
} | sed 's/^idtac \(.*\)\.$/Goal True. idtac \1. Abort./' > Vm.v
nice -n 19 taskset -c 7 rocq c -q -w -all -R "$src" ItautoMC Vm.v 2>&1 |
  awk '/^==/{printf "%s%s %s %s", (NR>1?"\n":""), $2, $3, ($4=="x"?"":"v" $4 " "); next}
       /= [0-9]/{c=$2; next} /Finished/{printf "%s %s ", $4, c; next} /rror/{print; exit 1}'
echo

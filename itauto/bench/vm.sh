#!/bin/sh
# vm.sh SRC [proto|profile]: the bare solver of the sources SRC (a src/
# directory of itauto-mc, built) in the virtual machine on the tables of
# the open set (Tables.v, made by dump.sh), one process per goal pinned on
# CPU 7, at most LIMIT seconds each (default 300; over it: "over LIMIT s");
# one line per goal:  family name seconds code
#   (code 0: proved, 2: stuck at a leaf, 3: out of fuel).
# proto: the prototypes of Proto.v instead (unproved, against the current
#   solver), five columns: solver, watched literals, binary clauses
#   apart, option queue, binary clauses apart with the false literal
#   checked on a hit.
# profile: the clause-length profile (Proto.v profile): clauses, with 1,
#   2, 3, 4..7, 8+ literals, kept implications.
src=$1; mode=${2:-solve}; limit=${LIMIT:-300}; here=$(cd "$(dirname "$0")" && pwd)
load=$(cut -d' ' -f1 /proc/loadavg | cut -d. -f1)
if [ "$load" -ge 10 ]; then echo "load $load >= 10, not run"; exit 1; fi
w=$HOME/claudeExp/itauto-work/run-vm/$(echo "$src" | tr '/' '_')-$mode
mkdir -p "$w"; cd "$w" || exit 1
eval "$(opam env --root=/home/thery/opam-rocq.9.1.0 --switch=rocq92-tofix --set-switch)"
ulimit -v 4000000
r="-R $src ItautoMC"
{ echo "From mathcomp Require Import boot."; echo "From ItautoMC Require Import Form."
  grep -v '^(\* Generated' "$here"/Tables.v; } > Tables.v
rocq c -q -w -all $r Tables.v || exit 1
if [ "$mode" = solve ]; then
  { echo "From mathcomp Require Import boot."
    echo "From ItautoMC Require Import Form Lit Num NumInt Solver."
    echo "Module IS := Make IntNum."
    echo "Definition code {T} (r : result T) := match r with Valid [::] => 0 | Valid _ => 1 | Stuck _ => 2 | OutOfFuel => 3 end."
    echo "Definition run t g := code (IS.solve t g)."; } > Run.v
else
  { sed -n '/^From/,$p' "$here"/Proto.v
    echo "Definition run t g := code (psolve 0 t g)."; } > Run.v
fi
rocq c -q -w -all $r Run.v || exit 1
while read fam name; do
  if [ "$mode" = proto ]; then vs="0 1 2 3 4"; else vs="x"; fi
  line="$fam $name"
  for v in $vs; do
    { echo "From mathcomp Require Import boot."
      echo "From ItautoMC Require Import Form Lit."
      echo "Require Import Tables Run."
      case $mode in
        solve) echo "Eval vm_compute in run t_ph1 g_ph1."
               echo "Time Eval vm_compute in run t_$name g_$name." ;;
        proto) echo "Eval vm_compute in code (psolve $v t_ph1 g_ph1)."
               echo "Time Eval vm_compute in code (psolve $v t_$name g_$name)." ;;
        profile) echo "Eval vm_compute in profile t_$name g_$name." ;;
      esac; } > G.v
    out=$(timeout $limit nice -n 19 taskset -c 7 rocq c -q -w -all $r G.v 2>&1); st=$?
    if [ $st -eq 124 ]; then line="$line over-${limit}s"; continue; fi
    case $mode in
      profile) line="$line $(echo "$out" | tr -s ' \n' ' ' | sed 's/.*= \[::/[::/; s/ : seq nat//')" ;;
      *) line="$line $(echo "$out" | awk '/= [0-9]/{c=$2; next} /Finished/{printf "%s %s ", $4, c} /rror/{printf "ERROR "}')" ;;
    esac
  done
  echo "$line"
done < "$here"/goals.txt

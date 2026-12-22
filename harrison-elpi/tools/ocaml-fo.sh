#!/bin/sh
# OCaml results and times of a first-order prover on problems of tests/problems.elpi:
# tools/ocaml-fo.sh PROVER TIMEOUT NAME...
cd "$(dirname "$0")/.."
p=$1; t=$2; shift 2
tools/ocaml-run.sh fo >/dev/null 2>&1   # compile once
for n in "$@"; do
  f=$(grep -h "^[a-z-]*problem \"$n\" " ${PROBLEMS:-tests/problems.elpi} | sed 's/^[a-z-]*problem "[^"]*" "//; s/"\.$//; s/\\\\/\\/g')
  r=$(cd ocaml-build && timeout $t nice -n 19 ./drv_fo $p "$f" 2>&1 >/dev/null) || r="timeout $t s"
  echo "$n | $r"
done

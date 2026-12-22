#!/bin/sh
# Coverage of mathcomp boot by meson (bench/boot/BOOT-COVERAGE.md).
# Usage (from meson/):
#   sh bench/boot/run.sh gen             generate bench/boot/lemmas.txt and
#                                        the test files C_<mod>_<k>.v, W_..
#   sh bench/boot/run.sh run MOD [K]     run the test files of module MOD
#                                        (only the K-th with K),
#                                        one at a time, then the proofs of
#                                        the solved attempts (axioms) and
#                                        meson_why on the failures
#   sh bench/boot/run.sh report          tables, from the logs
# Every run is under nice -n 19, ulimit -v 8000000 and the wall-clock limit
# of bench/limited.sh (10 s per goal; a file has at most 3 * N goals, N
# lemmas per file, default 60).
set -e
cd "$(dirname "$0")/../.."
D=bench/boot; mkdir -p $D/log
N=${N:-60}
ROCQ="rocq c -R . Meson -w -notation-overridden"
MODS="Corelib.ssr.ssrbool Corelib.ssr.ssrfun mathcomp.boot.ssrbool
  mathcomp.boot.ssrfun mathcomp.boot.eqtype mathcomp.boot.ssrnat
  mathcomp.boot.seq mathcomp.boot.choice mathcomp.boot.path mathcomp.boot.div
  mathcomp.boot.fintype mathcomp.boot.fingraph mathcomp.boot.tuple
  mathcomp.boot.finfun mathcomp.boot.bigop mathcomp.boot.monoid
  mathcomp.boot.nmodule mathcomp.boot.finset mathcomp.boot.prime
  mathcomp.boot.binomial mathcomp.boot.generic_quotient mathcomp.boot.ssrAC"
limited () { (ulimit -v 8000000; nice -n 19 sh bench/limited.sh "$1" "$2" $D/killed.txt) }
# [runcs FILE LOG]: as limited, but when meson stops the file with an anomaly
# (an error that Fail does not catch), the line is skipped (ANOMALY-SKIP in
# LOG) and the rest of the file is run.
runcs () {
  src=$1; log=$2; cur=$src; : > $log; k=0
  while :; do
    limited $cur $log.part; cat $log.part >> $log
    grep -q Anomaly $log.part || break
    n=$(sed -n 's/^File "[^"]*", line \([0-9]*\),.*/\1/p' $log.part | tail -1)
    [ -n "$n" ] || break
    echo "ANOMALY-SKIP $(sed -n "${n}p" $cur | sed -e 's/.*time "\([^"]*\)".*/\1/' -e 's/.*meson_why "\([^"]*\)".*/\1 why/')" >> $log
    k=$((k + 1)); nxt=$D/log/$(basename $src .v)_r$k.v
    { head -3 $src; tail -n +$((n + 1)) $cur; } > $nxt.tmp; mv $nxt.tmp $nxt; cur=$nxt
  done
  rm -f $log.part
}
# [whys MOD]: meson_why on the lemmas of MOD that no attempt proves
whys () {
  m=$1
  ok=$(cat $D/log/C_${m}_*.log | awk '/^Tactic call/ && $NF == "(success)" { print $3 }' | sort -u)
  for f in $(ls $D/W_${m}_*.v 2>/dev/null); do
    b=$(basename $f .v)
    { head -3 $f; tail -n +4 $f | while IFS= read -r line; do
        l=$(echo "$line" | sed 's/.*meson_why "\([^"]*\)".*/\1/')
        echo "$ok" | grep -qxF "$l" || echo "$line"; done; } > $D/log/$b.v
    runcs $D/log/$b.v $D/log/$b.log
  done
}
case "$1" in
why)
  whys $2
  rm -f $D/*.vo* $D/*.glob $D/log/*.vo* $D/log/*.glob $D/.*.aux $D/log/.*.aux ;;
gen)
  make -s -f Makefile.rocq MesonFO.vo bench/MesonWhy.vo >/dev/null
  $ROCQ $D/BootCov.v > /dev/null
  { echo "From Meson.bench.boot Require Import BootCov."
    for m in $MODS; do echo "Elpi boot_cov \"$m\" $N."; done; } > $D/Gen.v
  $ROCQ $D/Gen.v > $D/gen.log 2>&1
  grep '^B[CR] ' $D/gen.log > $D/lemmas.txt
  rm -f $D/C_*.v $D/W_*.v
  # the module of a line: BC/BR M ..; the test lines CVk/WVk follow the BC
  # line of their lemma
  awk -v D=$D '
    /^BC / { m = $2 ; next }
    /^CV[0-9]+ / { k = substr($1, 3); f = D "/C_" m "_" k ".v"
      if (!(f in seen)) { seen[f] = 1
        print "From Meson Require Import MesonFO.\nFrom mathcomp Require Import all_boot.\nSet Printing Width 1000." > f }
      sub(/^CV[0-9]+ /, ""); print >> f; next }
    /^WV[0-9]+ / { k = substr($1, 3); f = D "/W_" m "_" k ".v"
      if (!(f in seen)) { seen[f] = 1
        print "From Meson Require Import MesonWhy.\nFrom mathcomp Require Import all_boot.\nFrom elpi Require Import elpi." > f }
      sub(/^WV[0-9]+ /, ""); print >> f; next }
  ' $D/gen.log
  ls $D/C_*.v | wc -l ;;
run)
  m=$2
  # RUN MOD K: only the K-th test file of MOD, then the proofs and meson_why
  files=$(ls $D/C_${m}_*.v | sort -t_ -k3 -n); [ -n "$3" ] && files=$D/C_${m}_$3.v
  for f in $files; do
    b=$(basename $f .v)
    runcs $f $D/log/$b.log
  done
  # the proofs of the solved attempts: Qed, axioms
  p=$D/P_$m.v
  { printf "From Meson Require Import MesonFO.\nFrom mathcomp Require Import all_boot.\n"
    cat $D/log/C_${m}_*.log | awk '/^Tactic call/ && $NF == "(success)" { print $3, $4 }' |
    while read l t; do
      case $t in l1) tac="meson";; alone) tac="meson []";;
        lemmas) tac=$(grep -h "time \"$l lemmas\"" $D/C_${m}_*.v | sed 's/.*solve \[\(meson \[.*\]\)\]))) | \]; fail). Abort\./\1/');; esac
      n=$(echo "${l}_$t" | tr '.' '_')
      echo "Lemma $n : ltac:(let t := type of @$l in exact t). Proof. $tac. Qed."
      echo "Goal True. idtac \"AXFOR $l $t\". Abort."
      echo "Print Assumptions $n."
    done; } > $p
  limited $p $D/log/P_$m.log
  whys $m
  rm -f $D/*.vo* $D/*.glob $D/log/*.vo* $D/log/*.glob $D/.*.aux $D/log/.*.aux ;;
pass2)
  # bench/boot/Pass2.v on the lemmas without induction that no attempt
  # proves
  m=$2
  ok=$(cat $D/log/C_${m}_*.log | awk '/^Tactic call/ && $NF == "(success)" { print $3 }' | sort -u)
  { echo "From Meson.bench.boot Require Import Pass2."
    awk -v m=$m '$1 == "BC" && $2 == m && $4 == 0' $D/lemmas.txt | while read _ _ p _ _ _ cs; do
      echo "$ok" | grep -qxF "$p" && continue
      printf "Elpi boot_pass2 \"%s\"" $p; for c in $cs; do printf " \"%s\"" $c; done; echo .
    done; } > $D/log/G2_$m.v
  $ROCQ $D/Pass2.v > /dev/null
  $ROCQ $D/log/G2_$m.v > $D/log/G2_$m.log 2>&1
  rm -f $D/log/P2_${m}_*
  grep '^P2 ' $D/log/G2_$m.log | sed 's/^P2 //' | split -l $((2 * N)) -d - $D/log/P2_${m}_
  for f in $D/log/P2_${m}_*; do
    [ -e "$f" ] || continue
    { printf "From Meson Require Import MesonFO.\nFrom Meson.bench.boot Require Import Pass2.\nFrom mathcomp Require Import all_boot. Set Printing Width 1000.\n"; cat $f; } > $f.v; rm $f
    runcs $f.v ${f}.log
  done
  rm -f $D/*.vo* $D/*.glob $D/log/*.vo* $D/log/*.glob $D/.*.aux $D/log/.*.aux ;;
report)
  sh $D/report.sh ;;
*) echo "usage: see the header of $0"; exit 2 ;;
esac

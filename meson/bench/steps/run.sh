#!/bin/sh
# meson on the steps of long proofs (bench/STEPS.md).
# Usage (from meson/):
#   sh bench/steps/run.sh prep MOD    copy of the source of MOD (S_MOD.v),
#                                     its goal dump (fcc), the facts of its
#                                     long proofs, the probed copies P_MOD_C.v
#                                     (chunks C of about N=120 goals) and
#                                     probes_MOD.txt (steps.ml gen)
#   sh bench/steps/run.sh run MOD C   compile P_MOD_C.v (log log/MOD_C.txt)
#   sh bench/steps/run.sh why MOD IDS meson_why on the goals listed in IDS
#                                     (log log/why_MOD.txt)
#   sh bench/steps/run.sh probes MOD  probes_MOD.txt again only
#   sh bench/steps/run.sh long MOD    the long proofs of MOD
# MOD: a module of mathcomp boot (eqtype, seq, ...) or corelib_ssrbool,
# corelib_ssrfun.  Every run is under nice -n 19, ulimit -v 4000000 and a
# wall-clock limit (fcc: 30 min; probes: 20 s per goal tried + 900 s,
# at most 3300 s).  When meson stops the file with an anomaly (an error
# that Fail does not catch), the probe of that line is removed and the
# file run again (ANOMALY-SKIP in the log).
set -e
cd "$(dirname "$0")/../.."
D=bench/steps; W=$D/work; mkdir -p $W
LIB=$(rocq -where)
src () {
  case $1 in
  corelib_ssrbool) echo $LIB/theories/ssr/ssrbool.v ;;
  corelib_ssrfun) echo $LIB/theories/ssr/ssrfun.v ;;
  *) echo $LIB/user-contrib/mathcomp/boot/$1.v ;;
  esac
}
lim () { (ulimit -v ${VMEM:-4000000}; nice -n 19 timeout -s KILL "$@") }
case "$1" in
prep)
  m=$2; s=$(src $m); b=$(basename $s .v)
  # the copy: meson first; the module's own qualified names point to the
  # copy; Corelib's ssr files require their siblings from Corelib
  { echo "From Meson Require Import MesonFO. Set Printing Width 1000."
    sed -e "s/\b$b\.\([A-Z]\)/S_$m.\1/g" \
        -e 's/^Require Import ssreflect ssrfun\./From Corelib Require Import ssreflect ssrfun./' \
        -e 's/^Require Import ssreflect\./From Corelib Require Import ssreflect./' $s
  } > $W/S_$m.v
  lim 1800 fcc -R .,Meson --plugin=coq-lsp.plugin.goaldump $W/S_$m.v > $W/fcc_$m.log 2>&1 || true
  rm -f $W/S_$m.vo
  if jq -e 'select(.severity==1)' $W/S_$m.diags > /dev/null; then
    echo "errors in the copy of $m:"; jq -c 'select(.severity==1)|[.range.start.line,.message]' $W/S_$m.diags | head
  fi
  ocaml $D/steps.ml ids $W/S_$m.v.json.goaldump | sort -u > $W/ids_$m.txt
  { echo "From Meson.bench.steps Require Import Classify."
    echo "From mathcomp Require Import all_boot."
    printf 'Elpi steps_class'; while read -r x; do printf ' "%s"' "$x"; done < $W/ids_$m.txt; echo .
  } > $W/K_$m.v
  [ -e $D/Classify.vo ] || rocq c -R . Meson -w -notation-overridden $D/Classify.v
  rocq c -R . Meson -w -notation-overridden $W/K_$m.v > $W/facts_$m.txt 2>&1
  ocaml $D/steps.ml gen $m $W/S_$m.v.json.goaldump $W/S_$m.v $W/facts_$m.txt $W/P_$m $D/probes_$m.txt ${N:-120}
  for f in $W/P_${m}_*.v; do sed -i "s/\bS_$m\./$(basename $f .v)./g" $f; done
  echo "$m: $(ocaml $D/steps.ml long $W/S_$m.v.json.goaldump | wc -l) long proofs, $(wc -l < $D/probes_$m.txt) goals, $(ls $W/P_${m}_*.v | wc -l) chunks" ;;
run)
  m=$2; c=$3; f=$W/P_${m}_$c.v; log=$D/log/${m}_$c.txt; mkdir -p $D/log; : > $log
  # start only when the machine is not loaded (1-min load below 10)
  while [ "$(cut -d. -f1 /proc/loadavg)" -ge 10 ]; do sleep 60; done
  n=$(awk -F'\t' -v c=$c '$11 == c' $D/probes_$m.txt | wc -l)
  case $c in r*) n=$(wc -l < $W/rerun_${m}_${c#r}.txt) ;; [0-9]*) ;; *) n=$(wc -l < $W/only_${m}_$c.txt) ;; esac; t=$((20 * n + 900)); [ $t -gt 3300 ] && t=3300
  while :; do
    # watchdog: no output for 600 s (an attempt that its timeout 5 does
    # not stop) ends the run as the wall-clock limit would
    lim $t rocq c -R . Meson -w -notation-overridden $f > $W/run_${m}_$c.part 2>&1 &
    pid=$!
    while kill -0 $pid 2>/dev/null; do
      sleep 20
      if [ $(( $(date +%s) - $(stat -c %Y $W/run_${m}_$c.part) )) -gt 600 ]; then
        pkill -KILL -f "rocq c -R . Meson -w -notation-overridden $f\$" || true
      fi
    done
    wait $pid || echo "EXIT $?" >> $W/run_${m}_$c.part
    grep -E '^Tactic call|Anomaly|^Error|^EXIT' $W/run_${m}_$c.part >> $log || true
    if grep -q '^EXIT 137' $W/run_${m}_$c.part; then
      # killed by the wall-clock limit: an attempt that its timeout 5 did
      # not stop is the one after the last one printed (HANG in the log);
      # run.sh rerun runs the goals left
      last=$(grep '^Tactic call' $W/run_${m}_$c.part | tail -1 | awk '{print $3 " " $4}')
      hang=$(grep -o 'time "[^"]*"' $f | sed 's/time "\(.*\)"/\1/' | awk -v l="$last" 'p { print; exit } $0 == l { p = 1 } l == "" { print; exit }')
      echo "HANG $hang" >> $log
    fi
    grep -q Anomaly $W/run_${m}_$c.part || break
    l=$(sed -n 's/^File "[^"]*", line \([0-9]*\),.*/\1/p' $W/run_${m}_$c.part | tail -1)
    [ -n "$l" ] || break
    # the probe whose attempt stopped the file: drop all the attempts
    # of its line
    echo "ANOMALY-SKIP line $l" >> $log
    sed -E -i "${l}s/Fail \(cut True; \[intros _; once \(time \"[^\"]*\" \(timeout 5 \(solve \[meson( \[[^]]*\])?\]\)\)\) \| \]; fail\)\. //g" $f
  done
  rm -f $W/P_${m}_$c.vo $W/P_${m}_$c.vos $W/P_${m}_$c.vok $W/P_${m}_$c.glob $W/.P_${m}_$c.aux $W/run_${m}_$c.part ;;
probes)
  # probes_MOD.txt again, without the probed copies
  m=$2; ocaml $D/steps.ml gen $m $W/S_$m.v.json.goaldump $W/S_$m.v $W/facts_$m.txt - $D/probes_$m.txt ${N:-120} ;;
why)
  # meson_why on the goals of MOD whose ids are in the file $3 (one run;
  # an anomaly or a timeout ends the run)
  m=$2; f=$W/W_${m}_0.v
  while [ "$(cut -d. -f1 /proc/loadavg)" -ge 10 ]; do sleep 60; done
  STEPS_WHY=$3 ocaml $D/steps.ml gen $m $W/S_$m.v.json.goaldump $W/S_$m.v $W/facts_$m.txt $W/W_$m /dev/null 100000
  sed -i -e "s/\bS_$m\./W_${m}_0./g" -e '1s/^/From Meson Require Import MesonWhy. /' $f
  mkdir -p $D/log; n=$(grep -c "^$m\." $3 || true); t=$((8 * n + 300)); [ $t -gt 3300 ] && t=3300
  lim $t rocq c -R . Meson -w -notation-overridden $f > $W/why_$m.part 2>&1 || echo "EXIT $?" >> $W/why_$m.part
  grep -E '^WHY|Anomaly|^Error|^EXIT' $W/why_$m.part > $D/log/why_$m.txt || true
  rm -f $W/W_${m}_0.vo $W/W_${m}_0.vos $W/W_${m}_0.vok $W/W_${m}_0.glob $W/.W_${m}_0.aux ;;
rerun)
  # the goals of MOD that no log has run (a killed run): P_MOD_rK.v with
  # at most 100 of them, run as chunk rK
  m=$2; k=$3; ids=$W/rerun_${m}_$k.txt
  # done: run (alone attempt printed) or hanging; but not the goals of
  # $D/redo.txt (a timeout with less than 4.5 s of CPU: a loaded machine)
  { cat $D/log/${m}_[0-9]*.txt | awk '/^Tactic call/ && $4 == "alone" { print $3 } /^HANG/ { print $2 }' | grep -vxF -f $D/redo.txt
    cat $D/log/${m}_r*.txt 2>/dev/null | awk '/^Tactic call/ && $4 == "alone" { print $3 } /^HANG/ { print $2 }'; } | sort -u > $W/done_$m.txt
  cut -f1 $D/probes_$m.txt | grep -vxF -f $W/done_$m.txt | head -100 > $ids || true
  echo "$m: $(wc -l < $ids) goals to run again"
  [ -s $ids ] || exit 0
  STEPS_ONLY=$ids ocaml $D/steps.ml gen $m $W/S_$m.v.json.goaldump $W/S_$m.v $W/facts_$m.txt $W/P_${m}_tmp /dev/null 100000
  sed "s/\bS_$m\./P_${m}_r$k./g" $W/P_${m}_tmp_0.v > $W/P_${m}_r$k.v; rm -f $W/P_${m}_tmp_0.v
  exec sh $0 run $m r$k ;;
only)
  # the goals of MOD listed in the file $3 (at most 100 per run), run as
  # chunk $4 (log log/MOD_$4.txt): the sample run again after a change of
  # meson
  m=$2; tag=$4; ids=$W/only_${m}_$tag.txt
  grep "^$m\." $3 | head -100 > $ids || true
  [ -s $ids ] || exit 0
  STEPS_ONLY=$ids ocaml $D/steps.ml gen $m $W/S_$m.v.json.goaldump $W/S_$m.v $W/facts_$m.txt $W/P_${m}_tmp /dev/null 100000
  sed "s/\bS_$m\./P_${m}_$tag./g" $W/P_${m}_tmp_0.v > $W/P_${m}_$tag.v; rm -f $W/P_${m}_tmp_0.v
  exec sh $0 run $m $tag ;;
long)
  ocaml $D/steps.ml long $W/S_$2.v.json.goaldump ;;
*) echo "usage: see the header of $0"; exit 2 ;;
esac

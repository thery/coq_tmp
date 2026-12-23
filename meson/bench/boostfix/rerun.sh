#!/bin/sh
# Rerun of boot-scan lemmas with the current meson (bench/BOOSTFIX.md).
# Usage (from meson/):
#   sh bench/boostfix/rerun.sh TAG LIST     run the attempts of the lemmas of
#                                           the file LIST (one name a line)
#   sh bench/boostfix/rerun.sh list CAUSE   print the lemmas that failed with
#                                           CAUSE in the scan
#   sh bench/boostfix/rerun.sh solved N     print about N lemmas solved by
#                                           the scan (every k-th one)
# The attempts are the lines of the scan's test files (meson, meson [],
# meson [lemmas of the proof], timeout 5), unchanged: SCAN is the scan's
# directory (branch meson-bootscan), default ../coq_tmp-meson-boot/meson/
# bench/boot next to this worktree.  Output: bench/boostfix/out/TAG/res.txt,
# one line per lemma "name status time" (status l1, alone, lemmas or FAIL,
# as in the scan), and ax.txt, the axioms of the proofs found.  JOBS files
# (default 3) at a time, each under nice -n 19, ulimit -v $ULIM (default 8000000) and
# bench/limited.sh.  ONLY=STRING keeps the attempts that contain STRING
# (ONLY=lemmas: the attempts with the lemmas of the proof); TAC=rw_meson
# runs them with rw_meson instead of meson.
D=bench/boostfix
SCAN=${SCAN:-$(cd ../.. && pwd)/coq_tmp-meson-boot/meson/bench/boot}
case "$1" in
list) awk -v c="$2" '$NF == c && $3 == "FAIL" { print $2 }' $SCAN/results.txt; exit 0 ;;
solved) awk '$3 != "FAIL" { print $2 }' $SCAN/results.txt | awk -v n="$2" -v t=$(awk '$3 != "FAIL"' $SCAN/results.txt | wc -l) 'NR % int(t / n) == 0'; exit 0 ;;
esac
T=$1; L=$2; O=$D/out/$T
rm -rf $O; mkdir -p $O
cat $SCAN/C_*.v | grep '^Goal' | grep -F "${ONLY:-(time}" | sed "s/solve \[meson \[/solve [${TAC:-meson} [/" > $O/attempts.txt
N=${N:-40}
split -l $N -d -a 3 "$L" $O/part_
for p in $O/part_*; do
  f=$O/C_$(basename $p).v
  printf "From Meson Require Import MesonFO.\nFrom mathcomp Require Import all_boot.\nSet Printing Width 1000.\n" > $f
  while read l; do grep -F "(time \"$l " $O/attempts.txt; done < $p >> $f
done
ls $O/C_part_*.v | xargs -P ${JOBS:-3} -I F sh -c "ulimit -v ${ULIM:-8000000}; nice -n 19 sh bench/limited.sh F F.log $O/killed.txt"
cat $O/C_*.log | awk '
  /^Tactic call/ { k = $3; t = $4; if ($NF == "(success)" && !(k in st)) { st[k] = t; tm[k] = $7 }; last[k] = $7; seen[k] = 1 }
  END { for (k in seen) print k, (k in st) ? st[k] : "FAIL", (k in st) ? tm[k] : last[k] }' | sort > $O/res.txt
# the proofs found, Qed and axioms
f=$O/P.v
{ printf "From Meson Require Import MesonFO.\nFrom mathcomp Require Import all_boot.\n"
  awk '$2 != "FAIL" { print $1, $2 }' $O/res.txt | while read l t; do
    case $t in l1) tac="meson";; alone) tac="meson []";;
      lemmas) tac=$(grep -F "(time \"$l lemmas\"" $O/attempts.txt | sed 's/.*solve \[\([a-z_]* \[.*\]\)\]))) | \]; fail). Abort\./\1/');; esac
    n=$(echo "${l}_$t" | tr '.' '_')
    echo "Lemma $n : ltac:(let t := type of @$l in exact t). Proof. $tac. Qed."
    echo "Goal True. idtac \"AXFOR $l $t\". Abort."
    echo "Print Assumptions $n."
  done; } > $f
(ulimit -v ${ULIM:-8000000}; nice -n 19 sh bench/limited.sh $f $f.log $O/killed.txt)
awk '/^AXFOR/ { cur = $2; ax[cur] = ""; next }
  /^Closed under the global context/ { ax[cur] = "none"; next }
  /^Axioms:/ { inax = 1; next }
  inax && /^[A-Za-z]/ && / : / { ax[cur] = ax[cur] " " $1; next }
  END { for (k in ax) print k, ax[k] }' $f.log | sort > $O/ax.txt
rm -f $O/*.vo* $O/*.glob $O/.*.aux $O/part_*
echo "$T: $(awk '$2 != "FAIL"' $O/res.txt | wc -l) solved / $(wc -l < $O/res.txt)"

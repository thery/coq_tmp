#!/bin/sh
# Compare the meson results of two runs of bench/run2.sh.
# Usage (from meson/): sh bench/compare2.sh OLD_OUT NEW_OUT
# A problem is solved when meson succeeds in every run of the directory
# (a run killed by bench/limited.sh counts as a failure).
# Prints the solved counts, the problems gained and lost, and the mean
# time of the meson attempts on the problems solved in NEW_OUT.
solved() {
  runs=$(ls $1/run*_*.log | sed 's/.*run\([0-9]*\)_.*/\1/' | sort -u | wc -l)
  awk -v R=$runs '/^Tactic call/ && $4 == "meson" { k = $3; n[k]++; if ($NF == "(success)") ok[k]++ }
       END { for (k in ok) if (ok[k] == n[k] && n[k] >= R) print k }' $1/run*_*.log | sort
}
D=$(mktemp -d)
solved $1 > $D/old
solved $2 > $D/new
echo "solved: $(wc -l < $D/old) -> $(wc -l < $D/new)"
echo "gained: $(comm -13 $D/old $D/new | tr '\n' ' ')"
echo "lost: $(comm -23 $D/old $D/new | tr '\n' ' ')"
awk 'FNR == NR { s[$1] = 1; next }
     /^Tactic call/ && $4 == "meson" && ($3 in s) { t += $7; n++ }
     END { if (n) printf "mean time of the solved attempts: %.3f s (%d attempts)\n", t / n, n }' \
  $D/new $2/run*_*.log
rm -rf $D

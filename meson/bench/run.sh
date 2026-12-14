#!/bin/sh
# Rerun the benchmark and print a Markdown table.
# Usage (from meson/): sh bench/run.sh
# Each attempt: intros, then the tactic under a 10 s timeout.
set -e
cd "$(dirname "$0")/.."
make -s >/dev/null 2>&1
PROBLEMS="p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17
          m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11"
OUT=bench/_out
mkdir -p $OUT
# [attempts H T N] : a file with header H trying the tactic T on all the
# problems, the column is named N.
attempts () {
  echo "$1"
  for p in $PROBLEMS; do
    echo "Goal $p. Proof. unfold $p. intros."
    echo "try (time \"$p $3\" (timeout 10 (solve [$2]))). Abort."
  done
}
# Without Classical_Prop: tauto, intuition and firstorder are intuitionistic.
{ attempts "From Meson Require Import Problems." tauto tauto
  attempts "" intuition intuition
  attempts "" firstorder firstorder
} > $OUT/Run0.v
# With Classical_Prop loaded (by Meson), tauto is classical.
{ attempts "From Meson Require Import Meson Problems." tauto tauto+classic
  attempts "" meson meson
} > $OUT/Run1.v
TACTICS="tauto intuition firstorder tauto+classic meson"
{ rocq c -R . Meson $OUT/Run0.v; rocq c -R . Meson $OUT/Run1.v; } > $OUT/run.log 2>&1
rocq c -R . Meson bench/MesonProofs.v > $OUT/proofs.log 2>&1
awk -v tactics="$TACTICS" -v problems="$(echo $PROBLEMS)" '
  FILENAME ~ /run.log/ && /^Tactic call/ {
    # Tactic call <p> <t> ran for <s> secs (...) (success|failure)
    st = ($NF == "(success)") ? "ok" : "FAIL"
    res[$3 " " $4] = st " " $7
    next }
  FILENAME ~ /proofs.log/ && /^Finished transaction/ { qed = $4; next }
  FILENAME ~ /proofs.log/ && /^Axioms:/ { ax = ""; inax = 1; next }
  FILENAME ~ /proofs.log/ && inax && /^[A-Za-z]/ {
    if ($1 == "CERT") { inax = 0; sub("_meson", "", $2)
      cert[$2] = $3; qedt[$2] = qed; axs[$2] = ax; next }
    split($0, a, " "); ax = ax (ax == "" ? "" : ", ") a[1]; next }
  END {
    n = split(tactics, ts, " ")
    printf "| problem |"; for (i = 1; i <= n; i++) printf " %s |", ts[i]
    print " meson Qed | cert size | axioms |"
    printf "|---|"; for (i = 1; i <= n + 3; i++) printf "---|"; print ""
    np = split(problems, ps, " ")
    for (j = 1; j <= np; j++) { p = ps[j]; printf "| %s |", p
      for (i = 1; i <= n; i++) { r = res[p " " ts[i]]; if (r == "") r = "?"
        printf " %s |", r }
      printf " %s | %s | %s |\n", qedt[p], cert[p], axs[p] } }
' $OUT/run.log $OUT/proofs.log

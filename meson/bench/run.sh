#!/bin/sh
# Rerun the benchmark and print Markdown tables (times are medians).
# Usage (from meson/): sh bench/run.sh        (RUNS=1 sh bench/run.sh: one run)
# Each attempt: intros, then the tactic under a 10 s timeout.  Then every
# solved problem is proved again in a lemma, for the time of its Qed and
# the size of its proof term (bench/TermSize.v); meson's lemmas are in
# bench/MesonProofs.v.
set -e
cd "$(dirname "$0")/.."
make -s >/dev/null 2>&1
RUNS=${RUNS:-3}
PROBLEMS="p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17
          m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11"
TACTICS="tauto intuition firstorder tauto+classic meson"
OUT=bench/_out
mkdir -p $OUT
rm -f $OUT/run*.log $OUT/proofs*.log
# [attempts H T N] : a file with header H trying the tactic T on all the
# problems, the column is named N.
attempts () {
  echo "$1"
  for p in $PROBLEMS; do
    echo "Goal $p. Proof. unfold $p. intros."
    echo "try (time \"$p $3\" (timeout 10 (solve [$2]))). Abort."
  done
}
# [proofs H T N] : a file with header H proving with the tactic T the
# problems it solved in the first run (column N), as lemmas p_N.
proofs () {
  echo "$1"
  for p in $PROBLEMS; do
    if grep -q "^Tactic call $p $3 .*(success)" $OUT/run1.log; then
      n=$(echo "${p}_$3" | tr + _)
      echo "Lemma $n : $p. Proof. unfold $p. intros. timeout 10 (solve [$2]). Time Qed."
      echo "Elpi term_size \"$n\"."
    fi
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
r=1
while [ $r -le $RUNS ]; do
  { rocq c -R . Meson $OUT/Run0.v; rocq c -R . Meson $OUT/Run1.v; } > $OUT/run$r.log 2>&1
  if [ $r -eq 1 ]; then
    { proofs "From Meson Require Import TermSize Problems." tauto tauto
      proofs "" intuition intuition
      proofs "" firstorder firstorder
    } > $OUT/Proofs0.v
    proofs "From Meson Require Import TermSize Meson Problems." tauto tauto+classic \
      > $OUT/Proofs1.v
  fi
  { rocq c -R . Meson $OUT/Proofs0.v; rocq c -R . Meson $OUT/Proofs1.v
    rocq c -R . Meson bench/MesonProofs.v; } > $OUT/proofs$r.log 2>&1
  r=$((r + 1))
done
awk -v tactics="$TACTICS" -v problems="$(echo $PROBLEMS)" '
  function median(s,   a, n, i, j, t) {
    n = split(s, a, " ")
    for (i = 2; i <= n; i++) for (j = i; j > 1 && a[j-1] + 0 > a[j] + 0; j--) {
      t = a[j]; a[j] = a[j-1]; a[j-1] = t }
    return a[int((n + 1) / 2)] }
  function header(title,   i) {
    print "\n" title "\n"
    printf "| problem |"; for (i = 1; i <= n; i++) printf " %s |", ts[i]; print ""
    printf "|---|"; for (i = 1; i <= n; i++) printf "---|"; print "" }
  FNR == 1 { inax = 0 }
  FILENAME ~ /run[0-9]+.log/ && /^Tactic call/ {
    # Tactic call <p> <t> ran for <s> secs (...) (success|failure)
    k = $3 " " $4; st = ($NF == "(success)") ? "ok" : "FAIL"
    if (k in res && res[k] != st) res[k] = "mixed"; else res[k] = st
    tm[k] = tm[k] " " $7; next }
  FILENAME ~ /proofs/ && /^Finished transaction/ { qed = $4; next }
  FILENAME ~ /proofs/ && /^SIZE/ {
    # SIZE <p>_<t> <n>, the "+" of <t> written "_"
    k = $2; sub("_", " ", k); sub("_classic", "+classic", k)
    qt[k] = qt[k] " " qed; sz[k] = $3; next }
  FILENAME ~ /proofs/ && /^Axioms:/ { ax = ""; inax = 1; next }
  FILENAME ~ /proofs/ && /^CERT/ { inax = 0; p = $2; sub("_meson", "", p)
    cert[p] = $3; ncl[p] = $5; axs[p] = ax; next }
  FILENAME ~ /proofs/ && inax && /^[A-Za-z]/ {
    split($0, a, " "); ax = ax (ax == "" ? "" : ", ") a[1]; next }
  END {
    n = split(tactics, ts, " "); np = split(problems, ps, " ")
    header("Attempts (status, median time):")
    for (j = 1; j <= np; j++) { p = ps[j]; printf "| %s |", p
      for (i = 1; i <= n; i++) { k = p " " ts[i]
        printf " %s |", (k in res) ? res[k] " " median(tm[k]) : "?" }
      print "" }
    header("Qed (median time):")
    for (j = 1; j <= np; j++) { p = ps[j]; printf "| %s |", p
      for (i = 1; i <= n; i++) { k = p " " ts[i]
        printf " %s |", (k in qt) ? median(qt[k]) : "-" }
      print "" }
    header("Proof term size (nodes):")
    for (j = 1; j <= np; j++) { p = ps[j]; printf "| %s |", p
      for (i = 1; i <= n; i++) { k = p " " ts[i]
        printf " %s |", (k in sz) ? sz[k] : "-" }
      print "" }
    print "\nmeson:\n"
    print "| problem | clauses | cert size | axioms |"
    print "|---|---|---|---|"
    for (j = 1; j <= np; j++) { p = ps[j]
      printf "| %s | %s | %s | %s |\n", p, ncl[p], cert[p], axs[p] } }
' $OUT/run*.log $OUT/proofs*.log

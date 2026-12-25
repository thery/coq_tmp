#!/bin/sh
# Rerun the benchmark and print Markdown tables (times are medians).
# Usage (from meson/): sh bench/run.sh        (RUNS=1 sh bench/run.sh: one run;
#   TACTICS="meson" sh bench/run.sh: only some of the tactics, among tauto
#   intuition firstorder tauto+classic btauto meson splitN; the column splitN
#   is meson_split N)
# The problems are the definitions of bench/Problems.v, bench/Metis.v and
# bench/Boot.v (families from the names: metis_, boot_, bool_, p, others
# mathcomp).  Each attempt: intros, then the tactic under a 10 s
# timeout.  Then every solved problem is proved again in a lemma, for the
# time of its Qed, the size of its proof term (bench/TermSize.v) and its
# axioms; for meson also the size of the certificate and the number of
# clauses (bench/MesonInfo.v).
set -e
cd "$(dirname "$0")/.."
make -s >/dev/null 2>&1
RUNS=${RUNS:-3}
PROBLEMS=$(sed -n 's/^\(([*] [^*]* [*]) \)\{0,1\}Definition \([^ ]*\) .*/\2/p' \
  bench/Problems.v bench/Metis.v bench/Boot.v)
TACTICS=${TACTICS:-"tauto intuition firstorder tauto+classic btauto meson"}
OUT=bench/_out
IMPORTS="Problems Metis Boot"
mkdir -p $OUT
rm -f $OUT/*.v $OUT/run*.log $OUT/proofs*.log
# [attempts T N] : trying the tactic T on all the problems, column N.
attempts () {
  for p in $PROBLEMS; do
    echo "Goal $p. Proof. unfold $p. intros."
    echo "try (time \"$p $2\" (timeout 10 (solve [$1]))). Abort."
  done
}
# [proofs T N] : proving with the tactic T the problems it solved in the
# first run (column N), as lemmas p_N.
proofs () {
  for p in $PROBLEMS; do
    if grep -q "^Tactic call $p $2 .*(success)" $OUT/run1.log; then
      n=$(echo "${p}_$2" | tr + _)
      echo "Lemma $n : $p. Proof. unfold $p. intros. timeout 10 (solve [$1]). Time Qed."
      echo "Print Assumptions $n."
      echo "Elpi term_size \"$n\"."
      if [ "$2" = meson ]; then echo "Elpi meson_info \"$n\"."; fi
    fi
  done
}
# Without Classical_Prop (file 0), tauto, intuition and firstorder are
# intuitionistic (btauto, for boolean equalities, is there too);
# tauto+classic is tauto with Classical_Prop loaded (by Meson, file 1), it
# is then classical.
tactic () { case $1 in tauto+classic) echo tauto;; btauto) echo "unfold is_true; btauto";;
  split*) echo "meson_split ${1#split}";; *) echo $1;; esac; }
file () { case $1 in tauto|intuition|firstorder|btauto) echo 0;; *) echo 1;; esac; }
for t in $TACTICS; do
  f=$OUT/Run$(file $t).v
  [ -f $f ] || if [ $(file $t) = 0 ]; then
      echo "From Stdlib Require Import Btauto. From Meson Require Import TermSize $IMPORTS. Set Printing Width 1000." > $f
    else echo "From Stdlib Require Import Btauto. From Meson Require Import TermSize MesonInfo Meson $IMPORTS. Set Printing Width 1000." > $f; fi
  attempts "$(tactic $t)" $t >> $f
done
r=1
while [ $r -le $RUNS ]; do
  for f in $OUT/Run*.v; do rocq c -R . Meson $f; done > $OUT/run$r.log 2>&1
  if [ $r -eq 1 ]; then
    for t in $TACTICS; do
      f=$OUT/Proofs$(file $t).v
      [ -f $f ] || head -1 $OUT/Run$(file $t).v > $f
      proofs "$(tactic $t)" $t >> $f
    done
  fi
  for f in $OUT/Proofs*.v; do rocq c -R . Meson $f; done > $OUT/proofs$r.log 2>&1
  r=$((r + 1))
done
awk -v tactics="$TACTICS" -v problems="$(echo $PROBLEMS)" '
  function median(s,   a, n, i, j, t) {
    n = split(s, a, " ")
    for (i = 2; i <= n; i++) for (j = i; j > 1 && a[j-1] + 0 > a[j] + 0; j--) {
      t = a[j]; a[j] = a[j-1]; a[j-1] = t }
    return a[int((n + 1) / 2)] }
  function family(p) {
    if (p ~ /^metis_/) return "Metis"; if (p ~ /^boot_/) return "boot"
    if (p ~ /^bool_/) return "bool"
    if (p ~ /^p/) return "Pelletier"; return "mathcomp" }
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
  FILENAME ~ /proofs/ && /^Axioms:/ { ax = ""; inax = 1; next }
  FILENAME ~ /proofs/ && /^Closed under the global context/ { ax = "none"; next }
  FILENAME ~ /proofs/ && /^SIZE/ {
    # SIZE <p>_<t> <n>, the "+" of <t> written "_"
    inax = 0; k = $2; sub("_classic$", "+classic", k)
    i = match(k, /_[a-z0-9+]*$/); k = substr(k, 1, i - 1) " " substr(k, i + 1)
    qt[k] = qt[k] " " qed; sz[k] = $3; axs[k] = ax; next }
  FILENAME ~ /proofs/ && inax && /^[A-Za-z]/ {
    split($0, a, " "); ax = ax (ax == "" ? "" : ", ") a[1]; next }
  FILENAME ~ /proofs/ && /^CERT/ { p = $2; sub("_meson$", "", p)
    cert[p] = $3; ncl[p] = $5; next }
  END {
    n = split(tactics, ts, " "); np = split(problems, ps, " ")
    nf = split("Pelletier mathcomp Metis boot bool", fs, " ")
    print "\nSummary (solved / problems, total time of the attempts, median time of the solved ones):\n"
    printf "| family |"; for (i = 1; i <= n; i++) printf " %s |", ts[i]; print ""
    printf "|---|"; for (i = 1; i <= n; i++) printf "---|"; print ""
    for (f = 1; f <= nf; f++) { printf "| %s |", fs[f]
      for (i = 1; i <= n; i++) { ok = 0; tot = 0; nfp = 0; sol = ""
        for (j = 1; j <= np; j++) if (family(ps[j]) == fs[f]) { k = ps[j] " " ts[i]
          nfp++; t = median(tm[k]); tot += t
          if (res[k] == "ok") { ok++; sol = sol " " t } }
        printf " %d/%d, %.2f s, %s |", ok, nfp, tot, (ok ? median(sol) : "-") }
      print "" }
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
    header("Axioms:")
    for (j = 1; j <= np; j++) { p = ps[j]; printf "| %s |", p
      for (i = 1; i <= n; i++) { k = p " " ts[i]
        printf " %s |", (k in axs) ? axs[k] : "-" }
      print "" }
    print "\nmeson:\n"
    print "| problem | clauses | cert size |"
    print "|---|---|---|"
    for (j = 1; j <= np; j++) { p = ps[j]
      printf "| %s | %s | %s |\n", p, ncl[p], cert[p] } }
' $OUT/run*.log $OUT/proofs*.log

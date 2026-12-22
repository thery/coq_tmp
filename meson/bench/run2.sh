#!/bin/sh
# The level-2 bench: the lemmas of bench/LEVEL2.md, each proved from the
# lemmas its proof cites, by meson [..] and by firstorder using ..
# (bench/level2bench.ml).  Prints Markdown tables (times are medians).
# Usage (from meson/): sh bench/run2.sh   (RUNS=1: one run; T=5: timeout
#   of each attempt in seconds; JOBS=4: files run in parallel;
#   REPORT_ONLY=1: only the tables, from the last run; OUT=dir: output
#   directory, default bench/_out2; MESON_OPTS: Rocq commands put at the
#   top of every file, for example
#   MESON_OPTS='Set Meson Unfold "none". Unset Meson Views.';
#   MD=file: the table of problems, default bench/LEVEL2.md; MC_REQUIRE:
#   the mathcomp libraries loaded, default all_boot, for example
#   MD=bench/LEVEL2H.md MC_REQUIRE="all_boot all_fingroup all_algebra";
#   METIS=problems.sml: the first-order problems of Metis instead
#   (bench/metis2rocq.ml gen, the classes CLASSES, default a: meson []
#   and firstorder, no firstorder+core, no MesonWhy);
#   PROOFS=0: no replay of the proofs nor MesonWhy (only the success
#   columns); FIRSTORDER=0: no firstorder attempts.  Each attempt is
#   [Fail (cut True; [intros _; once (time ..) | ]; fail)] (the goal is not
#   rebuilt: [assert G] dropped a cast of the statement of val_inj):
#   an error that [try] does not catch cannot stop the file.)
set -e
cd "$(dirname "$0")/.."
make -s >/dev/null 2>&1
RUNS=${RUNS:-3}; T=${T:-5}; JOBS=${JOBS:-4}
OUT=${OUT:-bench/_out2}
MD=${MD:-bench/LEVEL2.md}
ROCQ="rocq c -R . Meson -w -notation-overridden"
if [ -z "$REPORT_ONLY" ]; then
mkdir -p $OUT
rm -f $OUT/*.v $OUT/*.log $OUT/killed.txt
if [ -n "$METIS" ]; then
  ocaml bench/metis2rocq.ml gen $METIS ${CLASSES:-a} $T $OUT
else
ocaml bench/level2bench.ml resolve $MD > $OUT/Resolve.v
$ROCQ $OUT/Resolve.v > $OUT/Resolve.log 2>&1
ocaml bench/level2bench.ml insts $MD $OUT/Resolve.log > $OUT/Inst.v
$ROCQ $OUT/Inst.v > $OUT/Inst.log 2>&1
ocaml bench/level2bench.ml gen $MD $OUT/Resolve.log $OUT/Inst.log $T $OUT
fi
if [ -n "$MESON_OPTS" ]; then
  for f in $OUT/L2_*.v; do sed -i "2a $MESON_OPTS" $f; done
fi
FILES=$(ls $OUT/L2_*.v | sed 's/.*L2_\(.*\)\.v/\1/')
r=1
while [ $r -le $RUNS ]; do
  echo "$FILES" | xargs -P $JOBS -I F sh bench/limited.sh $OUT/L2_F.v $OUT/run${r}_F.log $OUT/killed.txt
  r=$((r + 1))
done
if [ "${PROOFS:-1}" != 0 ]; then
# The proofs of the problems solved in the first run, for the time of
# Qed, the size of the proof term, the axioms and, for meson, the
# number of instances and the size of the certificate.
cat $OUT/run1_*.log > $OUT/solved.log
for f in $FILES; do
  awk -v T=$T '
    FILENAME ~ /solved.log/ { if ($0 ~ /^Tactic call/ && $NF == "(success)") ok[$3 " " $4] = 1; next }
    FNR <= 3 || /^Set / { print; next }
    /^Goal / { g = $0; next }
    { match($0, /time "[^"]*"/); k = substr($0, RSTART + 6, RLENGTH - 7)
      if (!(k in ok)) next
      split(k, a, " "); n = a[1] "_" a[2]; gsub(/[.+]/, "_", n)
      s = g; sub(/^Goal /, "", s); sub(/\.$/, "", s)
      t = $0; sub(/.*\(timeout/, "timeout", t); sub(/\)\) \| \]; fail\)\. Abort\.$/, "", t)
      print "Lemma " n " : " s ". Proof. " t ". Time Qed."
      print "Print Assumptions " n "."
      print "Elpi term_size \"" n "\"."
      if (a[2] == "meson") print "Elpi meson_fo_info \"" n "\"." }
  ' $OUT/solved.log $OUT/L2_$f.v |
    sed '1s/^/From Meson Require Import TermSize MesonFOInfo.\n/' > $OUT/P2_$f.v
done
echo "$FILES" | xargs -P $JOBS -I F sh bench/limited.sh $OUT/P2_F.v $OUT/proofs_F.log $OUT/killed.txt
# The coarse reason of each failure of meson (bench/MesonWhy.v).
if [ -z "$METIS" ]; then
ls $OUT/W2_*.v | xargs -P $JOBS -I F sh bench/limited.sh F F.log $OUT/killed.txt
cat $OUT/W2_*.v.log > $OUT/why.log
fi
fi
fi
FILES=$(ls $OUT/L2_*.v | sed 's/.*L2_\(.*\)\.v/\1/')
awk -v files="$FILES" -v T=$T '
  function median(s,   a, n, i, j, t) {
    n = split(s, a, " "); if (n == 0) return "-"
    for (i = 2; i <= n; i++) for (j = i; j > 1 && a[j-1] + 0 > a[j] + 0; j--) {
      t = a[j]; a[j] = a[j-1]; a[j-1] = t }
    return a[int((n + 1) / 2)] }
  FNR == 1 { inax = 0 }
  FILENAME ~ /run[0-9]+_/ && /^Tactic call/ {
    k = $3 " " $4; st = ($NF == "(success)") ? "ok" : "FAIL"
    if (k in res && res[k] != st) res[k] = "mixed"; else res[k] = st
    tm[k] = tm[k] " " $7; split($3, a, "."); fam[$3] = a[1]; next }
  FILENAME ~ /proofs/ && /^Finished transaction/ { qed = $4; next }
  FILENAME ~ /proofs/ && /^Axioms:/ { ax = ""; inax = 1; next }
  FILENAME ~ /proofs/ && /^Closed under the global context/ { ax = "none"; next }
  FILENAME ~ /proofs/ && /^SIZE/ { inax = 0; sz[$2] = $3; qt[$2] = qed; axs[$2] = ax; next }
  FILENAME ~ /proofs/ && inax && /^[A-Za-z]/ { split($0, a, " "); ax = ax (ax == "" ? "" : ", ") a[1]; next }
  FILENAME ~ /proofs/ && /^FOCERT/ { ni[$2] = $3; cs[$2] = $4; ncl[$2] = $6; next }
  FILENAME ~ /why.log/ && /^WHY/ { w = $3; for (i = 4; i <= NF; i++) w = w " " $i; why[$2] = w; next }
  END {
    n = split(files, fs, " ")
    print "| file | problems | meson | firstorder | firstorder+core | both | meson only | firstorder only | meson time | firstorder time | meson instances | meson cert size |"
    print "|---|---|---|---|---|---|---|---|---|---|---|---|"
    for (f = 1; f <= n; f++) { np = 0; m = 0; fo = 0; fc = 0; b = 0; mo = 0; fon = 0; mt = ""; ft = ""; is = ""; c = ""
      for (p in fam) if (fam[p] == fs[f]) { np++
        km = p " meson"; kf = p " firstorder"; nm = p "_meson"; gsub(/\./, "_", nm)
        if (res[km] == "ok") { m++; mt = mt " " median(tm[km]); is = is " " ni[nm]; c = c " " cs[nm] }
        if (res[kf] == "ok") { fo++; ft = ft " " median(tm[kf]) }
        if (res[p " firstorder+core"] == "ok") fc++
        if (res[km] == "ok" && res[kf] == "ok") b++
        if (res[km] == "ok" && res[kf] != "ok") mo++
        if (res[km] != "ok" && res[kf] == "ok") fon++ }
      T1 += np; T2 += m; T3 += fo; T7 += fc; T4 += b; T5 += mo; T6 += fon
      printf "| %s | %d | %d | %d | %d | %d | %d | %d | %s | %s | %s | %s |\n", fs[f], np, m, fo, fc, b, mo, fon, median(mt), median(ft), median(is), median(c) }
    printf "| total | %d | %d | %d | %d | %d | %d | %d | | | | |\n", T1, T2, T3, T7, T4, T5, T6
    print "\nSolved problems (median time of the attempt, Qed, proof term size, axioms; meson: instances, certificate nodes, clauses):\n"
    print "| problem | tactic | time | Qed | term size | axioms | instances | cert | clauses |"
    print "|---|---|---|---|---|---|---|---|---|"
    for (k in res) if (res[k] == "ok" || res[k] == "mixed") { split(k, a, " "); nm = a[1] "_" a[2]; gsub(/[.+]/, "_", nm)
      printf "| %s | %s%s | %s | %s | %s | %s | %s | %s | %s |\n", a[1], a[2], (res[k] == "mixed" ? " (mixed)" : ""), median(tm[k]), qt[nm], sz[nm], axs[nm], ni[nm], cs[nm], ncl[nm] | "sort" }
    close("sort")
    print "\nFailures of meson, coarse reason (bench/MesonWhy.v), per file:\n"
    nc = split("connected conversion view hidden_forall bool equation other not_Prop unclassified", cl, " ")
    printf "| file |"; for (c = 1; c <= nc; c++) printf " %s |", cl[c]; print " of which timeouts |"
    printf "|---|"; for (c = 1; c <= nc; c++) printf "---|"; print "---|"
    for (k in res) if (res[k] != "ok" && k ~ / meson$/) { split(k, a, " "); w = why[a[1]]
      if (w ~ /^other/) w = "other"; if (w == "" || w == "why-timeout") w = "unclassified"; sub(/ /, "_", w)
      if (median(tm[k]) + 0 >= T - 0.1) { nto[fam[a[1]]]++; nto["total"]++ }
      cnt[fam[a[1]] " " w]++; cnt["total " w]++ }
    for (f = 1; f <= n + 1; f++) { ff = (f <= n) ? fs[f] : "total"; printf "| %s |", ff
      for (c = 1; c <= nc; c++) printf " %d |", cnt[ff " " cl[c]]; printf " %d |\n", nto[ff] }
    print "\nFailures of meson (median time, reason):\n"
    for (k in res) if (res[k] != "ok" && k ~ / meson$/) { split(k, a, " "); printf "%s %s %s\n", a[1], median(tm[k]), why[a[1]] | "sort" }
  }
' $OUT/run*_*.log $(ls $OUT/proofs_*.log $OUT/why.log 2>/dev/null)
if [ -s $OUT/killed.txt ]; then
  echo
  echo "Files killed by the wall-clock limit of bench/limited.sh (failures of the tool):"
  echo
  sed 's/^/- /' $OUT/killed.txt
fi

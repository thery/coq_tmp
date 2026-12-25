#!/bin/sh
# Tables of bench/boot/BOOT-COVERAGE.md from bench/boot/lemmas.txt and the
# logs of bench/boot/run.sh (from meson/: sh bench/boot/run.sh report).
# Also writes bench/boot/results.txt: one line per lemma,
#   module lemma status time axioms cause
# status: l1 / alone / lemmas (the first attempt that succeeds, in this
# order) or FAIL; time: of that attempt (FAIL: of the lemmas attempt, or
# of alone when no lemma is cited); cause: of a failure (header of
# BOOT-COVERAGE.md).
cd "$(dirname "$0")"
cat lemmas.txt shapes.txt log/C_*.log log/P_*.log log/W_*.log log/P2_*.log 2>/dev/null | awk -v T=5 '
  function median(s,   a, n, i, j, t) {
    n = split(s, a, " "); if (n == 0) return "-"
    for (i = 2; i <= n; i++) for (j = i; j > 1 && a[j-1] + 0 > a[j] + 0; j--) {
      t = a[j]; a[j] = a[j-1]; a[j-1] = t }
    return a[int((n + 1) / 2)] }
  /^BC / { mod[$3] = $2; ind[$3] = $4; fe[$3] = $5; nc[$3] = $6; order[++nl] = $3
    if (!($2 in seenm)) { seenm[$2] = 1; mods[++nm] = $2 }; next }
  /^BR / { views[$2]++; next }
  /^SH / { shp[$2] = $3; next }
  /^ANOMALY-SKIP / { if ($3 == "why") whyanom[$2] = 1; else anom[$2] = 1; next }
  /^P2 / { next }
  /^Tactic call/ { k = $3 " " $4; ok[k] = ($NF == "(success)"); tm[k] = $7; ran[$3] = 1; next }
  /^AXFOR / { cur = $2 " " $3; ax[cur] = ""; next }
  /^Closed under the global context/ { if (cur != "") ax[cur] = "none"; cur = ""; next }
  /^Axioms:/ { inax = 1; next }
  inax && /^[A-Za-z]/ && / : / { split($0, aa, " "); ax[cur] = ax[cur] (ax[cur] == "" ? "" : ",") aa[1]; next }
  inax && /^AXFOR/ { inax = 0 }
  /^WHY / { w = $3; for (i = 4; i <= NF; i++) w = w "_" $i; why[$2] = w; next }
  END {
    for (i = 1; i <= nl; i++) { p = order[i]; m = mod[p]
      if (!(p in ran)) continue
      st = "FAIL"; t = ""
      if (ok[p " l1"]) { st = "l1" } else if (ok[p " alone"]) { st = "alone" } else if (ok[p " lemmas"]) { st = "lemmas" }
      if (st != "FAIL") t = tm[p " " st]; else t = (nc[p] > 0) ? tm[p " lemmas"] : tm[p " alone"]
      a = (st != "FAIL") ? ax[p " " st] : "-"; if (a == "") a = "?"
      if (a ~ /classic/) a = "classic"
      insc = (ind[p] == 0 && nc[p] > 0)
      c = "-"
      if (st == "FAIL") {
        if (p in anom) c = "anomaly"
        else if (ind[p] == 1) c = "induction"
        else if (nc[p] == 0) c = "no_lemma_cited"
        else if (t + 0 >= T - 0.1) c = "timeout"
        else if (fe[p] == 1) c = "forall_exists"
        else if (nc[p] > 8) c = "many_lemmas"
        else { w = why[p]; if (w == "" || w == "why-timeout") w = "unclassified"; c = w } }
      printf "%s %s %s %s %s %s\n", m, p, st, t, a, c > "results.txt"
      N[m]++; if (insc) S[m]++
      if (st == "l1" || st == "alone") { A[m]++; if (insc) AS[m]++ }
      if (st != "FAIL") { W[m]++; if (insc) WS[m]++; TT[m] = TT[m] " " t; if (a == "none") AN[m]++; else if (a == "classic") AC[m]++; else AO[m]++ }
      cg = c; sub(/^other\(.*/, "other", cg)
      if (st == "FAIL" && ind[p] == 0) { g1 = ok[p " noschema"]; g2 = ok[p " idP"]; g3 = ok[p " hypview"]; g4 = ok[p " beqiff"]; if (g1) G1[m]++; if (g2) G2[m]++; if (g3) G3[m]++; if (g4) G4[m]++; if (g1 || g2 || g3 || g4) { G[m]++; GC[cg]++; if (insc) GS++ } }
      if (insc) { SHN[shp[p]]++; if (st != "FAIL") SHS[shp[p]]++ }
      if (st == "FAIL") { C[cg]++; CM[m " " c]++; if (!(cg in ex)) ex[cg] = p } }
    print "| file | lemmas | views | in scope | solved alone | solved, lemmas given | solved in scope | axioms none / classic | median time |"
    print "|---|---|---|---|---|---|---|---|---|"
    for (j = 1; j <= nm; j++) { m = mods[j]; if (!(m in N)) continue
      printf "| %s | %d | %d | %d | %d | %d | %d | %d / %d | %s |\n", m, N[m], views[m], S[m], A[m], W[m], WS[m], AN[m], AC[m], median(TT[m])
      tN += N[m]; tV += views[m]; tS += S[m]; tA += A[m]; tW += W[m]; tWS += WS[m]; tAN += AN[m]; tAC += AC[m]; tAO += AO[m]; tT = tT TT[m] }
    printf "| total | %d | %d | %d | %d | %d | %d | %d / %d | %s |\n", tN, tV, tS, tA, tW, tWS, tAN, tAC, median(tT)
    if (tAO) printf "\n(%d solved with unknown axioms: proof not replayed)\n", tAO
    print "\nFailures by cause (first lemma of each cause as example):\n"
    print "| cause | failures | example |"; print "|---|---|---|"
    for (c in C) printf "| %s | %d | %s |\n", c, C[c], ex[c] | "sort -t\"|\" -k3 -nr"
    close("sort -t\"|\" -k3 -nr")
    print "\nSecond pass (bench/boot/Pass2.v) on the failures without induction: lemmas gained\n"
    print "| file | noschema | idP | hypview | beqiff | any |"; print "|---|---|---|---|---|---|"
    for (j = 1; j <= nm; j++) { m = mods[j]; if (!(m in N)) continue
      printf "| %s | %d | %d | %d | %d | %d |\n", m, G1[m], G2[m], G3[m], G4[m], G[m]; t1 += G1[m]; t2 += G2[m]; t4 += G3[m]; t5 += G4[m]; t3 += G[m] }
    printf "| total | %d | %d | %d | %d | %d |\n", t1, t2, t4, t5, t3
    print "\nGained, by cause of the failure:"; for (c in GC) printf " %s %d;", c, GC[c]; print ""
    printf "Of which in scope: %d\n", GS
    print "\nIn scope, by the conclusion of the statement (bench/boot/Shape.v):\n"
    print "| conclusion | in scope | solved |"; print "|---|---|---|"
    for (s in SHN) printf "| %s | %d | %d |\n", s, SHN[s], SHS[s]
  }'

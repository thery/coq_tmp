#!/bin/sh
# Summary of a results file of run.sh, one row per status (THM, UNS, CSA,
# ...): attempted, proved, failed, timeout, memout, error, not translated,
# prover time of the proofs in their stage (total and maximum, seconds), wall time of the
# whole class (seconds, sum over problems).
# Usage: ./summary.sh RESULTS
echo "| status | attempted | proved | failed | timeout | memout | error | transl | proof time (sum / max) | wall (sum) |"
echo "|---|---|---|---|---|---|---|---|---|---|"
awk '
  { st[$2] = 1; n[$2]++; c[$2, $3]++; w[$2] += ($6 == "-" ? 0 : $6)
    if ($3 == "proved") { t[$2] += $5; if ($5 > m[$2]) m[$2] = $5 } }
  END {
    for (s in st)
      printf "| %s | %d | %d | %d | %d | %d | %d | %d | %.2f / %.2f | %.0f |\n",
        s, n[s], c[s, "proved"], c[s, "failed"], c[s, "timeout"], c[s, "memout"],
        c[s, "error"], c[s, "transl"], t[s], m[s], w[s]
  }' "$1" | sort

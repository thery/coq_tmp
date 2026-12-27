#!/bin/sh
# median.sh FILE: the median, per goal, of each numeric column of the
# lines "family name t1 t2 .." written by run.sh (FAIL lines: FAIL).
awk '
  $3 == "FAIL" { fail[$2] = 1; if (!($2 in seen)) { seen[$2] = 1; order[++n] = $2 } ; next }
  { if (!($2 in seen)) { seen[$2] = 1; order[++n] = $2 }
    k = 0
    for (i = 3; i <= NF; i++) if ($i ~ /^[0-9.]+$/) { k++; v[$2, k, ++c[$2, k]] = $i }
    nk[$2] = k }
  END {
    for (j = 1; j <= n; j++) {
      g = order[j]; line = g
      if (g in fail) { print g, "FAIL"; continue }
      for (k = 1; k <= nk[g]; k++) {
        m = c[g, k]
        for (a = 1; a <= m; a++) s[a] = v[g, k, a]
        for (a = 1; a <= m; a++) for (b = a + 1; b <= m; b++) if (s[b] + 0 < s[a] + 0) { t = s[a]; s[a] = s[b]; s[b] = t }
        line = line " " s[int((m + 1) / 2)]
      }
      print line
    }
  }' "$1"

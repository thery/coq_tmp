#!/bin/sh
# runs.sh N TOOL [SRC]: run.sh N times, then one line per goal with the
# median of the tactic and Qed times (the theory clauses do not change
# between runs).  Same environment variables as run.sh.
n=$1; shift; here=$(cd "$(dirname "$0")" && pwd)
out=$HOME/claudeExp/itauto-feat-work/runs-$$; mkdir -p "$out"
i=1; while [ $i -le $n ]; do "$here"/run.sh "$@" > "$out/$i" || { cat "$out/$i"; rm -r "$out"; exit 1; }; i=$((i+1)); done
cat "$out"/* | awk '
  { k = $1 " " $2; if (!(k in seen)) { seen[k] = 1; order[++m] = k }
    c[k] = $3; nt[k]++; t[k, nt[k]] = $4; q[k, nt[k]] = $5 }
  function med(a, k, n,   i, j, x, v) {
    for (i = 1; i <= n; i++) v[i] = a[k, i]
    for (i = 1; i <= n; i++) for (j = i + 1; j <= n; j++) if (v[j] + 0 < v[i] + 0) { x = v[i]; v[i] = v[j]; v[j] = x }
    return v[int((n + 1) / 2)] }
  END { for (i = 1; i <= m; i++) { k = order[i]
          if (c[k] == "FAIL" || c[k] == "SKIP") print k, c[k]
          else print k, c[k], med(t, k, nt[k]), med(q, k, nt[k]) } }'
rm -r "$out"

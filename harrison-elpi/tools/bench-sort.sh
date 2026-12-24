#!/bin/sh
# Times of one run of Harrison's permutation sort (prolog.ml), median of
# REPS rounds, everything pinned on the core CORE: tools/bench-sort.sh CORE [REPS].
#   ocaml prolog           Harrison's interpreter, `prolog sortrules goal`
#                          (parses the 10 rules and the goal at each run)
#   ocaml prolog-noparse   the same search, rules and goal parsed once
#   elpi elpi-prolog       prolog.elpi's elpi-prolog: Harrison's rules parsed,
#                          turned into clauses of the generic predicate holds
#   elpi plain-sort        the same sort written as plain Elpi clauses
#                          (tools/plain-sort.elpi)
# As in bench.sh, P = (T(R) - F) / R, F the CPU time of the same process with R = 0.
eval $(opam env --root=/home/thery/opam-rocq.9.1.0 --switch=alectryon 2>/dev/null)
cd "$(dirname "$0")/.."
ulimit -v 4000000
core=$1; reps=${2:-5}
[ -f ocaml-build/atp.cmx ] || tools/build-ocaml.sh
cp tools/ocaml/bench.ml ocaml-build/drv_bench.ml
(cd ocaml-build && ocamlfind ocamlopt -package num,unix -linkpkg -w -a atp.cmx drv_bench.ml -o drv_bench 2>&1 | grep -v WARNING >&2)
cpu() { /usr/bin/time -f '%U %S' taskset -c $core nice -n 19 "$@" 2>&1 >/dev/null | tail -1 | awk '{print $1 + $2}'; }
# name | R | command (R appended)
jobs='ocaml prolog|200|ocaml-build/drv_bench prolog sort
ocaml prolog-noparse|200|ocaml-build/drv_bench prolog-noparse sort
elpi elpi-prolog|100|elpi -exec bench tools/bench.elpi -- elpi-prolog sort
elpi plain-sort|5000|elpi -exec bench tools/plain-sort.elpi --'
echo "$jobs" | while IFS='|' read name r cmd; do
  i=0
  while [ $i -lt $reps ]; do
    f=$(cpu $cmd 0); t=$(cpu $cmd $r)
    echo "$f $t $r"; i=$((i + 1))
  done | awk -v name="$name" '
    function med(a, n,  i, j, t) { for (i = 1; i <= n; i++) for (j = i + 1; j <= n; j++) if (a[j] < a[i]) { t = a[i]; a[i] = a[j]; a[j] = t }
      return n % 2 ? a[(n + 1) / 2] : (a[n / 2] + a[n / 2 + 1]) / 2 }
    { n++; p[n] = ($2 - $1) / $3; s = s sprintf(" %.3f", 1000 * p[n]) }
    END { printf "%-22s %.3f ms per sort (median of %d:%s)\n", name, 1000 * med(p, n), n, s }'
done

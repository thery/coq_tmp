#!/bin/sh
# CPU times of Elpi and of Harrison's compiled OCaml on the timing examples,
# measured in the same run, alternating: tools/bench.sh [REPS] [PATTERN].
# For each side, F is the user+sys time of a process that only builds the
# problem (startup, Elpi compilation, generation or parsing) and P the time
# of one run of the procedure, (T(R) - F) / R for a process running it R
# times. Prints the medians over REPS rounds, P_elpi / P_ocaml ("procedure")
# and (F + P)_elpi / (F + P)_ocaml ("total").
eval $(opam env --root=/home/thery/opam-rocq.9.1.0 --switch=alectryon 2>/dev/null)
cd "$(dirname "$0")/.."
ulimit -v 4000000
reps=${1:-5}; pat=${2:-.}
[ -f ocaml-build/atp.cmx ] || tools/build-ocaml.sh
cp tools/ocaml/bench.ml ocaml-build/drv_bench.ml
(cd ocaml-build && ocamlfind ocamlopt -package num,unix -linkpkg -w -a atp.cmx drv_bench.ml -o drv_bench 2>&1 | grep -v WARNING >&2)
# prover | argument | R for Elpi | R for OCaml
examples='tautology|prime 7|30|200
tautology|ramsey 3 3 6|2|3
dptaut|prime 11|5|20
dplltaut|prime 11|10|50
dplltaut|prime 9|20|50
dplltaut|prime 13|10|50
dplltaut|prime 17|8|8
dptaut|ramsey 3 3 6|2|3
dplltaut|ramsey 3 3 6|10|50
stalmarck|prime 11|10|50
stalmarck|mk_adder_test 4 2|1|3
stalmarck|ramsey 3 3 6|1|3
stalmarck|mk_adder_test 6 3|1|1
bddtaut|mk_adder_test 4 2|3|20
ebddtaut|prime 101|5|50
ebddtaut|mk_adder_test 9 5|3|20
hornprove|p32|20|200
prolog|sort|20|200
elpi-prolog|sort|20|200
emeson|wishnu|3|3
bmeson|ewd|20|200
bmeson|wishnu|2|1
bmeson|group1|1|1
bmeson|group2|1|1
paramodulation|idempotent|5|20
paramodulation|ewd|5|20
paramodulation|cc|5|20
gilmore|p45|3|3
davisputnam|p29|1|1
davisputnam|p36|5|10
tab|p34|2|8
tab|p45|3|8
tab|p55|1|1
resolution|p34|5|100
resolution|p46|1|1
meson|p38|10|10
meson|p42|10|10
meson|p43|10|10
meson|p45|10|10
meson|p46|10|10
complete|group|2|5
complete_and_simplify|group|2|5
aedecide|group|1|1
integer_qelim|stamp|1|3
complex_qelim|quadratic|2|20
polytest|lagrange8|5|200
real_qelim|real-quadratic|1|10
grobner_decide|resultant|5|500
wu|simson|2|50
lcftaut|p12|5|50
lcffol|p38|1|3
lcffol|p55|1|1
lcffol|gilmore_9|1|1'
cpu() { /usr/bin/time -f '%U %S' "$@" 2>&1 >/dev/null | tail -1 | awk '{print $1 + $2}'; }
echo "$examples" | grep -- "$pat" | while IFS='|' read p a re ro; do
  case $p in
    meson) key=meson-problem; driver=tools/bench.elpi;;
    aedecide|*_qelim|polytest|grobner_decide|wu) key=qe-problem; driver=tools/bench-ch5.elpi;;
    lcffol|lcftaut) key=problem; driver=tools/bench-ch6.elpi;;
    *) key=problem; driver=tools/bench.elpi;;
  esac
  formula=$(grep -h "^$key \"$a\" " tests/problems.elpi tests/meson-problems.elpi tests/qe-problems.elpi tools/bench-problems.elpi | sed 's/^[a-z-]*problem "[^"]*" "//; s/"\.$//; s/\\\\/\\/g')
  i=0
  while [ $i -lt $reps ]; do
    fo0=$(cpu nice -n 19 ocaml-build/drv_bench $p "$a" 0 "$formula")
    foR=$(cpu nice -n 19 ocaml-build/drv_bench $p "$a" $ro "$formula")
    fe0=$(cpu nice -n 19 elpi -exec bench $driver -- $p "$a" 0)
    feR=$(cpu nice -n 19 timeout 1800 elpi -exec bench $driver -- $p "$a" $re)
    echo "$fo0 $foR $ro $fe0 $feR $re"
    i=$((i + 1))
  done | awk -v name="$p $a" '
    function med(a, n,  i, j, t) { for (i = 1; i <= n; i++) for (j = i + 1; j <= n; j++) if (a[j] < a[i]) { t = a[i]; a[i] = a[j]; a[j] = t }
      return n % 2 ? a[(n + 1) / 2] : (a[n / 2] + a[n / 2 + 1]) / 2 }
    { n++; fo[n] = $1; po[n] = ($2 - $1) / $3; fe[n] = $4; pe[n] = ($5 - $4) / $6 }
    END { FO = med(fo, n); PO = med(po, n); FE = med(fe, n); PE = med(pe, n)
      if (PO < 0.0005) PO = 0.0005
      printf "%-30s ocaml F %.3f P %.4f | elpi F %.3f P %.4f | procedure %.1f total %.1f\n", name, FO, PO, FE, PE, PE / PO, (FE + PE) / (FO + PO) }'
done

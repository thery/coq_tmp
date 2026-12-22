#!/bin/sh
# Builds the problem lists of lists/ from the libraries (see README.md).
# Usage: ./select.sh TPTP_DIR ILTP_FO_DIR ILTP_PROP_DIR
# Each list line: "path status", path relative to the library root.  The
# libraries are only read (grep), nothing in them is run.
set -e
export LC_ALL=C
cd "$(dirname "$0")"
tptp=$1 iltpfo=$2 iltpprop=$3
mkdir -p lists

# "path status" for the problem files below $1 whose SPC field matches $2
# (an extended regexp), status = second field of the SPC (THM, CSA, ...).
spc () {
  (cd "$1" && grep -H -E '^% SPC +: ' Problems/*/*[+-]*.p) |
    sed -E 's/^([^:]*):% SPC +: ([A-Z0-9_]*).*/\1 \2/' |
    grep -E " $2\$" | awk '{ split($2, s, "_"); print $1, s[2] }' | sort
}

# (a) propositional problems, fof and cnf: theorems and unsatisfiable sets,
# and the countersatisfiable / satisfiable ones (expected: no proof).
spc "$tptp" '(FOF|CNF)_(THM|UNS)_PRP' > lists/prop-valid.list
spc "$tptp" '(FOF|CNF)_(CSA|SAT)_PRP' > lists/prop-invalid.list

# (b) Otten's nanoCoP 2.0 evaluation (TABLEAUX 2021): all FOF problems of
# TPTP v6.4.0.  That release is no longer distributed; we keep the FOF
# problems of the current release whose rating history goes back to v6.4.0
# or earlier (the oldest version in the "% Rating" line), and their
# current status.
(cd "$tptp" && grep -H -E '^% Rating +: ' Problems/*/*+*.p) |
  awk -F: '{ n = split($0, w, " v"); old = 99; for (i = 2; i <= n; i++) {
               split(w[i], v, "[.,]"); x = v[1] + v[2] / 10;
               if (x < old) old = x }
             if (old <= 6.4) print $1 }' | sort > lists/fof64.files
spc "$tptp" 'FOF_[A-Z]*_.*' | join - lists/fof64.files > lists/fof64.list
rm lists/fof64.files

# The sample run within the hour: the first N problems of fof64 in the
# order of the md5 of their names (fixed, reproducible).
n=${N:-600}
while read -r p s; do
  printf '%s %s %s\n' "$(printf %s "$p" | md5sum | cut -c1-8)" "$p" "$s"
done < lists/fof64.list | sort | head -n "$n" | cut -d' ' -f2- | sort > lists/fof64-sample.list

# (c) ILTP v1.1.2, first-order and propositional, for intuitionistic runs
# later: "path intuitionistic-status".
iltp () {
  (cd "$1" && grep -H -E '^% Status \(intuit\.\) *: ' Problems/*/*.p) |
    sed -E 's/^([^:]*):% Status \(intuit\.\) *: *([A-Za-z-]*)( \(Problem negated\))?.*/\1 \2\3/' |
    sed 's/ (Problem negated)/-negated/' | sort
}
iltp "$iltpfo" > lists/iltp-fo.list
iltp "$iltpprop" > lists/iltp-prop.list

wc -l lists/*.list

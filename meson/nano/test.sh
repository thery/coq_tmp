#!/bin/sh
# Runs nano on each problem of problems.elpi (TIMEOUT s each, default 60), one line per
# problem: name, verdict, seconds.  "./test.sh NAME..." runs some of them,
# "./test.sh show NAME" prints a certificate.
cd "$(dirname "$0")" || exit 1
eval "$(opam env --switch=native 2>/dev/null)"
ulimit -v 8000000
elpi_run () { timeout "$1" nice -n 19 elpi -exec "$2" test.elpi -- "$3" 2>&1; }
if [ "$1" = show ]; then
  elpi_run 300 show "$2" | grep -A1000 '^c-' | sed '/^$/,$d'
  exit
fi
names=${*:-$(elpi_run 60 problems "" | grep '^name ' | cut -d' ' -f2)}
for n in $names; do
  elpi_run ${TIMEOUT:-60} one "$n" | grep -E ' (ok|MISSED|UNSOUND) |rror' || echo "$n TIMEOUT ${TIMEOUT:-60}"
done

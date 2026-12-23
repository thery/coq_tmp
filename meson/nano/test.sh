#!/bin/sh
# Runs nano on the problems of problems.elpi, one line each: name,
# verdict, seconds (TIMEOUT seconds each, default 60).
# ./test.sh [NAME...]   all problems, or the ones named
# ./test.sh show NAME   prints a certificate
# SEARCH=1 ./test.sh ... runs nano-search.elpi (no certificate) instead
# ELPI: the elpi binary (default: elpi of the switch SWITCH, default rocq92-tofix, Elpi 4.1.1)
cd "$(dirname "$0")" || exit 1
eval "$(opam env --root=$HOME/opam-rocq.9.1.0 --switch=${SWITCH:-rocq92-tofix} --set-switch 2>/dev/null)"
ulimit -v 8000000
drv=test.elpi; [ -z "$SEARCH" ] || drv=test-search.elpi
elpi_run () {
  timeout "$1" nice -n 19 "${ELPI:-elpi}" -exec "$2" "$drv" -- "$3" 2>&1
}
if [ "$1" = show ]; then
  elpi_run 300 show "$2" | grep -A1000 '^c-' | sed '/^$/,$d'
  exit
fi
names=${*:-$(elpi_run 60 problems "" | grep '^name ' | cut -d' ' -f2)}
for n in $names; do
  elpi_run "${TIMEOUT:-60}" one "$n" |
    grep -E ' (ok|MISSED|UNSOUND|unknown problem)|rror' ||
    echo "$n TIMEOUT ${TIMEOUT:-60}"
done

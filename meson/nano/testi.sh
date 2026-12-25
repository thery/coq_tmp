#!/bin/sh
# Runs nanoi on the problems of problems-i.elpi, one line each: name,
# verdict (ok, MISSED, UNSOUND), seconds and number of steps, or
# "BUDGET N" when the search reaches its step budget.
# ./testi.sh [NAME...]   all problems, or the ones named
# ./testi.sh show NAME   prints a certificate
# SEARCH=1 ./testi.sh ... runs nanoi-search.elpi (no certificate) instead
# BUDGET: the step budget of each problem (default 1000000; 0: none).  A
#   step is a literal the prover tries to close (test-driver.elpi); the
#   count, so the verdict, is the same on every machine and in both modes.
# CAP: a wall-clock cap in seconds (default 1800), for the protection of
#   the machine only: a run stopped by it prints "NAME CAP S (not a
#   verdict)"; no problem reaches it within the default budget.
# ELPI: the elpi binary (default: elpi of the switch SWITCH, default rocq92-tofix, Elpi 4.1.1)
# MEM: memory limit in KB (default 4000000).
cd "$(dirname "$0")" || exit 1
eval "$(opam env --root=$HOME/opam-rocq.9.1.0 --switch=${SWITCH:-rocq92-tofix} --set-switch 2>/dev/null)"
ulimit -v "${MEM:-4000000}"
drv=testi.elpi; [ -z "$SEARCH" ] || drv=testi-search.elpi
cap=${CAP:-1800}
elpi_run () { timeout "$cap" nice -n 19 "${ELPI:-elpi}" -exec "$1" "$drv" -- $2 2>&1; }
if [ "$1" = show ]; then
  elpi_run show "$2" | grep -A1000 '^c-' | sed '/^$/,$d'
  exit
fi
names=${*:-$(elpi_run problems "" | grep '^name ' | cut -d' ' -f2)}
for n in $names; do
  elpi_run one "$n ${BUDGET:-1000000}" |
    grep -E ' (ok|MISSED|UNSOUND|BUDGET|unknown problem)|rror' ||
    echo "$n CAP $cap (not a verdict)"
done

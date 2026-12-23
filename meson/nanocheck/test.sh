#!/bin/sh
# Checks with Rocq (fcheck, MesonFCheck.v) the certificates nano finds for
# the valid problems of nano/problems.elpi, one elpi run per problem (TIMEOUT
# seconds, default 20): ./test.sh [NAME...]
# Prints one line per problem (translated | no certificate | timeout),
# then compiles the Rocq file OUT (default /tmp/fcheck_test.v: a Rocq
# module name, no "-").
# NANO: the nano directory (default: ../nano); ELPI: the elpi binary
# (default: elpi of the switch SWITCH, default rocq92-tofix, Elpi 4.1.1).
here=$(cd "$(dirname "$0")" && pwd)
NANO=${NANO:-$here/../nano}
eval "$(opam env --root=$HOME/opam-rocq.9.1.0 --switch=${SWITCH:-rocq92-tofix} --set-switch 2>/dev/null)"
ulimit -v 4000000
out=${OUT:-/tmp/fcheck_test.v}
cd "$here" || exit 1
run () { timeout "${TIMEOUT:-20}" nice -n 19 "${ELPI:-elpi}" -I "$NANO" -I . -exec "$@" 2>/dev/null; }
names=${*:-$(run valid-names test.elpi)}
[ -n "$names" ] || { echo "test.elpi does not load"; exit 1; }
run rocq test.elpi -- none > "$out"
for n in $names; do
  run one test.elpi -- "$n" > "$out.one"; rc=$?
  if [ $rc -ne 0 ]; then echo "$n timeout"
  elif grep -q 'no certificate' "$out.one"; then echo "$n no certificate"
  else echo "$n translated"; fi
  cat "$out.one" >> "$out"
done
rm -f "$out.one"
echo "Examples: $(grep -c '^Example' "$out")"
nice -n 19 rocq compile -Q "$here/.." Meson "$out" && echo "Rocq: all accepted"

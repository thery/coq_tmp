#!/bin/sh
# Run the Elpi test files given as arguments (default: all of tests/).
eval $(opam env --root=/home/thery/opam-rocq.9.1.0 --switch=native 2>/dev/null)
cd "$(dirname "$0")"
ulimit -v 8000000
status=0
for t in ${@:-$(ls tests/*-examples.elpi | grep -v check.elpi)}; do
  echo "== $t"
  nice -n 19 timeout 1800 elpi -I . -test "$t" 2>&1 | grep -A3 -E 'examples,|FAILED|got:|expected:|  time|rror' || status=1
done
exit $status

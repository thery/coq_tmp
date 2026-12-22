#!/bin/sh
# Run the Elpi example files given as arguments (default: all tests/*-examples.elpi);
# full logs in tests/logs/.
eval $(opam env --root=/home/thery/opam-rocq.9.1.0 --switch=native 2>/dev/null)
cd "$(dirname "$0")"
ulimit -v 8000000 2>/dev/null
mkdir -p tests/logs
status=0
for t in ${@:-tests/*-examples.elpi}; do
  log=tests/logs/$(basename $t .elpi).log
  echo "== $t"
  nice -n 19 timeout 1800 elpi -I . -I tests -test "$t" > $log 2>&1 || status=1
  grep -A4 -E 'examples,|FAILED|got|  time|OCaml|rror|Fatal' $log
done
exit $status

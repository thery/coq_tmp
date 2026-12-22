#!/bin/sh
# Runs nano on the problems of problems.elpi, one line per problem
# (name, verdict, seconds); "./test.sh show NAME" prints a certificate.
cd "$(dirname "$0")" || exit 1
eval "$(opam env --switch=native 2>/dev/null)"
ulimit -v 8000000
if [ "$1" = show ]; then
  timeout 300 nice -n 19 elpi -exec show test.elpi -- "$2" 2>&1 | grep -A1000 '^c-' | sed '/^$/,$d'
else
  timeout 1800 nice -n 19 elpi -test test.elpi 2>&1 | grep -E ' (ok|MISSED|UNSOUND) |rror'
fi

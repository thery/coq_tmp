#!/bin/bash
# Runs tracei.sh on the problems of trace-tests/ (random propositional
# formulas of trace-tests/genp.pl, kept as TPTP files) with the
# stages 1, 2, 3, 5, 6, 7 and the setting [conj] (stage x), budget 13513
# (stage budgets max(1000, share * 13513 / 111)).  Within these budgets
# nanoCoP-i reads the term _:_ that its prove_ec writes in MI (an entry
# nanoi does not model) in 27 of the 56 runs, 2,063 times in all (counts in
# ../nano/doc/nanoi.typ).  Expected: SAME on every line but JNKS1751+1 at
# stage 3 (no such read), where neither prover reaches the budget within
# the 120 s of TO; there nanoi's trace must be a prefix of nanoCoP-i's.
# The problems come from trace-tests/genp.pl (run in the copy of nanoCoP-i
# patched by results/nanocopi-junk.diff, which reports these reads).
# Usage: tracei-tests.sh (environment as tracei.sh).
here=$(cd "$(dirname "$0")" && pwd)
for f in "$here"/trace-tests/Problems/SYJ/*.p; do
  for k in 1 2 3 5 6 7 x; do
    TO=${TO:-120} B=13513 SETPL="[conj]" SETEL="[conj]" "$here/tracei.sh" "$here/trace-tests" "Problems/SYJ/$(basename "$f")" $k
  done
done

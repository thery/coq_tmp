#!/bin/bash
# Compares the steps of nanoi and nanoCoP-i on one stage of a problem, line
# by line: the traced copy of nanoCoP-i (results/nanocopi-trace.diff,
# applied to the step-limited copy of PROTOCOL.md) with the step budget of
# the stage, b = max(1000, share * B / 111), and nanoi's trace
# (tracei.elpi) cut at the same length.  Prints one line:
#   PATH STAGE b nanocopi-candidates OUTCOME nanoi-candidates SAME|DIFF LINE
# (nanoi's count is that of the compared part; DIFF: the first line that
# differs).
# Usage: tracei.sh ROOT PATH STAGE   (PATH relative to ROOT, e.g.
#   Problems/NLP/NLP079+1.p)
# Environment: B (default 150000), NANOCOPIT (the traced copy, default
#   ~/claudeExp/nanocop-run/steps/nanoCoP-i20-trace), BIN (tptp2elpi,
#   default ~/claudeExp/nano-runs/bin/new), WORK (scratch, default
#   ~/claudeExp/nano-runs/work/trace), TO (seconds per prover, default 600).
#   STAGE x: a setting outside the schedule, given as SETPL (nanoCoP-i's
#   syntax, e.g. "[conj]") and SETEL (nanoi's, e.g. "[conj]"), budget B.
# Each run: nice -n 19, ulimit -v 4000000.
root=$1 p=$2 k=$3
here=$(cd "$(dirname "$0")" && pwd)
B=${B:-150000} TO=${TO:-600}
NANOCOPIT=${NANOCOPIT:-$HOME/claudeExp/nanocop-run/steps/nanoCoP-i20-trace}
BIN=${BIN:-$HOME/claudeExp/nano-runs/bin/new}
WORK=${WORK:-$HOME/claudeExp/nano-runs/work/trace}
eval "$(opam env --root=$HOME/opam-rocq.9.1.0 --switch=${SWITCH:-rocq92-tofix} --set-switch 2>/dev/null)"
mkdir -p "$WORK"
n=$(basename "$p" .p) t=$WORK/$n.$k
# nanocopi.sh's stages (budget-run.sh): setting | share
sets=('' '[cut,comp(6)]|15' '[scut]|10' '[scut,cut]|5' '[noeq,scut]|5'
  '[reo(20),conj,cut]|10' '[reo(22),conj,cut]|10' '[reo(33),conj,scut,cut]|10'
  '[reo(2),cut]|10' '[reo(5),cut]|10' '[reo(6),scut]|5' '[noeq,reo(64),cut]|5' '[]|99')
if [ "$k" = x ]; then set=$SETPL b=$B; else
IFS='|' read -r set share <<< "${sets[$k]}"
b=$((share * B / 111)); [ "$b" -ge 1000 ] || b=1000
fi
# nanoCoP-i: = is nanoi's tptp-eq; a path length beyond the limit (after a
# clause without variables) is nanoi's 0.
( ulimit -v 4000000; cd "$NANOCOPIT" && NANO_BUDGET=$b TPTP=$root timeout "$TO" nice -n 19 swipl -q -g \
  "assert(prolog(swi)),assert(proof(leantptp)),['nanocopi_main.pl'],nanocopi_main('$root/$p',$set,_),halt." 2>&1 ) |
  grep -a '^S$\|^[CW] \|^OUTCOME' |
  sed 's/^\([CW]\) -[0-9]*/\1 0/; s/^\(C [0-9]* [01]\) /\1 t-/; s/^\(C [0-9]* [01]\) t-=$/\1 tptp-eq/' > "$t.p"
L=$(grep -c '^S$\|^[CW] ' "$t.p")
"$BIN/tptp2elpi" -i -root "$root" "$root/$p" | sed 's/^accumulate benchi\./accumulate tracei./' > "$here/zz-$n.elpi"
[ "$k" = x ] && echo "schedule \"x\" $SETEL." >> "$here/zz-$n.elpi"
( ulimit -s unlimited; ulimit -v 4000000; cd "$here" && timeout "$TO" nice -n 19 elpi -exec trace "zz-$n.elpi" -- "$k" 2>&1 ) |
  grep -a --line-buffered '^S$\|^[CW] ' | head -n "$L" > "$t.e"
rm -f "$here/zz-$n.elpi"
grep '^S$\|^[CW] ' "$t.p" > "$t.p1"
d=$(cmp "$t.p1" "$t.e" 2>&1 | grep -o 'line [0-9]*' | head -n1)
echo "$p $k $b $(grep -c '^W' "$t.p1") $(sed -n 's/^OUTCOME //p' "$t.p") $(grep -c '^W' "$t.e") $([ -z "$d" ] && cmp -s "$t.p1" "$t.e" && echo SAME || echo "DIFF ${d:-length}")"
[ -n "$KEEP" ] || rm -f "$t.p" "$t.p1" "$t.e"

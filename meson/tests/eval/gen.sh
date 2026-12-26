#!/bin/sh
# gen.sh: applies the selection rule (README.md) and prints the lemmas of
# the evaluation set on stdout: Eval.head, the lemmas, then fixes.sed.
# Usage, from meson/tests/eval with the rocq92-tofix switch:
#   sh gen.sh MATHCOMP_BOOT_DIR WORKDIR > Eval.v
# Rule 2: select.awk; rule 4: git grep -w at e8661a1f in tests prep nano nanocheck nanobench Meson*.v; rule 3 and the
# statements and facts: Gen.v; rule 5: the first 13 per file.
SRC=$1; WORK=$2; BASE=e8661a1f; MAX=13
HERE=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$WORK"
cat "$HERE/Eval.head"
for F in path div fintype bigop; do
  G=$WORK/Gen_$F.v
  cp "$HERE/Gen.v" "$G"
  awk -f "$HERE/select.awk" "$SRC/$F.v" | while IFS='	' read -r N FACTS; do
    if git -C "$HERE" grep -qw "${N##*.}" $BASE -- ../../tests ../../prep ../../nano ../../nanocheck ../../nanobench '../../Meson*.v'; then
      echo "(* rule 4: $N occurs in the nano/prep files *)" >&2; continue; fi
    printf 'Elpi evalgen "mathcomp.boot.%s.%s"' "$F" "$N"
    for X in $FACTS; do printf ' "%s"' "$X"; done
    printf '.\n'
  done >> "$G"
  echo "(* ---------------------------------------------------------------- $F.v *)"
  echo
  (cd "$WORK" && rocq compile -w -all "Gen_$F.v" 2>&1) |
    awk -v max=$MAX -v f=$F '
      /^EVALSKIP/ { print "(* skipped: " $0 " *)" > "/dev/stderr"; next }
      /^EVAL \(\*/ { n++; if (n > max) exit; sub(/^EVAL /, ""); print; next }
      /^EVAL Lemma/ { sub(/^EVAL /, ""); print; next }
      /^EVAL Proof/ { sub(/^EVAL /, ""); print; print ""; next }
      /Error|Anomaly/ { print "GEN ERROR: " $0 > "/dev/stderr" }'
done | sed -f "$HERE/fixes.sed"

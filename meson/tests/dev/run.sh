#!/bin/sh
# Runs the development set PrepDev.v with a tactic (nano, nanoi,
# nanoi_kripke or meson; default nano) and a step budget (default 20000): each
# lemma is compiled alone (the header of PrepDev.v, then the lemma, its
# proof ending with Qed), and one line is printed per lemma: "DEV OK
# name" (with the number of atoms of the formula given to the prover and
# the number of nodes of the proof term, when the reading in the sorts is
# used) or "DEV FAIL name" with the first line of the error, then the
# counts.  Run from meson/ after make:
#   tests/dev/run.sh nanoi 20000
# A third argument, lemma names separated by commas, runs these lemmas
# only; EVAL_SKIP=NAMES in the environment runs all but these.  Each line
# ends with the CPU seconds (user + system) of the lemma's process.
# With EVAL_STOP=1 in the environment, each lemma stops right after the
# report of its proof (sizes printed, before the proof term is checked):
# "DEV SEARCHED name" with the sizes; used to compare the problems
# without the cost of nanoi's rebuilt proofs.
# With EVAL_NOPREP=1, the preprocessor runs none of its steps (setting
# prep-steps []; meson: tag noprep): the provers on the problem as given.
# meson: its own budget (inference steps, default 5000), BUDGET not used.
TAC=${1:-nano}
BUDGET=${2:-20000}
ONLY=$3
case $TAC in
  nano) CHECK=nano_check; SET='nano-budget' ;;
  nanoi) CHECK=nanoi_check; SET='rb-budget' ;;
  nanoi_kripke) CHECK=nanoi_kripke_check; SET='rb-budget' ;;
  meson) ;;
  *) echo "run.sh: nano, nanoi, nanoi_kripke or meson"; exit 1 ;;
esac
# The load paths of the project (-R lines of _RocqProject).
LOADPATH=$(grep -E "^-[RQ] " _RocqProject | tr "\n" " ")
SRC="$(dirname "$0")/PrepDev.v"
# The scratch directory: $WORK if set (created, removed at the end),
# else a fresh temporary directory.
DIR=${WORK:-$(mktemp -d)}
mkdir -p "$DIR"
# The header, with the tactic and the budget of the run.
STOP=${EVAL_STOP:+, coq.error \"EVAL-STOP\"}
awk -v tac="$TAC" -v check="$CHECK" -v set="$SET" -v budget="$BUDGET" -v stop="$STOP" -v noprep="$EVAL_NOPREP" '
  /^\(\* 1 \*\)$/ { exit }
  /^From Meson Require Import MesonFTerm MesonNano/ {
    print; if (tac == "meson") print "From Meson Require Import MesonFO."; next }
  /^  elpi nano ltac_term_list:\(ls\); nano_check\.$/ {
    if (tac == "meson")
      print "  meson_go ltac:(elpi meson_unfold_goal) ltac:(elpi meson_fo " (noprep ? "\"noprep\" " : "") "ltac_term_list:(ls)) ltac:(elpi meson)."
    else print "  elpi " tac " ltac_term_list:(ls); " check "."
    next }
  /^Elpi Accumulate nano lp:/ {
    if (noprep) print "Elpi Accumulate prep.hooks lp:{{ :before \"prep-steps\" prep-steps [] :- !. }}."
    if (tac == "meson") next
    print "Elpi Accumulate " tac " lp:{{ :before \"" set "\" " set " " budget ".";
    print "  :before \"ts-report\" ts-report F P :- ts-print-sizes F P" stop ". }}."; next }
  { print }' "$SRC" > "$DIR/header"
# One file per lemma: from its "Lemma" line to its "Proof." line.
awk -v dir="$DIR" '
  /^Lemma / { name = $2; f = dir "/" name ".lemma"; print name > (dir "/names") }
  name != "" { print > f }
  /^Proof\./ { close(f); name = "" }' "$SRC"
OK=0; FAIL=0
for N in $(cat "$DIR/names"); do
  if [ -n "$ONLY" ]; then case ",$ONLY," in *",$N,"*) ;; *) continue ;; esac; fi
  case ",$EVAL_SKIP," in *",$N,"*) continue ;; esac
  F=$DIR/Dev_$N.v
  cat "$DIR/header" "$DIR/$N.lemma" > "$F"
  if /usr/bin/time -f "CPU %U %S" -o "$DIR/time" \
       rocq compile $LOADPATH -w -notation-overridden "$F" > "$DIR/log" 2>&1; then
    R="OK $N $(grep -o 'atoms [0-9]* proof-nodes [0-9]*' "$DIR/log" | head -1)"; OK=$((OK+1))
  elif grep -q "EVAL-STOP" "$DIR/log"; then
    R="SEARCHED $N $(grep -o 'atoms [0-9]* proof-nodes [0-9]*' "$DIR/log" | head -1)"; OK=$((OK+1))
  else
    R="FAIL $N: $(grep -v '^File\|^Error:$\|^$' "$DIR/log" | head -1 | cut -c1-120)"; FAIL=$((FAIL+1))
  fi
  echo "DEV $R cpu $(awk '/^CPU/ { printf "%.2f", $2 + $3 }' "$DIR/time")"
done
echo "$TAC budget $BUDGET: $OK proved, $FAIL not proved"
rm -rf "$DIR"

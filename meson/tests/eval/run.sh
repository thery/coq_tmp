#!/bin/sh
# Runs the evaluation set Eval.v with a tactic (nano, nanoi,
# nanoi_kripke or meson) and a step budget: each lemma is compiled alone, in its
# own process (the header of Eval.v, then the lemma), the step budget
# decides (no time limit).  One line per lemma:
#   name  proved|failed|error  steps  atoms  nodes  cpu
# failed: the tactic found no proof within the budget ("no proof found",
# meson also "search budget exhausted");
# error: any other error (statement, preprocessor, translation), with the
# first line of the message.  steps: the steps used (Elpi's new_int
# counter, as the budget counts them) when the tactic reports its proof
# through ts-report (the reading in the sorts), else "-"; atoms, nodes:
# the atoms of the formula given to the prover and the nodes of the proof
# term (ts-print-sizes), reported at the same place, else "-".  cpu: user +
# system seconds of the process (including the loading of mathcomp).
# Then the counts.  Run from meson/ after make:
#   sh tests/eval/run.sh nanoi 20000 WORKDIR [NAMES]
# NAMES: only these lemmas (separated by commas); EVAL_SKIP=NAMES in the
# environment: all but these.
# With EVAL_STOP=1 in the environment, each lemma stops right after the
# report of its proof (steps and sizes printed, before the proof term is
# checked): result "searched"; used to compare the problems (the steps
# and sizes are deterministic) without the cost of nanoi's rebuilt proofs.
# With EVAL_NOPREP=1, the preprocessor runs none of its steps (setting
# prep-steps []; meson: tag noprep): the provers on the problem as given.
# meson: its own budget (inference steps, default 5000, the BUDGET
# argument is not used), no steps or sizes reported.
# The log of each lemma is kept in WORKDIR/NAME.log.  With EVAL_SHOW=1,
# the header ends with [Prep Show]: the log shows the problem after each
# step of the preprocessor.
TAC=${1:-nano}
BUDGET=${2:-20000}
DIR=${3:?run.sh: TACTIC BUDGET WORKDIR [NAMES]}
ONLY=$4
case $TAC in
  nano) CHECK=nano_check; SET='nano-budget' ;;
  nanoi) CHECK=nanoi_check; SET='rb-budget' ;;
  nanoi_kripke) CHECK=nanoi_kripke_check; SET='rb-budget' ;;
  meson) ;;
  *) echo "run.sh: nano, nanoi, nanoi_kripke or meson"; exit 1 ;;
esac
# The load paths of the project (-R lines of _RocqProject).
LOADPATH=$(grep -E "^-[RQ] " _RocqProject | tr "\n" " ")
SRC="$(dirname "$0")/Eval.v"
mkdir -p "$DIR"
# The header, with the tactic, the budget and the step report.
STOP=${EVAL_STOP:+coq.error \"EVAL-STOP\"}
awk -v tac="$TAC" -v check="$CHECK" -v set="$SET" -v budget="$BUDGET" -v stop="$STOP" -v noprep="$EVAL_NOPREP" '
  /^\(\* -------/ { exit }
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
    print "Elpi Accumulate " tac " lp:{{ :before \"" set "\" " set " " budget " :- new_int N, coq.say \"EVAL-START\" N.";
    print "  :before \"ts-report\" ts-report F P :- new_int N, coq.say \"EVAL-END\" N, ts-print-sizes F P, " (stop == "" ? "fail" : stop) ". }}."; next }
  { print }' "$SRC" > "$DIR/header"
[ -n "$EVAL_SHOW" ] && echo "Prep Show." >> "$DIR/header"
# One file per lemma: from its "Lemma" line to its "Qed." line.
rm -f "$DIR/names"
awk -v dir="$DIR" '
  /^Lemma / { name = $2; f = dir "/" name ".lemma"; print name > (dir "/names") }
  name != "" { print > f }
  / Qed\.$/ { close(f); name = "" }' "$SRC"
OK=0; FAIL=0; ERR=0
for N in $(cat "$DIR/names"); do
  if [ -n "$ONLY" ]; then case ",$ONLY," in *",$N,"*) ;; *) continue ;; esac; fi
  case ",$EVAL_SKIP," in *",$N,"*) continue ;; esac
  F=$DIR/Eval_$N.v
  cat "$DIR/header" "$DIR/$N.lemma" > "$F"
  M=""
  if /usr/bin/time -f "CPU %U %S" -o "$DIR/time" \
       rocq compile $LOADPATH -w -notation-overridden "$F" > "$DIR/log" 2>&1; then
    R=proved; OK=$((OK+1))
  elif grep -q "EVAL-STOP" "$DIR/log"; then
    R=searched; OK=$((OK+1))
  elif grep -q "no proof found\|search budget exhausted" "$DIR/log"; then
    R=failed; FAIL=$((FAIL+1))
  else
    R=error; M="$(grep -v '^File\|^Error:$\|^$\|^Warning\|^\[' "$DIR/log" | grep -v 'EVAL-' | head -1 | cut -c1-100)"
    ERR=$((ERR+1))
  fi
  cp "$DIR/log" "$DIR/$N.log"
  S=$(awk '/EVAL-START/ { s = $2 } /EVAL-END/ { if (s != "") e = $2 - s - 1 } END { print (e == "" ? "-" : e) }' "$DIR/log")
  Z=$(awk '/PREP-SIZE/ { a = $3; n = $5 } END { print (a == "" ? "- -" : a " " n) }' "$DIR/log")
  C=$(awk '/^CPU/ { printf "%.2f", $2 + $3 }' "$DIR/time")
  printf '%-22s %-7s %6s %6s %8s %7s  %s\n' "$N" "$R" "$S" $Z "$C" "$M"
done
echo "$TAC budget $BUDGET: $OK proved, $FAIL failed, $ERR errors"

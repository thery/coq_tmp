#!/bin/sh
# tc.sh: checks that Eval.v typechecks with the tactic replaced by idtac
# (so the facts are elaborated) and Admitted proofs, and that each
# statement is convertible with the library statement.  From meson/ after
# make (the Meson .vo files):  sh tests/eval/tc.sh WORKDIR
WORK=$1; HERE=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$WORK"
awk '
  /^  elpi nano ltac_term_list:\(ls\); nano_check\.$/ { print "  idtac."; next }
  /^Elpi Accumulate nano/ { next }
  /^\(\* mathcomp\./ { lib = $2 }
  /^Lemma / { name = $2 }
  / Qed\.$/ { sub(/ Qed\.$/, " Admitted."); print;
    print "Check (@" lib " : ltac:(let t := type of @" name " in exact t)).";
    print "Check (@" name " : ltac:(let t := type of @" lib " in exact t))."; next }
  { print }' "$HERE/Eval.v" > "$WORK/EvalTC.v"
rocq compile -R . Meson -R ../prep Prep -w -notation-overridden "$WORK/EvalTC.v" > "$WORK/tc.log" 2>&1 &&
  echo "tc: all statements and facts typecheck, statements as in the library" ||
  { grep -A3 "^Error\|^File" "$WORK/tc.log" | head -20; exit 1; }

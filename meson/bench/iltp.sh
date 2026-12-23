#!/bin/sh
# The propositional ILTP bench (ILTP v1.1.2, http://www.iltp.de): each
# problem is translated by bench/iltp2rocq.ml and tried by the tactics
# (default: imeson tauto intuition rtauto) under a timeout of T seconds.
# Usage (from meson/): ILTP=dir sh bench/iltp.sh
#   ILTP: the Problems directory of ILTP-v1.1.2-propositional (required);
#   T=3: timeout of each attempt; JOBS=2: files run in parallel;
#   TACTICS: the tactics; OUT=bench/_iltp: output directory;
#   ONLY: a grep pattern on the problem files (default all);
#   MESON_OPTS: Rocq commands put before the attempts (there is no
#   option Meson Budget any more: the budget is the tag [imeson budget N]);
#   REPORT_ONLY=1: only the result lines, from the logs of the last run.
# Prints one line per problem and tactic:
#   name status tactic result time
# with result ok, fail (the tactic failed), budget (imeson: Meson Budget
# exhausted) or timeout.
set -e
cd "$(dirname "$0")/.."
T=${T:-3}; JOBS=${JOBS:-2}; OUT=${OUT:-bench/_iltp}
TACTICS=${TACTICS:-"imeson tauto intuition rtauto"}
: "${ILTP:?set ILTP to the Problems directory of ILTP v1.1.2 propositional}"
ROCQ="rocq c -R . Meson -w -notation-overridden -native-compiler no"
if [ -z "$REPORT_ONLY" ]; then
mkdir -p $OUT
rm -f $OUT/*.v $OUT/*.log
for f in $(ls $ILTP/*/*.p | grep -e "${ONLY:-.}"); do
  b=$(basename $f .p)
  n=p_$(echo $b | tr '+.' '__')
  {
    echo "From Stdlib Require Import Rtauto."
    echo "From Ltac2 Require Ltac2."
    echo "From Meson Require Import IMeson IMesonConn."
    echo "Import Ltac2.Init."
    echo "Ltac2 report (s : string) (t : unit -> unit) :="
    echo "  let p m := Ltac2.Message.print (Ltac2.Message.concat (Ltac2.Message.of_string s) m) in"
    echo "  match Ltac2.Control.case t with"
    echo "  | Val _ => p (Ltac2.Message.of_string \" RESULT ok\")"
    echo "  | Err e => p (Ltac2.Message.concat (Ltac2.Message.of_string \" RESULT \") (Ltac2.Message.of_exn e))"
    echo "  end."
    echo "Set Default Proof Mode \"Classic\". Set Printing Width 10000."
    ocaml bench/iltp2rocq.ml $n $f
    echo "${MESON_OPTS:-}"
    for t in $TACTICS; do
      echo "Goal $n. Proof. unfold $n."
      echo "ltac2:(report \"ATTEMPT $n $t\" (fun () => ltac1:(time \"TIME $n $t\" (timeout $T (intros; $t; fail \"UNSOLVED\")))))."
      echo "Abort."
    done
  } > $OUT/$n.v
done
ls $OUT/*.v | xargs -P $JOBS -I{} sh -c "timeout 600 $ROCQ {} > {}.log 2>&1 || true"
fi
# One line per attempt: the status from the comment, the result from the
# message of report, the time from [time].
for v in $OUT/*.v; do
  st=$(sed -n 's/^(\* status: \(.*\) \*)$/\1/p' $v | tr ' ' '_')
  awk -v st=$st '
    /^Tactic call TIME / { tm = $0; sub(/.* ran for /, "", tm); sub(/ secs.*/, "", tm) }
    /^ATTEMPT .* RESULT / { r = "fail";
      if ($0 ~ /RESULT ok/) r = "ok";
      else if ($0 ~ /[Tt]imeout/) r = "timeout";
      else if ($0 ~ /budget exhausted/) r = "budget";
      printf "%s %s %s %s %s\n", $2, st, $3, r, tm; tm = "-" }
  ' $v.log
done
# INFO=1: the size of the sequent proof (number of lj nodes,
# bench/IMesonInfo.v) of each problem solved by imeson, and the time of
# its Qed: lines "LJ name nodes" and "QED name time".
if [ -n "$INFO" ]; then
  mkdir -p $OUT/info
  {
    echo "From Meson Require Import IMeson IMesonInfo."
    echo "${MESON_OPTS:-}"
    for v in $OUT/*.v; do
      n=$(basename $v .v)
      if grep -q "^ATTEMPT $n imeson RESULT ok" $v.log 2>/dev/null; then
        grep "^Definition $n " $v
        echo "Lemma L_$n : $n. Proof. unfold $n. idtac \"QED $n\". imeson. Time Qed."
        echo "Elpi imeson_info \"L_$n\"."
      fi
    done
  } > $OUT/info/Info.v
  $ROCQ $OUT/info/Info.v 2>&1 | awk '
    /^QED / { n = $2 } /^Finished transaction in/ { print "QED", n, $4 }
    /^LJ / { print }'
fi

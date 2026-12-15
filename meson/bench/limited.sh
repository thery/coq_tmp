#!/bin/sh
# Usage: sh bench/limited.sh FILE.v LOG KILLED (from meson/): compiles FILE.v
# into LOG with a hard wall-clock limit of 10 s per goal of the file (plus
# 30 s to load the libraries: Meson with all of algebra takes 17 s).  When the limit kills the run, the line
# [KILLED FILE.v after N s] is added to LOG and to the file KILLED: a
# failure of the tool, to be reported (the bench must never hang, whatever
# Rocq's [timeout] does).
n=$(grep -c '^Goal\|^Lemma' "$1")
limit=$((10 * n + 30))
timeout -s KILL $limit rocq c -R . Meson -w -notation-overridden "$1" > "$2" 2>&1
s=$?
if [ $s -eq 137 ]; then
  echo "KILLED $1 after $limit s" >> "$2"
  echo "KILLED $1 after $limit s" >> "$3"
fi
exit 0

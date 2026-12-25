#!/bin/sh
# Several configurations of meson in one run of the level-2 bench: each
# mathcomp file gives one Rocq file holding every configuration (one
# block each, its tags in its meson calls), so
# the libraries are loaded once per file and per run instead of once per
# file, run and configuration (all of algebra takes 17 s to load).  The
# logs are then split per configuration into OUT/NAME/run<r>_<file>.log,
# with the same lines as bench/run2.sh writes, so that
# [REPORT_ONLY=1 OUT=OUT/NAME sh bench/run2.sh] and
# [sh bench/compare2.sh OUT/A OUT/B] work as for separate runs.
# Usage (from meson/): sh bench/run2multi.sh   (CONFIGS=file: the
#   configurations, default bench/configs2.txt, lines
#   NAME<tab>tags;
#   OUT=dir, default bench/_out2m; RUNS, T, JOBS, MD, MC_REQUIRE,
#   FIRSTORDER as for bench/run2.sh.  firstorder does not depend on the
#   configuration: it is run once, in the first block, and its lines
#   are copied to every configuration.  No replay of the proofs nor
#   MesonWhy: run bench/run2.sh with MESON_TAGS for one configuration.)
set -e
cd "$(dirname "$0")/.."
make -s >/dev/null 2>&1
RUNS=${RUNS:-3}; T=${T:-5}; JOBS=${JOBS:-4}
OUT=${OUT:-bench/_out2m}
MD=${MD:-bench/LEVEL2.md}
CONFIGS=${CONFIGS:-bench/configs2.txt}
ROCQ="rocq c -R . Meson -w -notation-overridden"
mkdir -p $OUT/gen
rm -f $OUT/*.v $OUT/*.log $OUT/killed.txt $OUT/gen/*
ocaml bench/level2bench.ml resolve $MD > $OUT/gen/Resolve.v
$ROCQ $OUT/gen/Resolve.v > $OUT/gen/Resolve.log 2>&1
ocaml bench/level2bench.ml insts $MD $OUT/gen/Resolve.log > $OUT/gen/Inst.v
$ROCQ $OUT/gen/Inst.v > $OUT/gen/Inst.log 2>&1
ocaml bench/level2bench.ml gen $MD $OUT/gen/Resolve.log $OUT/gen/Inst.log $T $OUT/gen
NAMES=$(grep -v "^#" $CONFIGS | cut -f1 | tr "\n" " ")
FILES=$(ls $OUT/gen/L2_*.v | sed 's/.*L2_\(.*\)\.v/\1/')
for f in $FILES; do
  src=$OUT/gen/L2_$f.v
  # header (3 lines), then one block per configuration
  { head -3 $src
    first=1
    grep -v '^#' $CONFIGS | while IFS='	' read -r name tags; do
      if [ "$tags" = "-" ]; then tags=""; fi
      tail -n +4 $src | awk -v c="$name" -v t="$tags" -v keep=$first '
        /^Set Firstorder Solver/ { if (keep) print; next }
        /^Goal / { g = $0; next }
        / firstorder/ { if (keep) { print g; print }; next }
        { sub(/ meson"/, " meson@" c "\""); if (t != "") sub(/\[meson \[/, "[meson " t " ["); print g; print }'
      first=0
    done; } > $OUT/L2_$f.v
done
r=1
while [ $r -le $RUNS ]; do
  echo "$FILES" | xargs -P $JOBS -I F sh bench/limited.sh $OUT/L2_F.v $OUT/run${r}_F.log $OUT/killed.txt
  r=$((r + 1))
done
# Split per configuration: [Tactic call KEY meson@NAME ...] becomes
# [Tactic call KEY meson ...] in OUT/NAME; firstorder lines go everywhere.
for name in $NAMES; do
  mkdir -p $OUT/$name
  rm -f $OUT/$name/*
  for f in $FILES; do
    # the file as bench/run2.sh would have generated it (for the tables)
    cp $OUT/gen/L2_$f.v $OUT/$name/L2_$f.v
    r=1
    while [ $r -le $RUNS ]; do
      awk -v c="meson@$name" '
        /^Tactic call/ && $4 ~ /^meson@/ { if ($4 != c) next; sub(/ meson@[^ ]* /, " meson "); print; next }
        /^Tactic call/ { print; next }' $OUT/run${r}_$f.log > $OUT/$name/run${r}_$f.log
      r=$((r + 1))
    done
  done
  # a file killed by the wall-clock limit is a failure of every configuration
  [ -s $OUT/killed.txt ] && cp $OUT/killed.txt $OUT/$name/killed.txt
done
echo "configurations: $NAMES (tables: REPORT_ONLY=1 OUT=$OUT/NAME sh bench/run2.sh)"

#!/bin/sh
# Runs a command on problems taken from a TPTP (or ILTP) archive, without
# an unpacked library: extracts from ARCHIVE only the problem files named
# in LIST (first column of each line, a path such as Problems/AGT/AGT014+2.p)
# and the axiom files they include, into a temporary directory, runs
#   PROGRAM ROOT ARGS...
# (ROOT: the library root in the temporary directory, given as the first
# argument), then removes the temporary directory, also when the
# command fails or is interrupted.
# Usage: ./with-tptp.sh ARCHIVE LIST TMPBASE PROGRAM ARGS...
#   TMPBASE: the directory where the temporary directory is made.
set -e
[ $# -ge 4 ] || { echo "usage: $0 ARCHIVE LIST TMPBASE PROGRAM ARGS..." >&2; exit 2; }
archive=$1 list=$2 base=$3; shift 3
[ -r "$archive" ] || { echo "$0: no archive $archive" >&2; exit 1; }
[ -r "$list" ] || { echo "$0: no list $list" >&2; exit 1; }
mkdir -p "$base"
tmp=$(mktemp -d "$base/tptp.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 130' INT TERM HUP
# The top directory of the archive (TPTP-v10.0.1/, ILTP-v1.1.2-firstorder/).
top=$(tar tzf "$archive" 2>/dev/null | head -1 | cut -d/ -f1)
awk -v t="$top" 'NF { print t "/" $1 }' "$list" | sort -u > "$tmp/files"
tar xzf "$archive" -C "$tmp" -T "$tmp/files" || echo "with-tptp: some problems are not in the archive" >&2
# The included files (include('Axioms/...').), until no new one appears
# (an axiom file may include others).
: > "$tmp/done"
while :; do
  find "$tmp/$top" -type f \( -name '*.p' -o -name '*.ax' \) -print0 |
    xargs -0 awk -v t="$top" '
      /^[ \t]*include\(/ {
        s = $0; sub(/^[ \t]*include\([ \t]*\047/, "", s); sub(/\047.*/, "", s)
        print t "/" s }' | sort -u > "$tmp/inc"
  comm -23 "$tmp/inc" "$tmp/done" > "$tmp/new"
  [ -s "$tmp/new" ] || break
  tar xzf "$archive" -C "$tmp" -T "$tmp/new" || echo "with-tptp: some included files are not in the archive" >&2
  sort -u "$tmp/done" "$tmp/new" -o "$tmp/done"
done
echo "with-tptp: $(wc -l < "$tmp/files") problems, $(wc -l < "$tmp/done") included files from $(basename "$archive")" >&2
prog=$1; shift
"$prog" "$tmp/$top" "$@"

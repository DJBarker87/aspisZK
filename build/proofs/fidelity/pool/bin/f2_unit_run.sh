#!/usr/bin/env bash
# F2 (tool record, not a proof): run each boundary unit fixture through the executable (--unit) and compare its
# result and copies with the reference (every line that is not an event, in order); stop at the first difference.
# Usage: f2_unit_run.sh <exe> <unit dir> <out dir>
set -u
EXE="$1"; U="$2"; D="$3"
test ! -e "$D" || { echo "exists: $D"; exit 2; }
mkdir -p "$D"
sha256sum "$EXE" > "$D/exe.sha256"
: > "$D/compare.txt"
bad=0
for f in $(ls "$U/"*.fixture | sort); do
  n=$(basename "$f" .fixture)
  env "F2_FIXTURE=$f" "$EXE" --unit > "$D/$n.lean" 2> "$D/$n.stderr"
  if diff <(grep -v '^event' "$D/$n.lean") "$U/$n.rust" > "$D/$n.diff"; then
    echo "$n IDENTICAL $(head -1 "$U/$n.rust")" >> "$D/compare.txt"
  else
    echo "$n DIFFERENT" >> "$D/compare.txt"
    bad=1
    break
  fi
done
exit "$bad"

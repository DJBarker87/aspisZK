#!/usr/bin/env bash
# F2 (tool record, not a proof): run the native fidelity executable on fixtures and compare each with the Rust
# outcome of the same fixture.
# Usage: f2_run.sh <exe> <fixture dir> <out dir> <name>[,<name>...] [extra driver args]
# With F2_STOP=1 in the environment the run stops after the first fixture whose comparison differs.
set -u
BIN_DIR=$(cd "$(dirname "$0")" && pwd)
EXE="$1"; FX="$2"; D="$3"; NAMES="$4"; shift 4
mkdir -p "$D"
sha256sum "$EXE" > "$D/exe.sha256"
: > "$D/inputs.sha256"
: > "$D/runs.txt"
: > "$D/compare.txt"
bad=0
for n in $(echo "$NAMES" | tr , ' '); do
  test ! -e "$D/$n.lean" || { echo "exists: $D/$n.lean"; exit 2; }
  sha256sum "$FX/$n.fixture" "$FX/$n.rust" >> "$D/inputs.sha256"
  /usr/bin/time -v -o "$D/$n.time" env "F2_FIXTURE=$FX/$n.fixture" "$EXE" "$@" > "$D/$n.lean" 2> "$D/$n.stderr"
  rc=$?
  echo "$n exit $rc peak_kb $(grep 'Maximum resident' "$D/$n.time" | awk '{print $NF}') wall $(grep 'Elapsed' "$D/$n.time" | awk '{print $NF}') $(grep '^wall_ms' "$D/$n.lean")" >> "$D/runs.txt"
  python3 "$BIN_DIR/f2_compare.py" "$n" "$D/$n.lean" "$FX/$n.rust" >> "$D/compare.txt" || { bad=1; [ "${F2_STOP:-0}" = 1 ] && { echo "stopped after $n" >> "$D/compare.txt"; break; }; }
done
exit "$bad"

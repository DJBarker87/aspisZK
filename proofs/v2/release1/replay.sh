#!/usr/bin/env bash
# Coherent V2 release replay: one manifest-driven run from a clean checkout into fresh empty object
# directories.  Run on the build host:
#
#   REPO=<clean git checkout> RAW=<dir with AspisV2, AspisV2Prover, AspisV2Pool raw translations> \
#   WORK=<new empty directory> BCHLINK_LIB=<pinned BCHLink lib> AENEAS_LEAN=<pinned Aeneas Lean backend> \
#   LEAN_BIN_DIR=<Lean 4.36.0-rc2 bin> bash "$REPO/docs/v2-128/release1/replay.sh" [--list | --only ID | --from ID]
#
# --only and --from exist for packaging repairs during development; the release run is without them, in an
# empty WORK.  The steps are the rows of manifest.tsv.  Each step logs to WORK/steplogs/ID.log and appends
# (id, exit, wall seconds, start, end) to WORK/steps.tsv.  The run stops at the first failing step.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mode=all; arg=
case "${1:-}" in
  --list) grep -v '^#' "$here/manifest.tsv" | cut -f1,2; exit 0 ;;
  --only) mode=only; arg=$2 ;;
  --from) mode=from; arg=$2 ;;
  "") ;;
  *) echo "usage: replay.sh [--list | --only ID | --from ID]" >&2; exit 2 ;;
esac
source "$here/common.sh"
if [[ $mode == all ]]; then
  mkdir -p "$WORK"
  [[ -z $(ls -A "$WORK") ]] || { echo "WORK is not empty: $WORK" >&2; exit 2; }
fi
mkdir -p "$WORK/steplogs"
[[ -f "$WORK/steps.tsv" ]] || printf 'id\texit\twall_s\tstart_utc\tend_utc\n' > "$WORK/steps.tsv"
started=0; [[ $mode != from ]] && started=1
while IFS=$'\t' read -r id dir cmd; do
  [[ -z $id || $id == \#* ]] && continue
  [[ $mode == from && $id == "$arg" ]] && started=1
  [[ $mode == only && $id != "$arg" ]] && continue
  [[ $started == 1 ]] || continue
  mkdir -p "$WORK/$dir"
  s=$(date -u +%FT%TZ); t0=$(date +%s.%N)
  echo "== $id ($dir) $s"
  ( cd "$WORK/$dir" && bash -c "source '$here/common.sh'; $cmd" ) > "$WORK/steplogs/$id.log" 2>&1
  rc=$?
  t1=$(date +%s.%N)
  printf '%s\t%s\t%.1f\t%s\t%s\n' "$id" "$rc" "$(echo "$t1 - $t0" | bc)" "$s" "$(date -u +%FT%TZ)" >> "$WORK/steps.tsv"
  tail -n 3 "$WORK/steplogs/$id.log"
  if [[ $rc != 0 ]]; then echo "STEP FAILED: $id (exit $rc)"; exit $rc; fi
done < "$here/manifest.tsv"
echo "replay finished"

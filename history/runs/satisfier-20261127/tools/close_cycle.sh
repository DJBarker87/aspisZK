#!/bin/bash
# One focused compile for the close pass: deploy the committed revision, launch
# one module through run.sh (turn.sh admission, 5G/6G cap, swap 0), then wait
# for the DONE marker by polling every 30 s with short ssh calls.
set -eu
: "${BUILD_SSH:?live destination required}"
label=${1:?}; module=${2:?}
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/deploy.sh"
bash "$here/run.sh" "$label" "$module"
for i in $(seq 1 40); do
  sleep 30
  out=$(bash "$here/poll.sh" "$label" 2>&1 || true)
  if printf '%s\n' "$out" | grep -q "^$label done"; then printf '%s\n' "$out"; exit 0; fi
done
echo "$label still pending after 20 minutes"

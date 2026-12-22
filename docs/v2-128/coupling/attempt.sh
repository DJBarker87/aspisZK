#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
# Build only the missing dependencies of the single-attempt result and contracts.
targets=$(awk '$1=="CopyHelperRefine5"{start=1} start{print $1} $1=="Prover5End"{exit}' "$here/../compose/runs.tsv")
for n in $targets Contracts7 Contracts8 Contracts9 Generalise9 Trees9 Opening9 Attempt9 Boundary10 Contracts11; do
  if [[ ! -f lib/$n.olean ]]; then
    bash "$here/check.sh" "$n"
  fi
done

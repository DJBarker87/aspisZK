#!/usr/bin/env bash
# VERIFIER_RAW and PROVER_RAW point to the PIN-5 translation directories.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=${1:?Supply a fresh directory}
bash "$here/../prover9/stage.sh" "$root"
cd "$root/work"
cp "$here/../prover8/Blocks8.lean" "$here"/*.lean src/
for script in salt frames; do
  python3 -B "$here/$script.py" src
  python3 -B "$here/$script.py" src --check
done
(cd src && awk 'NR>1 {print $6 "  " $1 ".lean"}' "$here/runs.tsv" | shasum -a 256 --quiet -c -)

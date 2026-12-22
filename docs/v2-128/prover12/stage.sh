#!/usr/bin/env bash
# Supply the PIN-5 translations and a fresh absolute destination.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=${1:?Supply a fresh directory}
bash "$here/../prover11/stage.sh" "$root"
cd "$root/work"
cp "$here"/*.lean src/
for script in reflect lanes weights seeds domain geometry project cubic opening; do
  python3 -B "$here/$script.py" src
  python3 -B "$here/$script.py" src --check
done
(cd src && awk 'NR>1 {print $6 "  " $1 ".lean"}' "$here/runs.tsv" | shasum -a 256 --quiet -c -)

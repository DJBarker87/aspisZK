#!/usr/bin/env bash
# Run from the repository after the V2-PIN-5 gate.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
dest=${1:?fresh destination}
bash "$here/../prover12/stage.sh" "$dest"
cd "$dest/work"
cp "$here/../prover13/Compression13.lean" "$here"/*.lean src/
cp "$here/../prover12/runs.tsv" ../frozen/port5b/compiled6.sha256 .
cp "$here/../prover12/axioms.tsv" prior.tsv
for gen in generate port transcript data folds numeric challenges records terminal; do
    python3 -B "$here/$gen.py" src
    python3 -B "$here/$gen.py" src --check
done
cp "$here"/{scope.sh,one.sh,part.sh,workers.py,deps.py,prepare.sh,finish.sh,receipts.py} .
git -C "$here" rev-parse HEAD >revision

#!/usr/bin/env bash
# Supply an unused parent directory, with VERIFIER_RAW and PROVER_RAW set.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
v2=$(dirname "$here")
rev=9ae759e374c2d74ef3da8f733ce47711305bd409
root=${1:?Supply a fresh directory}
mkdir "$root"
root=$(cd "$root" && pwd)
frozen=$root/frozen
mkdir "$frozen"
git -C "$v2/../.." archive "$rev:docs/v2-128" | tar -xf - -C "$frozen" --exclude=wallet --exclude=compose
python3 -B "$frozen/port5b/stage.py" --compiled-only --with-prover5 \
  --pin5-verifier-dir "${VERIFIER_RAW:?}" --pin5-prover-dir "${PROVER_RAW:?}" "$root/work"
cd "$root/work"
COMPOSE_PROVER="$v2/compose/Prover.lean" bash "$frozen/prover8/check.sh" --sources
cp "$here"/*.lean src/
for script in recording overlay lanes front withdrawal final_words oracle; do
  python3 -B "$here/$script.py" src
  python3 -B "$here/$script.py" src --check
done
bash "$here/check.sh" --sources
python3 -B "$here/audit.py" src/AspisV2Prover/Funs.lean

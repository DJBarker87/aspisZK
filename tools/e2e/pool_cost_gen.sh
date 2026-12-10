#!/bin/bash
# Generate (or, with --check, validate) the Pool Poseidon2 cost mirrors and simulation theorems.
#   tools/e2e/pool_cost_gen.sh          regenerate proofs/end-to-end/E2EPoolCostMirrors.lean and E2EPoolCostProofs.lean
#   tools/e2e/pool_cost_gen.sh --check  regenerate to a temporary directory and fail if the committed files differ
set -euo pipefail
cd "$(dirname "$0")/../.."
FUNS=proofs/extracted/pool-v2-notes/src/AspisX2/Funs.lean
T=tools/e2e
OUT=proofs/end-to-end
if [ "${1:-}" = "--check" ]; then OUT=$(mktemp -d); fi
python3 -I $T/gen_pool_cost_mirrors.py $FUNS $T/pool_reach.txt "$OUT/.mirrors.body" >/dev/null
cat $T/pool_mirrors_header.lean "$OUT/.mirrors.body" > "$OUT/E2EPoolCostMirrors.lean"
python3 -I $T/gen_pool_cost_proofs.py $FUNS $T/pool_reach.txt $T/pool_costs.tsv $T/pool_manual.lean "$OUT/.proofs.body" >/dev/null
cat $T/pool_proofs_header.lean "$OUT/.proofs.body" > "$OUT/E2EPoolCostProofs.lean"
rm -f "$OUT/.mirrors.body" "$OUT/.proofs.body"
if [ "${1:-}" = "--check" ]; then
  diff -q "$OUT/E2EPoolCostMirrors.lean" proofs/end-to-end/E2EPoolCostMirrors.lean
  diff -q "$OUT/E2EPoolCostProofs.lean" proofs/end-to-end/E2EPoolCostProofs.lean
  ! grep -q "sorry" "$OUT/E2EPoolCostProofs.lean"
  echo "pool_cost_gen --check: committed files equal generator output, no sorry"
fi

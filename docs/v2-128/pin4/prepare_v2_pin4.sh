#!/usr/bin/env bash
# Reconstruct the complete Aspis V2-PIN-4 candidate (Option D1 / B1_packed)
# verifier + Pool source tree from pinned base Git commit
# 43efee80665356da7e07ca4cbb9617f7f1f01cbc.
#
# Applies `pin3/prepare_v2_pin3.sh` followed by `pin4/faerie_v2_pin4.py --mode verifier-pool`.
# Leaves programs/aspis-pool/, pair_forest_accounts.rs, and f5w24_types.rs untouched.
#
# Usage: bash docs/v2-128/pin4/prepare_v2_pin4.sh <new_output_dir>
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
v2root=$(cd "$here/.." && pwd)
out=${1:?supply a new directory}

bash "$v2root/pin3/prepare_v2_pin3.sh" "$out"
cd "$out/source"
python3 "$here/faerie_v2_pin4.py" . --mode verifier-pool
if [[ -f "$here/pin4-sources.sha256" ]]; then
    sha256sum -c "$here/pin4-sources.sha256"
fi
echo "Reconstructed Aspis V2-PIN-4 (verifier-pool) tree at $out/source"

#!/usr/bin/env bash
# Reconstruct the complete Aspis V2-PIN-5 candidate (Option B3: domain-separated
# pair leaf with explicit occupancy bit, delta = 0) verifier + Pool source tree
# from pinned base Git commit 43efee80665356da7e07ca4cbb9617f7f1f01cbc.
#
# Applies `pin4/prepare_v2_pin4.sh` followed by `pin5/sentinel_v2_pin5.py --mode verifier-pool`.
#
# Usage: bash docs/v2-128/pin5/prepare_v2_pin5.sh <new_output_dir>
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
v2root=$(cd "$here/.." && pwd)
out=${1:?supply a new directory}

bash "$v2root/pin4/prepare_v2_pin4.sh" "$out"
cd "$out/source"
python3 "$here/sentinel_v2_pin5.py" . --mode verifier-pool
if [[ -f "$here/pin5-sources.sha256" ]]; then
    sha256sum -c "$here/pin5-sources.sha256"
fi
echo "Reconstructed Aspis V2-PIN-5-CANDIDATE (verifier-pool) tree at $out/source"

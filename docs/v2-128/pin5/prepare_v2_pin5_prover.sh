#!/usr/bin/env bash
# Reconstruct the complete Aspis V2-PIN-5 candidate (Option B3: domain-separated
# pair leaf with explicit occupancy bit, delta = 0) prover source tree from
# pinned base Git commit 43efee80665356da7e07ca4cbb9617f7f1f01cbc.
#
# Applies `pin4/prepare_v2_pin4_prover.sh` followed by `pin5/sentinel_v2_pin5.py --mode prover`.
#
# Usage: bash docs/v2-128/pin5/prepare_v2_pin5_prover.sh <new_output_dir>
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
v2root=$(cd "$here/.." && pwd)
out=${1:?supply a new directory}

bash "$v2root/pin4/prepare_v2_pin4_prover.sh" "$out"
cd "$out/source"
python3 "$here/sentinel_v2_pin5.py" . --mode prover
if [[ -f "$here/pin5-prover-sources.sha256" ]]; then
    sha256sum -c "$here/pin5-prover-sources.sha256"
fi
echo "Reconstructed Aspis V2-PIN-5-CANDIDATE (prover) tree at $out/source"

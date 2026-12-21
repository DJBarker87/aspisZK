#!/usr/bin/env bash
# Reconstruct the complete Aspis V2-PIN-3 (Faerie Gold) verifier + Pool source tree
# from pinned base Git commit 43efee80665356da7e07ca4cbb9617f7f1f01cbc.
#
# Applies `pin2/prepare_v2_pin2.sh` followed by `pin3/faerie_v2_pin3.py --mode verifier-pool`.
# Leaves all V2-PIN-1 and V2-PIN-2 manifests untouched.
#
# Usage: bash docs/v2-128/pin3/prepare_v2_pin3.sh <new_output_dir>
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
v2root=$(cd "$here/.." && pwd)
out=${1:?supply a new directory}

bash "$v2root/pin2/prepare_v2_pin2.sh" "$out"
cd "$out/source"
python3 "$here/faerie_v2_pin3.py" . --mode verifier-pool
if [[ -f "$here/pin3-sources.sha256" ]]; then
    sha256sum -c "$here/pin3-sources.sha256"
fi
echo "Reconstructed Aspis V2-PIN-3 (verifier-pool) tree at $out/source"

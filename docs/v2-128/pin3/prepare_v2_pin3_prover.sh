#!/usr/bin/env bash
# Reconstruct the complete Aspis V2-PIN-3 (Faerie Gold) prover source tree
# from pinned base Git commit 43efee80665356da7e07ca4cbb9617f7f1f01cbc.
#
# Applies `prepare_v2_zkfix.sh`, `v2_private_rank.py`, `extract/rewrite.py --prover`,
# `extract/prover.py`, and `pin3/faerie_v2_pin3.py --mode prover`.
#
# Usage: bash docs/v2-128/pin3/prepare_v2_pin3_prover.sh <new_output_dir>
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
v2root=$(cd "$here/.." && pwd)
out=${1:?supply a new directory}

bash "$v2root/prepare_v2_zkfix.sh" "$out"
cd "$out/source"
python3 "$v2root/v2_private_rank.py" .
sha256sum -c "$v2root/p11-sources.sha256"
python3 "$v2root/extract/rewrite.py" --prover
python3 "$v2root/extract/prover.py"
sha256sum -c "$v2root/extract/prover-sources.sha256"
python3 "$here/faerie_v2_pin3.py" . --mode prover
if [[ -f "$here/pin3-prover-sources.sha256" ]]; then
    sha256sum -c "$here/pin3-prover-sources.sha256"
fi
echo "Reconstructed Aspis V2-PIN-3 (prover) tree at $out/source"

#!/usr/bin/env bash
# Reconstruct the complete Aspis V2-PIN-2 source tree from pinned Rust base
# commit 43efee80665356da7e07ca4cbb9617f7f1f01cbc.
#
# Applies V2-PIN-1 Stages 0..9 (`prepare_v2_record.sh`), Stage 11 verifier
# extraction rewrites (`extract/rewrite.py`, `extract/legacy.py`), and the
# V2-PIN-2 Pool overlay (`pin2/pool_v2_pin2.py`). Leaves verifier and prover
# crates byte-identical to V2-PIN-1.
#
# Usage: bash docs/v2-128/pin2/prepare_v2_pin2.sh <new_output_dir>
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
v2root=$(cd "$here/.." && pwd)
out=${1:?supply a new directory}

bash "$v2root/prepare_v2_record.sh" "$out"
cd "$out/source"
python3 "$v2root/extract/rewrite.py"
python3 "$v2root/extract/legacy.py"
sha256sum -c "$v2root/extract/rewritten.sha256"
python3 "$here/pool_v2_pin2.py" .
if [[ -f "$here/pool-sources.sha256" ]]; then
    sha256sum -c "$here/pool-sources.sha256"
fi
echo "Reconstructed Aspis V2-PIN-2 tree at $out/source"

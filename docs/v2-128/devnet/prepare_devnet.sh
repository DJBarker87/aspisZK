#!/usr/bin/env bash
# Reconstruct the complete Aspis V2 F5H-A2T + w24-lifecycle source tree from
# pinned Rust base commit 43efee80665356da7e07ca4cbb9617f7f1f01cbc.
#
# Usage: bash docs/v2-128/devnet/prepare_devnet.sh <new_output_dir>
set -euo pipefail
devnet_dir=$(cd "$(dirname "$0")" && pwd)
v2_dir=$(cd "$devnet_dir/.." && pwd)
out=${1:?supply a new directory}

bash "$v2_dir/prepare_arity.sh" "$out" a2t
cd "$out/source"
cp "$devnet_dir/w24_lifecycle.py" .
python3 w24_lifecycle.py
if [ -d stage/proofs/emission/r1-cost-probe/src/bin ]; then
    cp "$devnet_dir/w24_lifecycle_negative.rs" stage/proofs/emission/r1-cost-probe/src/bin/
    cp "$devnet_dir/v2_rpc_helper.rs" stage/proofs/emission/r1-cost-probe/src/bin/
fi
if [ -f "$devnet_dir/devnet-sources.sha256" ]; then
    cp "$devnet_dir/devnet-sources.sha256" .
    shasum -a 256 -c devnet-sources.sha256
fi
echo "Reconstructed F5H-A2T + w24-lifecycle tree at $out/source"

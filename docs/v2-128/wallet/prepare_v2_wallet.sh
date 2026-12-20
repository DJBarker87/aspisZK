#!/usr/bin/env bash
# Reconstruct the Aspis V2 browser wallet workspace from pinned Rust base commit
# 43efee80665356da7e07ca4cbb9617f7f1f01cbc:
#   1. prepare_v2_zkfix.sh  (V2-PIN-1 record + CSPRNG seed + uniform rejection sampling)
#   2. v2_private_rank.py   (pinned AspisV2Prover private rank guard)
#   3. pin2/pool_v2_pin2.py (pinned V2-PIN-2 width-24 Pool codecs and B1 markers)
#   4. wallet/wallet_v2_overlay.py (v2-browser-wallet + v2-wallet-service; V1 untouched)
#
# Usage: bash docs/v2-128/wallet/prepare_v2_wallet.sh <new_output_dir>
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
v2root=$(cd "$here/.." && pwd)
repo=$(cd "$v2root/../.." && pwd)
out=${1:?supply a new output directory}
BASE=43efee80665356da7e07ca4cbb9617f7f1f01cbc

bash "$v2root/prepare_v2_zkfix.sh" "$out"
git -C "$repo" archive "$BASE" demo-solflare-browser | tar -x -C "$out/source"
cd "$out/source"
python3 "$v2root/v2_private_rank.py" .
python3 "$v2root/pin2/pool_v2_pin2.py" .
python3 "$here/wallet_v2_overlay.py" . "$here"
echo "Reconstructed Aspis V2 wallet tree at $out/source"

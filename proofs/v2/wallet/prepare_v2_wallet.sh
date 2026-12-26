#!/usr/bin/env bash
# Reconstruct the Aspis V2 browser wallet workspace from pinned Rust base commit
# 43efee80665356da7e07ca4cbb9617f7f1f01cbc targeting V2-PIN-5 (Option B3):
#   1. prepare_v2_zkfix.sh                 (V2-PIN-1 record + CSPRNG seed + uniform rejection sampling)
#   2. v2_private_rank.py                  (pinned AspisV2Prover private rank guard)
#   3. extract/rewrite.py --prover +       (pinned AspisV2Prover Aeneas-translatable prover forms)
#      extract/prover.py
#   4. pin2/pool_v2_pin2.py                (width-24 Pool codecs and B1 markers)
#   5. pin3/faerie_v2_pin3.py --mode prover + Pool error/pair_forest_w24 patches (V2-PIN-3)
#   6. pin4/faerie_v2_pin4.py --mode prover (V2-PIN-4 Option D1 parallel salt squeezes)
#   7. pin5/sentinel_v2_pin5.py --mode prover + Pool pair_forest_w24 Option B3 patch (V2-PIN-5)
#   8. wallet/wallet_v2_overlay.py         (v2-browser-wallet + v2-wallet-service; V1 untouched)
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
sha256sum -c "$v2root/p11-sources.sha256"
python3 "$v2root/extract/rewrite.py" --prover
python3 "$v2root/extract/prover.py"
sha256sum -c "$v2root/extract/prover-sources.sha256"
python3 "$v2root/pin2/pool_v2_pin2.py" .
python3 "$v2root/pin3/faerie_v2_pin3.py" . --mode prover
sha256sum -c "$v2root/pin3/pin3-prover-sources.sha256"
python3 - "$v2root/pin3/faerie_v2_pin3.py" <<'PY'
import importlib.util, pathlib, sys
spec = importlib.util.spec_from_file_location("faerie_v2_pin3", sys.argv[1])
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
root = pathlib.Path(".").resolve()
mod.patch_pool_error(root)
mod.patch_pool_w24(root)
PY
grep -E ' (programs/aspis-pool/src/error\.rs|programs/aspis-pool/src/pair_forest_w24\.rs)$' "$v2root/pin3/pin3-sources.sha256" | sha256sum -c -
python3 "$v2root/pin4/faerie_v2_pin4.py" . --mode prover
if [[ -f "$v2root/pin4/pin4-prover-sources.sha256" ]]; then
    sha256sum -c "$v2root/pin4/pin4-prover-sources.sha256"
fi
python3 "$v2root/pin5/sentinel_v2_pin5.py" . --mode prover
if [[ -f "$v2root/pin5/pin5-prover-sources.sha256" ]]; then
    sha256sum -c "$v2root/pin5/pin5-prover-sources.sha256"
fi
python3 - "$v2root/pin5/sentinel_v2_pin5.py" <<'PY'
import importlib.util, pathlib, sys
spec = importlib.util.spec_from_file_location("sentinel_v2_pin5", sys.argv[1])
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
root = pathlib.Path(".").resolve()
mod.patch_pool_w24(root)
PY
grep -E ' programs/aspis-pool/src/pair_forest_w24\.rs$' "$v2root/pin5/pin5-sources.sha256" | sha256sum -c -
python3 "$here/wallet_v2_overlay.py" . "$here"
echo "Reconstructed Aspis V2-PIN-5 wallet tree at $out/source"

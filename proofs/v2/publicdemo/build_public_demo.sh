#!/usr/bin/env bash
# Reproducible static build of both public Aspis V2 browser wallets (Devnet + Edgenet ML-DSA-44)
# using the single canonical WASM recipe build/programs/build-v2-wasm.sh.
#
# Usage (on build host, inside capped systemd scopes):
#   SRC_MAIN=/path/to/src WORK_DIR=/path/to/work WASM_BINDGEN=/path/to/wasm-bindgen \
#     OUT_DIR=/path/to/release bash build_public_demo.sh [--verify-reproducible]
set -euo pipefail

SRC_MAIN=${SRC_MAIN:?set SRC_MAIN (clean checkout of client-r19)}
WORK_DIR=${WORK_DIR:?set WORK_DIR (scratch directory for Cargo targets)}
OUT_DIR=${OUT_DIR:?set OUT_DIR (staged release directory)}
WASM_BINDGEN=${WASM_BINDGEN:?set WASM_BINDGEN (path to wasm-bindgen 0.2.130)}
OVERLAY_DIR=${OVERLAY_DIR:-$(cd "$(dirname "$0")" && pwd)}
EXTRA_WASM_ARGS=("$@")

export PATH="$HOME/.cargo/bin:$(dirname "$WASM_BINDGEN"):$PATH"
export PYTHONDONTWRITEBYTECODE=1

mkdir -p "$WORK_DIR/logs" "$OUT_DIR"

# 1. Build Devnet WASM via canonical recipe
bash "$SRC_MAIN/build/programs/build-v2-wasm.sh" \
  --src "$SRC_MAIN" \
  --work "$WORK_DIR/wasm-devnet" \
  --out "$WORK_DIR/pkg-devnet" \
  --variant devnet \
  --wasm-bindgen "$WASM_BINDGEN" \
  "${EXTRA_WASM_ARGS[@]}"

DEV_WASM="$WORK_DIR/pkg-devnet/v2_browser_wallet_bg.wasm"
DEV_SRI="sha256-$(openssl dgst -sha256 -binary "$DEV_WASM" | base64 -w0)"
DEV_SHA=$(sha256sum "$DEV_WASM" | awk '{print $1}')
echo "devnet wasm sha256=$DEV_SHA sri=$DEV_SRI bytes=$(stat -c %s "$DEV_WASM")"

# 2. Build Edgenet ML-DSA-44 WASM via canonical recipe
bash "$SRC_MAIN/build/programs/build-v2-wasm.sh" \
  --src "$SRC_MAIN" \
  --work "$WORK_DIR/wasm-edgenet" \
  --out "$WORK_DIR/pkg-edgenet" \
  --variant edgenet \
  --wasm-bindgen "$WASM_BINDGEN" \
  "${EXTRA_WASM_ARGS[@]}"

EDG_WASM="$WORK_DIR/pkg-edgenet/v2_browser_wallet_bg.wasm"
EDG_SRI="sha256-$(openssl dgst -sha256 -binary "$EDG_WASM" | base64 -w0)"
EDG_SHA=$(sha256sum "$EDG_WASM" | awk '{print $1}')
echo "edgenet wasm sha256=$EDG_SHA sri=$EDG_SRI bytes=$(stat -c %s "$EDG_WASM")"

# 3. Assemble static web trees (devnet directly from v2-browser-wallet/web,
#    edgenet via the two Edgenet JS overlays) and install the canonical pkg outputs.
EDG_WEB_STAGE="$WORK_DIR/edgenet-web-stage"
rm -rf "$EDG_WEB_STAGE" "$OUT_DIR/web-devnet" "$OUT_DIR/web-edgenet"
mkdir -p "$EDG_WEB_STAGE"
cp -R "$SRC_MAIN/v2-browser-wallet" "$EDG_WEB_STAGE/v2-browser-wallet"
python3 -B "$SRC_MAIN/proofs/v2/edgenetpq/edgenet_browser_pq_overlay.py" "$EDG_WEB_STAGE" >"$WORK_DIR/logs/edgenet_web_overlays.log" 2>&1
python3 -B "$SRC_MAIN/proofs/v2/r17/edgenet_browser_r17_overlay.py" "$EDG_WEB_STAGE" >>"$WORK_DIR/logs/edgenet_web_overlays.log" 2>&1

cp -R "$SRC_MAIN/v2-browser-wallet/web" "$OUT_DIR/web-devnet"
cp -R "$EDG_WEB_STAGE/v2-browser-wallet/web" "$OUT_DIR/web-edgenet"
rm -rf "$OUT_DIR/web-devnet/pkg" "$OUT_DIR/web-edgenet/pkg"
cp -R "$WORK_DIR/pkg-devnet" "$OUT_DIR/web-devnet/pkg"
cp -R "$WORK_DIR/pkg-edgenet" "$OUT_DIR/web-edgenet/pkg"
rm -rf "$EDG_WEB_STAGE"

python3 -B "$OVERLAY_DIR/public_demo_overlay.py" "$OUT_DIR/web-devnet" --cluster devnet --wasm-integrity "$DEV_SRI"
python3 -B "$OVERLAY_DIR/public_demo_overlay.py" "$OUT_DIR/web-edgenet" --cluster edgenet --wasm-integrity "$EDG_SRI"

# 4. Scan both built bundles for secrets, private paths, and SRI integrity
python3 -B "$OVERLAY_DIR/scan_bundle.py" \
  --devnet "$OUT_DIR/web-devnet" \
  --edgenet "$OUT_DIR/web-edgenet" \
  --out "$WORK_DIR/logs/bundle_scan.json"

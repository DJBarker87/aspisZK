#!/usr/bin/env bash
# Reconstruct, build (release), and start the open-source Aspis V2 relayer (Client R17)
# directly from the repository with one command and zero hard-coded owner keys or hosts.
#
# Usage:
#   bash docs/v2-128/r17/run_relayer.sh <relayer-config.json> [--build-dir DIR] [--build-only]
set -euo pipefail

if [[ $# -lt 1 ]]; then
    echo "Usage: bash docs/v2-128/r17/run_relayer.sh <relayer-config.json> [--build-dir DIR] [--build-only]" >&2
    exit 2
fi

CFG=""
BUILD_DIR=""
BUILD_ONLY=0
while [[ $# -gt 0 ]]; do
    case "$1" in
        --build-dir) BUILD_DIR="$2"; shift 2 ;;
        --build-only) BUILD_ONLY=1; shift ;;
        -h|--help)
            echo "Usage: bash docs/v2-128/r17/run_relayer.sh <relayer-config.json> [--build-dir DIR] [--build-only]"
            exit 0
            ;;
        *)
            if [[ -z "$CFG" ]]; then CFG="$1"; shift; else echo "unexpected argument: $1" >&2; exit 2; fi
            ;;
    esac
done

ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
V="$ROOT/docs/v2-128"
BUILD_DIR="${BUILD_DIR:-$ROOT/.aspis-relayer-r17}"
SRC="$BUILD_DIR/src"
BIN="$BUILD_DIR/target/release/relayer_v2"

if [[ ! -x "$BIN" ]]; then
    mkdir -p "$BUILD_DIR"
    PATCH_ARG='patch.crates-io.solana-system-interface.path="demo-solflare-browser/vendor/solana-system-interface-1.0.0"'
    if [[ -L "$ROOT/docs/v2-128" && -d "$ROOT/proofs/v2" && -d "$ROOT/cli-wallet" ]]; then
        (
            cd "$ROOT"
            CARGO_TARGET_DIR="$BUILD_DIR/target" cargo build --release --locked -j2 -p v2-wallet-service --bin relayer_v2 --config "$PATCH_ARG"
        )
    else
        rm -rf "$SRC"
        python3 -B - "$ROOT" "$SRC" <<'PY'
import shutil, sys
from pathlib import Path
root, dst = Path(sys.argv[1]), Path(sys.argv[2])
ign = shutil.ignore_patterns("target", "__pycache__", "node_modules")
dst.mkdir(parents=True, exist_ok=True)
for name in ("Cargo.toml", "Cargo.lock"):
    shutil.copy2(root / name, dst / name)
for sub in ("crates", "programs", "xtask", "history/probes/poseidon-pair-probe/program", "demo-solflare-browser/vendor", "v2-browser-wallet", "v2-wallet-service", "docs/v2-128/hardening", "docs/v2-128/cli-wallet", "docs/v2-128/wallet/litesvm-rpc"):
    if (root / sub).exists():
        (dst / sub).parent.mkdir(parents=True, exist_ok=True)
        shutil.copytree(root / sub, dst / sub, ignore=ign)
PY
        SRI_R15="sha256-txfvMEmew0faQuxxs4T7m4ppXLzwyHhIb8C2rVtpUS8="
        SRI_PIN9="sha256-5T6DuFNRK1nFaF2X22n04ZJ32EVxsTEgvOofSOBToLM="
        python3 -B "$V/pin18/v2_pin6.py" "$SRC" --mode client --wasm-integrity "$SRI_R15" >/dev/null
        python3 -B "$V/pin20/v2_wallet13.py" "$SRC" >/dev/null
        python3 -B "$V/pin22/v2_wallet14.py" "$SRC" >/dev/null
        python3 -B "$V/vaultbump/client.py" "$SRC" >/dev/null
        python3 -B "$V/pin23/v2_wallet15.py" "$SRC" >/dev/null
        python3 -B "$V/pin24/v2_wallet16.py" "$SRC" >/dev/null
        python3 -B "$V/pin9/overlay_pin9.py" "$SRC" client --wasm-integrity "$SRI_PIN9" >/dev/null
        python3 -B "$V/r17/v2_wallet17.py" "$SRC" --skip-wasm-integrity >/dev/null

        (
            cd "$SRC"
            CARGO_TARGET_DIR="$BUILD_DIR/target" cargo build --release -j2 -p v2-wallet-service --bin relayer_v2 --config "$PATCH_ARG"
        )
    fi
fi

if [[ "$BUILD_ONLY" -eq 1 ]]; then
    echo "Built relayer_v2 at $BIN"
    exit 0
fi

if [[ -z "$CFG" || ! -f "$CFG" ]]; then
    echo "error: relayer config file not found: $CFG" >&2
    exit 2
fi

exec "$BIN" "$CFG"

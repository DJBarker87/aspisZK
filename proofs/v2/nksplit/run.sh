#!/usr/bin/env bash
# Run in a fresh sibling of the prepared PIN-6 workspace on the Linux build host.
# Put the pinned Cargo, SBF and wasm-bindgen binaries on PATH first.
set -euo pipefail
umask 077
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 RAYON_NUM_THREADS=2
D=$(realpath "$(dirname "$0")")
V=$(dirname "$D")
P=$(realpath "${1:?PIN-6 workspace}")
CHROME=$(realpath "${2:?headless Chrome binary}")
W=$PWD
mkdir logs elf client
scope() {
    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 "$@"
}
measure() {
    local tag=$1
    shift
    scope /usr/bin/time -f '%x %e %M %W' -o "$W/logs/$tag.time" "$@" >"$W/logs/$tag.log" 2>&1
}
copy_tree() {
    scope rsync -ar --exclude='*key*json' --exclude='*.pem' --exclude='*.env*' \
        --exclude='node_modules' --exclude='*.olean' "$@"
}
copy_tree "$P"/{harness,harness-target,src6n,elf-aux} .
copy_tree "$P"/client9/{.cargo,Cargo.toml,Cargo.lock,crates,v2-browser-wallet,programs,history,xtask,v2-wallet-service,demo-solflare-browser,target} client/
mkdir -p client/docs/v2-128
copy_tree "$P"/client9/docs/v2-128/{cli-wallet,hardening} client/docs/v2-128/
# Reconstruct the R12 CLI test input before checking the R13 preimages.
python3 -B - "$V" <<'PY'
import sys
from pathlib import Path
v = Path(sys.argv[1])
sys.path.insert(0,str(v/"pin18"))
from v2_pin6 import client_cli_matrix
f = Path("cli-wallet/test_cli_wallet_matrix.py")
(Path("client/docs/v2-128")/f).write_text(client_cli_matrix((v/f).read_text()))
PY
python3 -B "$V/pin20/v2_wallet13.py" client
pool=$P/elf6/pool_d6.so
ver=$W/elf/aspis_r1_cost_probe_program.so
test "$(sha256sum "$pool" | cut -d' ' -f1)" = "$(awk '$1=="aspis_pool.so"{print $3}' "$V/pin18/pin18-elf.tsv")"
(cd src6n && grep -E 'f5w24_(copy|weights|terminal|format)\.rs$|/poseidon24\.rs$|r1_pool_adapter_w24\.rs$' "$V/pin18/pin18-sources.sha256" | sha256sum -c -)
python3 -B "$D/overlay.py" src6n sbf
python3 -B "$D/overlay.py" harness harness
python3 -B "$D/overlay.py" client client
(
    cd src6n
    export CARGO_TARGET_DIR=$W/sbf-target CARGO_PROFILE_RELEASE_LTO=fat
    export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 CARGO_PROFILE_RELEASE_OPT_LEVEL=2
    measure sbf cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml \
        --sbf-out-dir "$W/elf" --features aspis --tools-version v1.57 --arch v3 --offline -j 2 -- --locked
)
# The prepared harness script includes its own 6/8 GiB scope and release features.
sed 's/-j 3/-j 2/' "$P/build_harness.sh" >build_harness.sh
bash build_harness.sh v2_pin6_lifecycle_matrix v2_pin6_worst_cu
grep -q '^0 ' logs/build_harness.time
matrix=harness-target/release/v2_pin6_lifecycle_matrix
args=("$pool" "$ver" elf-aux/spl_noop.so)
measure matrix "$matrix" "${args[@]}" logs/matrix.json cache
measure rejections env NK_NEG=1 "$matrix" "${args[@]}" logs/rejections.json invalid
measure worst harness-target/release/v2_pin6_worst_cu "${args[@]}" logs/worst.json 1500000
measure check python3 -B "$D/check.py"
(
    cd client
    export CARGO_TARGET_DIR=$PWD/target
    export RUSTFLAGS="--remap-path-prefix=$HOME=BUILD_USER --remap-path-prefix=$PWD=. -C target-feature=+simd128,+bulk-memory"
    measure wasm cargo +stable build -p v2-browser-wallet --release --offline -j2 \
        --target wasm32-unknown-unknown --lib \
        --config 'patch.crates-io.solana-system-interface.path="demo-solflare-browser/vendor/solana-system-interface-1.0.0"'
    measure bindgen wasm-bindgen --target web --no-typescript --out-dir ../pkg \
        target/wasm32-unknown-unknown/release/v2_browser_wallet.wasm
)
scope /usr/bin/time -f '%x %e %M %W' -o logs/browser.time python3 -B "$D/chrome.py" "$CHROME" \
    >logs/browser.jsonl 2>logs/browser.err
measure replay "$matrix" "${args[@]}" logs/replay.json browser-cache
python3 -B "$D/receipt.py" >receipt.json

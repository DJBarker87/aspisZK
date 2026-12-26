#!/usr/bin/env bash
# Run inside a capped scope from the directory containing tree/, bins/ and the PIN-6 ELFs.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd)
root=$PWD
export CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
export RUSTFLAGS="--remap-path-prefix=$HOME=BUILD_USER --remap-path-prefix=$root/tree=."
export CARGO_TARGET_DIR="$root/target"
run() {
    local name=$1
    shift
    /usr/bin/time -f '%x %e %M %W' -o "$root/$name.time" "$@" >"$root/$name.log" 2>&1 || {
        echo "Failed $name" >&2
        return 1
    }
    echo "$name $(cat "$root/$name.time")"
}
python3 -B "$here/overlay.py" tree
cd tree
opts=(--release --offline -j2)
run tests cargo +1.94.1 test -p v2-browser-wallet --lib "${opts[@]}" --locked notice
grep -Fq 'test notice::tests::authenticated_context_and_freshness ... ok' "$root/tests.log"
grep -Fq 'test notice::tests::pending_across_empty_pages_restart_and_limits ... ok' "$root/tests.log"
run feed cargo +1.94.1 test -p v2-wallet-service --bin relayer_v2 "${opts[@]}" --locked bounded_mailbox
grep -Fq 'test mailbox::bounded_mailbox ... ok' "$root/feed.log"
run relay cargo +1.94.1 build -p v2-wallet-service --bin relayer_v2 "${opts[@]}" --locked
cp "$root/target/release/relayer_v2" "$root/bins/"
(
    cd docs/v2-128/cli-wallet
    export CARGO_TARGET_DIR="$root/cli-target"
    run split cargo +1.94.1 test "${opts[@]}" --locked split_tests
    grep -Fq 'test split_tests::require_exact_confirmation ... ok' "$root/split.log"
    run cli cargo +1.94.1 build "${opts[@]}" --locked
    cp "$CARGO_TARGET_DIR/release/cli_wallet_v2" "$root/bins/"
)
(
    export RUSTFLAGS="$RUSTFLAGS -C target-feature=+simd128,+bulk-memory"
    cp Cargo.lock "$root/native.lock"
    trap 'cp "$root/native.lock" Cargo.lock' EXIT
    run wasm cargo +stable build -p v2-browser-wallet "${opts[@]}" --target wasm32-unknown-unknown --lib \
        --config 'patch.crates-io.solana-system-interface.path="demo-solflare-browser/vendor/solana-system-interface-1.0.0"'
    run bind wasm-bindgen --target web --no-typescript --out-dir v2-browser-wallet/web/pkg \
        "$root/target/wasm32-unknown-unknown/release/v2_browser_wallet.wasm"
    python3 -B "$here/overlay.py" . --integrity
)
sha256sum --quiet -c "$here/../xclient6/closure-sources6.sha256"
run sri node --test v2-browser-wallet/test/wasm-sri-v2.test.mjs

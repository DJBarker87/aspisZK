#!/usr/bin/env bash
# Args: clean source export, new workspace, private native cache.
source "$(dirname "$0")/common.sh"
tree=$(realpath "${1:?source}")
mkdir "${2:?output}"
out=$(realpath "$2")
CARGO_TARGET_DIR=$(realpath -m "${3:?cache}")
export CARGO_TARGET_DIR
unset RUSTFLAGS CARGO_PROFILE_RELEASE_CODEGEN_UNITS CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS RUSTUP_TOOLCHAIN
for mode in folded candidate; do
    mkdir "$out/$mode"
    cp -R "$tree/." "$out/$mode/"
    cd "$out/$mode"
    sha256sum --quiet -c "$v2/pin10/folded-client.sha256"
    sha256sum --quiet -c "$v2/pin5/pin5-prover-sources.sha256"
    if [[ $mode == candidate ]]; then
        python3 -B "$here/overlay.py" .
        sha256sum --quiet -c "$here/candidate.sha256"
    fi
    # Invalidate the local crates in the shared native cache for each build.
    awk '/\.rs$/ {print $2}' "$here/candidate.sha256" | xargs touch
    cp "$here/witness.rs" v2-browser-wallet/src/bin/witness.rs
    scope "build-$mode" cargo +1.94.1 build --release --locked --offline -j3 -p v2-browser-wallet --bin witness
    scope "witness-$mode" "$CARGO_TARGET_DIR/release/witness"
done
cd "$out"
cmp witness-folded.log witness-candidate.log
sha256sum witness-{folded,candidate}.log > witness.sha256

#!/usr/bin/env bash
# Run in a capped scope on the build host from the repository root.
set -euo pipefail
out=${1:?output directory}
mkdir -p "$out"
out=$(cd "$out" && pwd)
export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
features=$(python3 -c 'import tomllib
with open("programs/r1-cost-probe/Cargo.toml","rb") as f:
    print(",".join(x for x in tomllib.load(f)["features"]["aspis"] if x not in {"pool-adapter","one-tx"}))')
modes=(baseline observed)
if [[ ${2:-} == --variants ]]; then modes=(tight-base final-pair-expansion fold-shared); fi
for mode in "${modes[@]}"; do
    flags=$features
    case "$mode" in
        baseline) ;;
        observed) flags+=,cu-profiling ;;
        *) flags=${features/,$mode/} ;;
    esac
    cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$out/$mode" \
        --features "$flags" --tools-version v1.57 --arch v3 -j 3 -- --locked
done

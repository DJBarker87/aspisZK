#!/usr/bin/env bash
# Build the four Solana programs of this version from the repository root and compare them with the programs on devnet.
# Needs: the Solana CLI release 3.1.13 (cargo-build-sbf with platform-tools v1.52, rustc 1.89.0) and, for the first build,
# network access for the crates named in Cargo.lock. Usage: bash build/programs/build-programs.sh <output directory>
set -euo pipefail
out=${1:?output directory}; root=$(git rev-parse --show-toplevel 2>/dev/null || pwd); cd "$root"; mkdir -p "$out"; out=$(cd "$out" && pwd)
SBF=${CARGO_BUILD_SBF:-cargo-build-sbf}
"$SBF" --version
export ASPIS_R1_POOL_PROGRAM_ID=4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1
export ASPIS_R1_REGISTRY_PROGRAM_ID=9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q
"$SBF" --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$out" --features aspis ${SBF_FLAGS:-} -- --locked
"$SBF" --manifest-path programs/aspis-pool/Cargo.toml --sbf-out-dir "$out" --features r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit ${SBF_FLAGS:-} -- --locked
"$SBF" --manifest-path programs/aspis-registry/Cargo.toml --sbf-out-dir "$out" ${SBF_FLAGS:-} -- --locked
"$SBF" --manifest-path programs/aspis-upload/Cargo.toml --sbf-out-dir "$out" ${SBF_FLAGS:-} -- --locked
cd "$out" && sha256sum -c - <<'SUMS'
66159f41b2627a97801a92c07a221c2f2a6649948c7e5ded1ee1fe88cc3932c1  aspis_r1_cost_probe_program.so
7066b08864b7f9007debc0c9cef5956b9ef27e32d32d8e6c0a9470196d26fa98  aspis_pool.so
5e128d77cfe82e82bc7d7a09b1ef8663a0060a8a073fa0c3e05eecda9661bd04  aspis_registry.so
9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874  aspis_upload.so
SUMS

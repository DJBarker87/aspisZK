#!/usr/bin/env bash
# Build the four Solana programs of this version from the repository root and compare them with the programs on devnet.
# Needs: the Solana CLI release 3.1.13 (cargo-build-sbf with platform-tools v1.52, rustc 1.89.0) and, for the first build,
# network access for the crates named in Cargo.lock. Usage: bash artefact/build/programs/build-programs.sh <output directory>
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
a4ce4742bc3804cbe2d04d379736eb5dcd6849f102140e37a5f9c648f794fd61  aspis_r1_cost_probe_program.so
093ce4c23662f16e0576ecbab302db63822723139e62ddb7bbceb20fac017cc4  aspis_pool.so
7ad46f0d4b102a7c9699149d23bf6e065b6151feeaca95977d0a3146167d01ab  aspis_registry.so
9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874  aspis_upload.so
SUMS

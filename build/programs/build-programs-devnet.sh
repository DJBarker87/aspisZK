#!/usr/bin/env bash
# Build the devnet-deployable sBPFv3 Pool and verifier programs of this version from the repository root
# and verify their ELF flags (e_flags = 0x3) and SHA-256 hashes.
#
# Devnet enforces SIMD-0500 (B8JJXCy5amZyWG9r7EnUYLwzXSXTxG7GZ1qZ1qggo83g), which refuses
# new deployments and upgrades of sBPF v0/v1/v2 executables. Since 10 December 2026 devnet runs
# a fresh Pool program id (FWWkFSxs...) with the unchanged Pool source, and the HVZK verifier
# built here as sBPFv3 at a fresh, immutable program id; the immutable v0 Registry and Upload
# programs remain untouched (see build-programs.sh for the pinned sBPF v0 hashes of all four
# programs). The verifier compiles in the Pool and registry program ids set below.
#
# Needs: Agave v4.4.2 (cargo-build-sbf 4.5.0 with platform-tools v1.57, rustc 1.95.0-dev)
# and, for the first build, network access for the crates named in Cargo.lock.
# Usage: bash build/programs/build-programs-devnet.sh <output directory>
#
# Optional environment variables:
#   CARGO_BUILD_SBF      Path to cargo-build-sbf 4.5.0 (default: cargo-build-sbf)
#   SBF_TOOLS_VERSION    Platform-tools version (default: v1.57)
#   SBF_FLAGS            Extra flags passed to cargo-build-sbf (e.g. "--skip-tools-install --offline")
#   CARGO_BUILD_JOBS     Parallel jobs (default: 4)
set -euo pipefail
out=${1:?output directory}
root=$(git rev-parse --show-toplevel 2>/dev/null || pwd)
cd "$root"
mkdir -p "$out"
out=$(cd "$out" && pwd)

SBF=${CARGO_BUILD_SBF:-cargo-build-sbf}
TOOLS_VER=${SBF_TOOLS_VERSION:-v1.57}
JOBS=${CARGO_BUILD_JOBS:-4}
"$SBF" --version

export ASPIS_R1_POOL_PROGRAM_ID=FWWkFSxs9ZnbxLaqEmvCZYRRE9SZT9SJWV2tDADYr15t
export ASPIS_R1_REGISTRY_PROGRAM_ID=9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q
export CARGO_TARGET_SBPF_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"

"$SBF" \
  --manifest-path programs/aspis-pool/Cargo.toml \
  --sbf-out-dir "$out" \
  --features r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit \
  --tools-version "$TOOLS_VER" \
  --arch v3 \
  -j "$JOBS" \
  ${SBF_FLAGS:-} \
  -- --locked

"$SBF" \
  --manifest-path programs/r1-cost-probe/Cargo.toml \
  --sbf-out-dir "$out" \
  --features aspis \
  --tools-version "$TOOLS_VER" \
  --arch v3 \
  -j "$JOBS" \
  ${SBF_FLAGS:-} \
  -- --locked

if command -v readelf >/dev/null 2>&1; then
  for so in aspis_pool.so aspis_r1_cost_probe_program.so; do
    flags=$(readelf -h "$out/$so" | awk '/Flags:/ {print $2}')
    echo "$so ELF Flags: $flags"
    case "$flags" in
      0x3|0x3,) ;;
      *) echo "ERROR: expected sBPFv3 e_flags=0x3 for $so, got $flags" >&2; exit 1 ;;
    esac
  done
fi

cd "$out" && sha256sum -c - <<'SUMS'
31ad377c21a8e5451a241cd288657af06d7d555c79592ebf338cb05b43529cba  aspis_pool.so
e3af63e4f6c93632988d99852bb1d61b6f05a1e88b8dd406ad8e877ce48e6340  aspis_r1_cost_probe_program.so
SUMS

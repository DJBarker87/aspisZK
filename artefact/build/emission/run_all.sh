#!/usr/bin/env bash
# Emit and package all four Lean translations of the pinned Rust from a checkout of this repository, then compare
# them byte for byte with the published packages (artefact/build/unified/landing-20261203/pin/packages/*/SHA256SUMS).
#
# usage: run_all.sh <repository checkout> <empty work dir>
# env:   ASPIS_TOOLS_BIN  directory with charon, charon-driver and aeneas (see TOOLS.md)
#        CARGO_BIN        directory with cargo and rustup (default ~/.cargo/bin); toolchain nightly-2026-09-17
#        ASPIS_TOOL_HASHES check (default: the tool binaries must equal the pin record) or record (freshly built tools)
# Each emission needs up to about 4.2 GiB; run this inside a memory-capped scope (AGENTS.md, resource policy).
# Expected work: Charon and Aeneas, about 3 to 6 minutes per emission on the build host. No Lean compilation.
set -euo pipefail
R=$(cd "${1:?checkout}" && pwd); W=${2:?work dir}
mkdir -p "$W"; W=$(cd "$W" && pwd)
test -z "$(ls -A "$W")" || { echo "work dir not empty: $W" >&2; exit 2; }
H=$(cd "$(dirname "$0")" && pwd)
export SOURCE_REVISION=$(git -C "$R" rev-parse HEAD 2>/dev/null || echo unknown)
for P in verifier pool; do
  python3 -I "$H/emit_onchain.py" "$H/config/$P.json" "$R" "$W/emit-$P" "$W/charon-onchain-$P"
  python3 -I "$H/package.py" "$P" "$W" "$R"
done
for P in client-default client-quick; do
  python3 -I "$H/client_emit.py" "$P" "$R" "$W"
  python3 -I "$H/package.py" "$P" "$W" "$R"
done
python3 -I "$H/compare.py" "$W/packages" "$R/artefact/build/unified/landing-20261203/pin/packages"

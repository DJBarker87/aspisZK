#!/usr/bin/env bash
# End-to-end soundness translation check against the frozen HVZK pin
# (1b85fbcc3012a1ca8d856d671a4f215c82cd5d79): re-emits verifier, pool,
# client-quick, and page-wrapper (WrapD) from the pinned source archive and
# checks all 18 translated, shared, and bridge Lean inputs against
# HVZK-SHA256SUMS via verify-hvzk.py.
#
# usage: verify-e2e.sh <repository checkout or export-hvzk.sh tar> <empty work dir>
# env:   ASPIS_TOOLS_BIN  directory with charon, charon-driver and aeneas (see TOOLS.md)
#        CARGO_BIN        directory with cargo and rustup (default ~/.cargo/bin); toolchain nightly-2026-09-17
# Run inside a memory-capped scope (AGENTS.md, resource policy).
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd)
input=${1:?repository or pin archive}
mkdir -p "${2:?empty work directory}"
W=$(cd "$2" && pwd)
test -z "$(ls -A "$W")" || { echo "work dir must be empty" >&2; exit 2; }
export ASPIS_TOOLS_BIN=$(cd "${ASPIS_TOOLS_BIN:?translator directory}" && pwd)
if [[ -d $input ]]; then
  "$H/export-hvzk.sh" "$input" > "$W/public.tar"
  input="$W/public.tar"
fi
SOURCE_REVISION=$(git get-tar-commit-id < "$input")
test "$SOURCE_REVISION" = 1b85fbcc3012a1ca8d856d671a4f215c82cd5d79 || exit 2
export SOURCE_REVISION
R="$W/pin"
mkdir "$R"
tar xf "$input" -C "$R"
(cd "$R" && sha256sum -c "$H/HVZK-SHA256SUMS")
# Consume the pin's extraction flags, client overlay and packaging code.
P="$R/build/proofs/emission"
for name in verifier pool; do
  python3 -I "$P/emit_onchain.py" "$P/config/$name.json" "$R" "$W/emit-$name" "$W/charon-onchain-$name"
  python3 -I "$P/package.py" "$name" "$W" "$R"
done
python3 -I "$P/client_emit.py" client-quick "$R" "$W"
python3 -I "$P/package.py" client-quick "$W" "$R"
SRC_DIR="$R" OUT_DIR="$W/emit-wrapper" TOOLCHAIN_BIN="$ASPIS_TOOLS_BIN" \
  CARGO_TARGET_DIR="$W/charon-wrapper" RUSTUP_TOOLCHAIN=nightly-2026-09-17 \
  bash "$H/page-wrapper/emit.sh"
python3 -I "$H/verify-hvzk.py" "$W"

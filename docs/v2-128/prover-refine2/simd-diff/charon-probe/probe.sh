#!/usr/bin/env bash
# Run the V2-PIN-1 Charon and Aeneas binaries (tools.sha256 in docs/v2-128/extract) on the probe.
# Usage: probe.sh TOOLS_BIN   (directory holding charon, charon-driver, aeneas)
set -uo pipefail
bin=${1:?}
export RUSTUP_TOOLCHAIN=nightly-2026-09-17 CARGO_TARGET_DIR="$PWD/target"
cap() { systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 "$@"; }
mkdir -p out
(cd "$bin" && sha256sum charon charon-driver aeneas) > out/tools.sha256
cap "$bin/charon" cargo --preset aeneas --dest-file out/charon_probe.llbc > out/charon.log 2>&1; echo "charon exit $?" | tee out/status.txt
if [[ -f out/charon_probe.llbc ]]; then
  cap "$bin/aeneas" -backend lean -dest out/lean out/charon_probe.llbc > out/aeneas.log 2>&1; echo "aeneas exit $?" | tee -a out/status.txt
fi

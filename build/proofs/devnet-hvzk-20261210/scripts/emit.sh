#!/usr/bin/env bash
# Bookkeeping: re-emit the verifier translation (AspisX1) with the fresh Pool id, package it, and diff it against the landing's package.
set -uo pipefail
W=$HOME/project-offloads/devhvzk-20261210; R=$W/src; E=$W/emit; rm -rf "$E"; mkdir -p "$E"
export OFFLOADS=$HOME/project-offloads PATH=$HOME/.cargo/bin:$PATH ASPIS_TOOLS_BIN=$HOME/project-offloads/emission-gate-20261206/fresh-tools-run/build/bin ASPIS_TOOL_HASHES=record
export SOURCE_REVISION=e4dd9c58366
H=$R/build/proofs/emission
cap() { systemd-run --user --scope -q -p MemoryMax=8G -p MemoryHigh=6G -p MemorySwapMax=0 /usr/bin/time -v "$@"; }
cap python3 -I "$H/emit_onchain.py" "$H/config/verifier.json" "$R" "$E/emit-verifier" "$E/charon-onchain-verifier" > "$W/emit.log" 2>&1; echo "emit exit $?"
python3 -I "$H/package.py" verifier "$E" "$R" >> "$W/emit.log" 2>&1; echo "package exit $?"
ls "$E/packages/verifier" | head
diff -r "$R/build/proofs/frozen-pin/pin/packages/verifier" "$E/packages/verifier" > "$W/emit-diff.txt" 2>&1; echo "diff exit $?"
wc -l "$W/emit-diff.txt"
echo EMIT-DONE

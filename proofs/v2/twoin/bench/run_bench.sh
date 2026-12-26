#!/usr/bin/env bash
# usage: run_bench.sh WORK   (WORK = twoin workspace; builds the bench program in a capped scope)
set -euo pipefail
W=$(realpath "$1")
export PATH=$HOME/.local/share/solana/install/active_release/bin:$HOME/.cargo/bin:$PATH
python3 "$W/twoin_schedule.py" "$W/src" "$W/src/programs/twoin-bench/gen"
out=$W/out-bench; rm -rf "$out"; mkdir -p "$out"
export CARGO_TARGET_DIR=$W/tgt-bench
cd "$W/src"
systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  /usr/bin/time -f "%e s wall, %M KiB peak" -o "$out/time" \
  cargo-build-sbf --manifest-path programs/twoin-bench/Cargo.toml --sbf-out-dir "$out" --tools-version v1.57 --arch v3 --offline -j 3 -- --locked >"$out/build.log" 2>&1
cat "$out/time"

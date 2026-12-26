#!/usr/bin/env bash
# Differential test: browser wasm32 SIMD128 SHA-256 kernel versus the host fallback
# (the code extracted into AspisV2Prover/Funs.lean) versus a hashlib FIPS 180-4 reference.
# Usage (on BUILD_HOST, in a scratch copy of this directory):
#   run.sh PINNED_SPEED_KERNELS_RS SEED SCALE
# Builds run in capped systemd scopes, release profile, one job.
set -euo pipefail
pinned=${1:?pinned speed_kernels.rs}; seed=${2:?seed}; scale=${3:?scale}
export RUSTUP_TOOLCHAIN=${RUSTUP_TOOLCHAIN:-stable} CARGO_NET_OFFLINE=true
cap() { systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 "$@"; }
mkdir -p out
python3 gen_kernel.py "$pinned" src/kernel.rs | tee out/kernel.txt
cap /usr/bin/time -o out/build-host.time -f "%x %e %M %W" cargo build --release -j1 --offline --target-dir target 2> out/build-host.log
RUSTFLAGS="-C target-feature=+simd128" cap /usr/bin/time -o out/build-wasm.time -f "%x %e %M %W" \
  cargo build --release -j1 --offline --target wasm32-wasip1 --target-dir target 2> out/build-wasm.log
python3 gen_cases.py "$seed" "$scale" out/cases.txt out/expected.txt | tee out/gen.txt
cap /usr/bin/time -o out/run-host.time -f "%x %e %M %W" target/release/simd_diff out/cases.txt out/host.txt 2> out/run-host.log
cap /usr/bin/time -o out/run-wasm.time -f "%x %e %M %W" node run_wasi.js target/wasm32-wasip1/release/simd_diff.wasm "$PWD/out" cases.txt wasm.txt 2> out/run-wasm.log
cat out/run-host.log out/run-wasm.log | grep kernel=
status=0
cmp out/host.txt out/expected.txt && echo "host fallback == hashlib reference" || status=1
cmp out/wasm.txt out/expected.txt && echo "wasm32 simd128 == hashlib reference" || status=1
cmp out/wasm.txt out/host.txt && echo "wasm32 simd128 == host fallback" || status=1
{
  echo "seed $seed scale $scale"
  cat out/gen.txt out/kernel.txt
  sha256sum out/cases.txt out/expected.txt out/host.txt out/wasm.txt \
    target/release/simd_diff target/wasm32-wasip1/release/simd_diff.wasm src/main.rs src/kernel.rs Cargo.lock gen_cases.py run_wasi.js
  rustc --version; cargo --version; node --version
  for t in build-host build-wasm run-host run-wasm; do echo "$t exit/wall_s/maxrss_kib/swaps $(cat out/$t.time)"; done
  echo "status $status"
} > out/receipt.txt
cat out/receipt.txt
exit $status

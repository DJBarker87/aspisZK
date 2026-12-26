#!/usr/bin/env bash
# Run last in the isolated harness copy. Only the private simulator runtime changes.
set -euo pipefail
p=$(cd "$(dirname "$0")" && pwd)
test ! -e runtime && test ! -e observed && test ! -e observing && test ! -e withdrawal-run || exit 1
cp -R "$HOME"/.cargo/registry/src/*/solana-program-runtime-4.2.1 runtime
echo '7303c29ff2018408c23a2e4d526e798f13b4d5bd049139d4644f6f413c5b731e  runtime/src/invoke_context.rs' | sha256sum -c -
python3 -B "$p/observe.py"
export RAYON_NUM_THREADS=2
bash host.sh pin7_observe
cp logs/build_harness.time logs/build_observe.time
systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  /usr/bin/time -f '%x %e %M %W' -o logs/observe.time harness-target/release/pin7_observe \
    elf/aspis_pool.so elf/aspis_r1_cost_probe_program.so elf/spl_noop.so withdrawal-run >logs/observe.log 2>&1
cat logs/observe.time

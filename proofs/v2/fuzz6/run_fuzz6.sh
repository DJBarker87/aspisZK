#!/usr/bin/env bash
# Build and run the V2-PIN-6 LiteSVM conformance and robustness suite in a capped
# systemd scope with swap disabled, against the four pinned V2-PIN-6 ELFs.
#
# usage: run_fuzz6.sh WORKSPACE_DIR [OUT_JSON]
#   WORKSPACE_DIR must be an isolated sibling copy of the prepared V2-PIN-6 harness
#   workspace containing elf/{aspis_pool,aspis_r1_cost_probe_program,aspis_registry,
#   aspis_upload,spl_noop}.so, harness/, harness-target/, and cache/.
set -euo pipefail

W=$(realpath "${1:?specify isolated V2-PIN-6 workspace directory}")
HERE=$(cd "$(dirname "$0")" && pwd)
OUT_JSON=${2:-"$W/out/fuzz6_results.json"}
mkdir -p "$W/logs" "$(dirname "$OUT_JSON")" "$W/cache"

cp "$HERE/v2_pin6_fuzz6.rs" \
   "$W/harness/stage/proofs/emission/r1-cost-probe/src/bin/v2_pin6_fuzz6.rs"

sha256sum -c - <<EOF
74863c578f1540bac3dc79c7c8a798a07fda93dcb5c1b74b90993026d5892486  $W/elf/aspis_pool.so
e164995bde7cf163ab94bff7224abd0a6b7167e751c59fdd2c60314c8b0373ed  $W/elf/aspis_r1_cost_probe_program.so
0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328  $W/elf/aspis_registry.so
cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f  $W/elf/aspis_upload.so
79ece80b350da5e04b53288585a3b5ba662019227d52f443c716c4c0b94387c9  $W/elf/spl_noop.so
EOF

scope() {
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 "$@"
}

export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_TARGET_DIR="$W/harness-target"
export RAYON_NUM_THREADS=2

echo "Building v2_pin6_fuzz6 (release, offline, locked, -j2)..."
(
  cd "$W/harness/stage/proofs/emission/r1-cost-probe"
  scope /usr/bin/time -f "%x %e %M %W" -o "$W/logs/build_fuzz6.time" \
    cargo build --release --offline --locked -j 2 \
      --features r1p-check,aspis-r1-cost-probe/deterministic-test-seed,aspis-statement/pool-v1-pair-forest-active-mask-basis-audit,aspis-statement/pool-v1-pair-forest-binary-copy-weights-audit,aspis-statement/pool-v1-pair-forest-copy-finish-dot-basis-audit,aspis-statement/pool-v1-pair-forest-copy-pattern-basis-audit,aspis-statement/pool-v1-pair-forest-copy-selector-tensor-basis-audit,aspis-statement/pool-v1-pair-forest-copy-tag-dot-basis-audit,aspis-statement/pool-v1-pair-forest-endpoint-selector-cache-audit,aspis-statement/pool-v1-pair-forest-packed-digest-audit,aspis-statement/pool-v1-pair-forest-packed-digest-selector-tensor-audit,aspis-statement/pool-v1-pair-forest-packed-range-audit,aspis-statement/pool-v1-pair-forest-pattern-window-audit,aspis-statement/pool-v1-pair-forest-semantic-factor-audit \
      --bin v2_pin6_fuzz6 >"$W/logs/build_fuzz6.log" 2>&1
)
echo "Build time (exit wall_s max_rss_kib swaps): $(cat "$W/logs/build_fuzz6.time")"

echo "Running v2_pin6_fuzz6 in LiteSVM..."
scope /usr/bin/time -f "%x %e %M %W" -o "$W/logs/run_fuzz6.time" \
  "$W/harness-target/release/v2_pin6_fuzz6" \
    "$W/elf/aspis_pool.so" \
    "$W/elf/aspis_r1_cost_probe_program.so" \
    "$W/elf/aspis_registry.so" \
    "$W/elf/aspis_upload.so" \
    "$W/elf/spl_noop.so" \
    "$OUT_JSON" \
    "$W/cache" 2>&1 | tee "$W/logs/run_fuzz6.log"
echo "Run time (exit wall_s max_rss_kib swaps): $(cat "$W/logs/run_fuzz6.time")"

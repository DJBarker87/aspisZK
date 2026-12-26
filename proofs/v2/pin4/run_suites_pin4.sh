#!/usr/bin/env bash
# Signed LiteSVM runtime + native verification suites for V2-PIN-4 candidate (Option D1).
#
# Usage: run_suites_pin4.sh WORKDIR NOOP_SO
#
# WORKDIR must contain:
#   elf/aspis_pool.so                    V2-PIN-3/PIN-4 Pool SBF v3 ELF (unchanged)
#   elf/aspis_r1_cost_probe_program.so   V2-PIN-4 verifier SBF v3 ELF
#   elf/bad_ret_verifier.so              stub from bad_ret_stub.py
#   harness-target/release/{f5h_diff,v2_record_fixture,v2_pin4_negative,
#                           v2_pin4_probes,v2_pin4_lifecycle_matrix,
#                           v2_record_negative,f5w24_matrix,v2_worst_cu}
# SIM_SIGNER must name the simulator keypair used to sign lifecycle transactions.
# Every binary runs in its own capped scope (6G/8G, swap off).
set -uo pipefail
W=$(realpath "${1:?workdir}")
NOOP=$(realpath "${2:?spl_noop.so}")
: "${SIM_SIGNER:?simulator keypair path}"
POOL_ELF="$W/elf/aspis_pool.so"
VER_ELF="$W/elf/aspis_r1_cost_probe_program.so"
BAD_RET="$W/elf/bad_ret_verifier.so"
BIN="$W/harness-target/release"
mkdir -p "$W/logs" "$W/evidence" "$W/proof-cache" "$W/runtime-work" "$W/fixtures"
sha256sum "$POOL_ELF" "$VER_ELF" "$BAD_RET" "$NOOP" \
    | sed "s|$W/||; s|  /.*/|  |" >"$W/logs/suite_inputs.sha256"
status=0
run() { # label cwd cmd...
  local label=$1 cwd=$2; shift 2
  echo "=== $label ==="
  (cd "$cwd" && systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f "%x\t%e\t%M\t%W" -o "$W/logs/$label.time" "$@" >"$W/logs/$label.log" 2>&1) || status=1
  tail -6 "$W/logs/$label.log"; echo -n "$label.time: "; cat "$W/logs/$label.time"
}
run f5h_diff "$W" "$BIN/f5h_diff"
run v2_record_fixture_withdrawal "$W" "$BIN/v2_record_fixture" withdrawal "$W/fixtures/pin4-withdrawal.bin"
run v2_record_fixture_transfer "$W" "$BIN/v2_record_fixture" transfer "$W/fixtures/pin4-transfer.bin"
run v2_pin4_negative "$W" "$BIN/v2_pin4_negative" "$POOL_ELF" "$NOOP" "$BAD_RET" "$VER_ELF" \
    "$W/evidence/v2_pin4_negative.json" "$W/proof-cache"
rm -rf "$W/genesis-empty-cache"; mkdir -p "$W/genesis-empty-cache"
run v2_pin4_lifecycle_matrix "$W" "$BIN/v2_pin4_lifecycle_matrix" "$POOL_ELF" "$VER_ELF" "$NOOP" \
    "$W/evidence/v2_pin4_lifecycle_matrix.json" "$W/genesis-empty-cache"
run v2_record_negative "$W/runtime-work" "$BIN/v2_record_negative" "$POOL_ELF" "$VER_ELF" "$NOOP" \
    "$W/evidence/v2_record_negative_pin4.json"
run f5w24_matrix "$W/runtime-work" "$BIN/f5w24_matrix" "$POOL_ELF" "$VER_ELF" "$NOOP" \
    "$W/evidence/v2_pin4_f5w24_matrix.json"
run worst_probes "$W" "$BIN/v2_pin4_probes" worst "$POOL_ELF" "$VER_ELF" "$NOOP" \
    "$W/evidence/v2_pin4_worst_lifecycle_probes.json"
run v2_worst_cu "$W/runtime-work" "$BIN/v2_worst_cu" "$POOL_ELF" "$VER_ELF" "$NOOP" \
    "$W/evidence/v2_worst_cu_pin4.json" 1500000
exit $status

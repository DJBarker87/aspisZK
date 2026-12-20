#!/usr/bin/env bash
# Signed LiteSVM runtime suites for the repaired V2-PIN-2 candidate.
#
# Usage: run_suites_pin2.sh WORKDIR NOOP_SO REJECTED_PIN2_POOL_SO V2_PIN1_POOL_SO
#
# WORKDIR must contain:
#   elf/aspis_pool.so                    repaired Pool SBF v3 ELF
#   elf/aspis_r1_cost_probe_program.so   V2-PIN-1 verifier ELF (86bd5702...)
#   elf/bad_ret_verifier.so              stub from bad_ret_stub.py
#   harness-target/release/{v2_pin2_negative,v2_pin2_probes,v2_pin2_lifecycle_matrix,
#                           v2_record_negative,f5w24_matrix,v2_worst_cu}
#   runtime-work/{f5w24-proof-cache,f5h-neg-cache}  V2-PIN-1 proof caches
#   proof-cache/                         cache for v2_pin2_negative and the exploit probes
# SIM_SIGNER must name the simulator keypair used to sign lifecycle transactions.
# Every binary runs in its own capped scope (8 GiB, swap off).
set -uo pipefail
W=$(realpath "${1:?workdir}")
NOOP=$(realpath "${2:?spl_noop.so}")
REJ_POOL=$(realpath "${3:?rejected V2-PIN-2 Pool ELF b3a7ba3e...}")
PIN1_POOL=$(realpath "${4:?V2-PIN-1 Pool ELF a0f5175f...}")
: "${SIM_SIGNER:?simulator keypair path}"
POOL_ELF="$W/elf/aspis_pool.so"
VER_ELF="$W/elf/aspis_r1_cost_probe_program.so"
BAD_RET="$W/elf/bad_ret_verifier.so"
BIN="$W/harness-target/release"
mkdir -p "$W/logs" "$W/evidence" "$W/proof-cache"
sha256sum "$POOL_ELF" "$VER_ELF" "$BAD_RET" "$NOOP" "$REJ_POOL" "$PIN1_POOL" \
    | sed "s|$W/||; s|  /.*/|  |" >"$W/logs/suite_inputs.sha256"
status=0
run() { # label cwd cmd...
  local label=$1 cwd=$2; shift 2
  echo "=== $label ==="
  (cd "$cwd" && systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f "%x\t%e\t%M\t%W" -o "$W/logs/$label.time" "$@" >"$W/logs/$label.log" 2>&1) || status=1
  tail -4 "$W/logs/$label.log"; echo -n "$label.time: "; cat "$W/logs/$label.time"
}
run v2_pin2_negative "$W" "$BIN/v2_pin2_negative" "$POOL_ELF" "$NOOP" "$BAD_RET" "$VER_ELF" \
    "$W/evidence/v2_pin2_negative.json" "$W/proof-cache"
run unfixed_probes "$W" "$BIN/v2_pin2_probes" unfixed "$REJ_POOL" "$PIN1_POOL" "$VER_ELF" "$NOOP" "$BAD_RET" \
    "$W/evidence/v2_pin2_unfixed_and_pin1_exploit.json" "$W/proof-cache"
rm -rf "$W/genesis-empty-cache"; mkdir -p "$W/genesis-empty-cache"
run v2_pin2_lifecycle_matrix "$W" "$BIN/v2_pin2_lifecycle_matrix" "$POOL_ELF" "$VER_ELF" "$NOOP" \
    "$W/evidence/v2_pin2_lifecycle_matrix.json" "$W/genesis-empty-cache"
run v2_record_negative "$W/runtime-work" "$BIN/v2_record_negative" "$POOL_ELF" "$VER_ELF" "$NOOP" \
    "$W/evidence/v2_record_negative_pin2.json"
run f5w24_matrix "$W/runtime-work" "$BIN/f5w24_matrix" "$POOL_ELF" "$VER_ELF" "$NOOP" \
    "$W/evidence/v2_pin2_f5w24_matrix.json"
run worst_probes "$W" "$BIN/v2_pin2_probes" worst "$POOL_ELF" "$VER_ELF" "$NOOP" \
    "$W/evidence/v2_pin2_worst_lifecycle_probes.json"
run v2_worst_cu "$W/runtime-work" "$BIN/v2_worst_cu" "$POOL_ELF" "$VER_ELF" "$NOOP" \
    "$W/evidence/v2_worst_cu_pin2.json" 1500000
exit $status

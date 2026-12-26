#!/usr/bin/env bash
# Signed LiteSVM suites for V2-PIN-6, each in a capped scope with swap off.
# usage: run_suites.sh WORK TAG POOL.so VERIFIER.so [matrix] [negative] ...
#   WORK must hold harness-target/release/v2_pin6_*, elf-aux/{spl_noop.so,bad_ret_verifier.so}; SIM_SIGNER is read
#   from WORK/../sim-keys/oct24 (a retained simulator key; its content is never read here).
set -uo pipefail
W=$(realpath "$1"); tag=$2; pool=$(realpath "$3"); ver=$(realpath "$4"); shift 4
export SIM_SIGNER=${SIM_SIGNER:-$W/../sim-keys/oct24} RAYON_NUM_THREADS=${RAYON_NUM_THREADS:-2}
BIN=$W/harness-target/release
mkdir -p "$W/res/$tag" "$W/cache6"
scope() { systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 "$@"; }
for what in "$@"; do
  case $what in
    matrix)
      scope /usr/bin/time -f "%x %e %M %W" -o "$W/res/$tag/matrix.time" "$BIN/v2_pin6_lifecycle_matrix" "$pool" "$ver" "$W/elf-aux/spl_noop.so" "$W/res/$tag/matrix.json" "$W/res/$tag/matrix-cache" >"$W/res/$tag/matrix.log" 2>&1;;
    negative)
      scope /usr/bin/time -f "%x %e %M %W" -o "$W/res/$tag/neg.time" "$BIN/v2_pin6_negative" "$pool" "$W/elf-aux/spl_noop.so" "$W/elf-aux/bad_ret_verifier.so" "$ver" "$W/res/$tag/neg.json" "$W/cache6" >"$W/res/$tag/neg.log" 2>&1;;
    *) echo "unknown $what"; exit 2;;
  esac
  echo "$tag $what exit=$? $(tail -1 "$W/res/$tag/${what/negative/neg}.time" 2>/dev/null)"
done

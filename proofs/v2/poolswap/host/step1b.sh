#!/usr/bin/env bash
# Step 1 (rerun of the two steps that failed on environment): proofs/check.sh with lean on PATH;
# bench/run.sh with the runner built by rustc nightly-2026-09-17 (Mollusk 0.17.1 deps need rustc >= 1.98.1).
set -uo pipefail
W=$(cd "$(dirname "$0")" && pwd); source "$W/common.sh"
C=$W/solmath-fields
cd "$C"
export PATH=$(dirname "$LEAN_BIN"):$PATH
#scope sf_check bash proofs/check.sh "$AENEAS_LEAN"
#grep -E "sorry|axioms|checked" "$W/logs/sf_check.log"
for ov in false true; do
  rm -rf bench/program/target
  scope sf_bench_$ov env RUSTUP_TOOLCHAIN=nightly-2026-09-17 bash bench/run.sh "$PT" $ov
  grep -E "CU" "$W/logs/sf_bench_$ov.log"
done

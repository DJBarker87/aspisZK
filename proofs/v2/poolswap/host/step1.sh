#!/usr/bin/env bash
# Step 1: independent re-check of crates/solmath-fields.
set -uo pipefail
W=$(cd "$(dirname "$0")" && pwd); source "$W/common.sh"
C=$W/solmath-fields
cd "$C"
scope sf_test env CARGO_TARGET_DIR=$W/tgt/sf-test cargo test --release -j2
rm -rf "$W/sf-translate"
scope sf_translate bash proofs/translate.sh "$ASPIS_TOOLS_BIN" "$W/sf-translate"
diff -r "$W/sf-translate/SolmathFields" proofs/lean/SolmathFields >"$W/logs/sf_translate.diff" && echo "translate diff: identical" || echo "translate diff: DIFFERENT"
scope sf_check bash proofs/check.sh "$AENEAS_LEAN"
grep -E "sorry|axioms" "$W/logs/sf_check.log"
for ov in false true; do
  rm -rf bench/program/target
  scope sf_bench_$ov bash bench/run.sh "$PT" $ov
  grep -E "CU" "$W/logs/sf_bench_$ov.log"
done

#!/usr/bin/env bash
# Use the optimized program and the same proofs with a signed 1,299,999 CU limit.
set -euo pipefail
export QUERIES=25
test "$(find wide/stage2-fixtures -name '*.bin'|wc -l)" = 8
sed 's/m=shared/m=short/;s/holdout/short/g;s/signed_runner/runner_wide/g' holdout.sh | bash
COUNT=17 SEM12=mask python3 terminal_domain_results.py short >copy.csv
cut -d, -f1-5 copy.csv
for f in wide/stage2-fixtures/*.bin; do stage2-target/release/copy_rank "$f"; done

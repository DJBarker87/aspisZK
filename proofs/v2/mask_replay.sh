#!/usr/bin/env bash
# Replay the same cached payments with both versions of the SBF arithmetic.
set -euo pipefail
export QUERIES=25
test "$(find wide/stage2-fixtures -name '*.bin'|wc -l)" = 8
sed 's/m=shared/m=units/;s/holdout/units/g;s/signed_runner/runner_wide/g' holdout.sh | bash
COUNT=17 SEM12=mask python3 terminal_domain_results.py wide units >mask_pair.csv
cut -d, -f1-5 mask_pair.csv

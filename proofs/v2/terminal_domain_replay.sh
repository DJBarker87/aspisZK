#!/usr/bin/env bash
# The low-cap signature changes because the compute budget is signed.
set -euo pipefail
export COUNT=${COUNT:-18} CASES=wide
for asset in spl sol; do
    test -s "wide/wide-$asset-strict.json"
done
python3 terminal_domain_results.py wide >wide/checked.csv
bash terminal_domain_check.sh
bash terminal_domain_limit.sh
python3 terminal_domain_results.py wide limited >limited/checked.csv

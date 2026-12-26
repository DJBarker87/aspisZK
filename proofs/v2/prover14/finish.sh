#!/usr/bin/env bash
set -euo pipefail
for name in Join14_legacy Join14_noise Join14_d Join14_h1 Join14_h2 Interior14 Withdrawal14; do
    bash scope.sh python3 -B deps.py "$name"
done
python3 -B receipts.py

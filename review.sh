#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 review/check.py "$@"
if [[ $# == 0 || $1 == --live ]]; then
    cargo run --quiet --locked --release -j2 -p aspis-r1-cost-probe --features r1p-check --example review
fi

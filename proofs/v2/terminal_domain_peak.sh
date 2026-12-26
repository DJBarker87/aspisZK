#!/usr/bin/env bash
# Exercise the historically most expensive case first using the cached simulator identity.
set -euo pipefail
export QUERIES=25
unset LOW_CAP DIAG NATIVE
sed 's/for asset in spl sol/for asset in spl/;s/m=shared/m=wide/;s/holdout/wide/g;s/signed_runner/runner_wide/g;s/-strict/-peak/g;s/json" >/json" --cpi-only >/;s/ = 4$/ = 1/' holdout.sh | bash

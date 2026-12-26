#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?supply a new directory}
"$here/prepare_mask_wide.sh" "$out"
cd "$out/source"
cp "$here/theta.sha256" .
cp -R "$here/fixtures-theta" .
for step in theta_pair theta_horner theta_check copy_rank; do
    python3 "$here/$step.py"
done
cp copy_rank.rs crates/aspis-r1-cost-probe/examples/
shasum -a 256 -c theta.sha256
shasum -a 256 -c fixtures-theta/SHA256SUMS
sed 's/mask_wide.sha256/theta.sha256/;s/fixtures-mask/fixtures-theta/g;s/--example mask_check/--example copy_rank/' review_mask_wide.sh >review_theta.sh

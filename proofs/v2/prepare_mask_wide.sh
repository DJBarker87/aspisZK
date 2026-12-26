#!/usr/bin/env bash
# Reconstruct the dual-mask experiment from the pinned twelve-challenge tree.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?supply a new directory}
"$here/prepare_semantic_wide.sh" "$out"
cd "$out/source"
cp "$here"/{mask_rank.rs,semantic_wide.rs,mask_wide.sha256} .
cp -R "$here/fixtures-mask" .
for step in wide split shift packed guard units check; do
    python3 "$here/mask_$step.py"
done
cp mask_check.rs crates/aspis-r1-cost-probe/examples/
shasum -a 256 -c mask_wide.sha256
shasum -a 256 -c fixtures-mask/SHA256SUMS
sed 's/semantic_wide.sha256/mask_wide.sha256/;s/fixtures-sem12/fixtures-mask/g;s/--example semantic_wide/--example mask_check/' review_semantic_wide.sh >review_mask_wide.sh

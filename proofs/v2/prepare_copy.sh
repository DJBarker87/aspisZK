#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?supply a new directory}
"$here/prepare_theta.sh" "$out"
cd "$out/source"
cp "$here"/{copy_rank.py,copy.sha256} .
cp -R "$here/fixtures-copy" .
for step in copy_pair copy_layout copy_shared copy_short copy_check; do
    python3 "$here/$step.py"
done
cp copy_rank.rs crates/aspis-r1-cost-probe/examples/
shasum -a 256 -c copy.sha256
shasum -a 256 -c fixtures-copy/SHA256SUMS
sed 's/theta.sha256/copy.sha256/;s/fixtures-theta/fixtures-copy/g' review_theta.sh >review_copy.sh
cp "$here"/{copy_arithmetic.sh,copy_sparse.py} .

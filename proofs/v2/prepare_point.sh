#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?supply a new directory}
"$here/prepare_copy.sh" "$out"
cd "$out/source"
cp "$here"/{point_*.py,point_*.rs,point.sha256,review_point.sh} .
sed '/^exec systemd-run/,$d;s/sha256sum/shasum -a 256/' copy_arithmetic.sh | bash
for step in copy_sparse point_terminal point_check point_rounds point_wire point_weights; do
    python3 "$step.py"
done
shasum -a 256 -c point.sha256

#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?supply a new directory}
bash "$here/prepare_opening.sh" "$out"
cd "$out/source"
for step in arithmetic dots algebra; do
    cp "$here/opening2_$step.py" "$here/opening2_$step.rs" .
    cp "$here/opening2_$step.rs" crates/aspis-r1-cost-probe/examples/
done
python3 opening2_arithmetic.py
python3 opening2_dots.py
python3 opening2_algebra.py --no-copy
cp "$here/opening2-sources.sha256" "$here/review_opening2.sh" .
shasum -a 256 -c opening2-sources.sha256

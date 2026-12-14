#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?supply a new directory}
bash "$here/prepare_f5w24.sh" "$out"
cd "$out/source"
for step in f5h_settlement f5h_privacy f5h_security; do
    cp "$here/$step.py" .
    python3 "$step.py"
done
cp "$here/f5h_diff.rs" "$here/f5h_fixture.rs" "$here/f5h_negative.rs" .
cp "$here/f5h_diff.rs" "$here/f5h_fixture.rs" crates/aspis-r1-cost-probe/examples/
if [ -d stage/proofs/emission/r1-cost-probe/src/bin ]; then
    cp "$here/f5h_negative.rs" stage/proofs/emission/r1-cost-probe/src/bin/
fi
cp "$here/f5h-sources.sha256" "$here/review_f5h.sh" .
shasum -a 256 -c f5h-sources.sha256

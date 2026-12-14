#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?supply a new directory}
bash "$here/prepare_f5.sh" "$out"
cd "$out/source"
for step in f5w24_statement f5w24_verifier f5w24_prover f5w24_pool; do
    cp "$here/$step.py" .
    python3 "$step.py"
done
cp "$here/f5w24_diff.rs" "$here/f5w24_fixture.rs" .
cp "$here/f5w24_diff.rs" "$here/f5w24_fixture.rs" crates/aspis-r1-cost-probe/examples/
cp "$here/f5w24-sources.sha256" "$here/review_f5w24.sh" .
shasum -a 256 -c f5w24-sources.sha256

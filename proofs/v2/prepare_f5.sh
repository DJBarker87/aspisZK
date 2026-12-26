#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?supply a new directory}
bash "$here/prepare_opening2.sh" "$out"
cd "$out/source"
for step in rest_opt1_adapter rest_opt2_transcript rest_opt3_merkle rest_opt4_batch rest_opt5_final; do
    cp "$here/$step.py" .
    python3 "$step.py"
done
for step in f5_core f5_statement f5_verifier f5_prover; do
    cp "$here/$step.py" .
    python3 "$step.py"
done
cp "$here/f5_diff.rs" "$here/f5_fixture.rs" .
cp "$here/f5_diff.rs" "$here/f5_fixture.rs" crates/aspis-r1-cost-probe/examples/
cp "$here/f5-sources.sha256" "$here/review_f5.sh" .
shasum -a 256 -c f5-sources.sha256

#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?supply a new directory}
"$here/prepare_point.sh" "$out"
cd "$out/source"
cp "$here"/opening_* "$here/review_opening.sh" .
python3 opening_point.py
python3 opening_frames.py
sed -i.bak 's/^#\[cfg(feature="prover")\] pub mod point_verify;/pub mod point_verify;/' crates/aspis-r1-cost-probe/src/lib.rs
cp opening_fixture.rs crates/aspis-r1-cost-probe/examples/
python3 opening_opt.py
python3 opening_sparse.py
cp opening_arithmetic.rs crates/aspis-r1-cost-probe/examples/
sed -i.bak 's/PROOF_BYTES==100183/PROOF_BYTES==102039/' programs/r1-cost-probe/src/lib.rs
cp "$here/opening-sources.sha256" .
shasum -a 256 -c opening-sources.sha256

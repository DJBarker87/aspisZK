#!/usr/bin/env bash
# Create a self-contained source tree. Run the generated review script on a Linux build host.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
rev=43efee80665356da7e07ca4cbb9617f7f1f01cbc
out=${1:?supply a new output directory}
mkdir "$out"
out=$(cd "$out" && pwd)
COUNT=17 PLAN=33333333 python3 -B "$here/terminal_domain_prepare.py" "$out/generated"
mkdir "$out/source"
git -C "$root" archive "$rev" Cargo.toml Cargo.lock crates programs history/probes/poseidon-pair-probe/program xtask | tar -x -C "$out/source"
cd "$out/source"
while read -r hash file; do
    cp "$out/generated/work/$file" "$file"
done < "$here/domain17.sha256"
cp "$here/domain17.sha256" .
cp -R "$here/fixtures17" .
cp "$here/review_v2.rs" crates/aspis-r1-cost-probe/examples/
cp "$here/review_v2.sh" .
shasum -a 256 -c domain17.sha256
shasum -a 256 -c fixtures17/SHA256SUMS

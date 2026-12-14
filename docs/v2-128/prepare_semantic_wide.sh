#!/usr/bin/env bash
# Build a separate host review tree from the same inputs as the 17-query test.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?supply a new output directory}
"$here/prepare_review_v2.sh" "$out"
cd "$out/source"
python3 "$here/semantic_wide.py"
cp "$here/semantic_wide.sha256" .
cp -R "$here/fixtures-sem12" .
cp "$here/semantic_wide.rs" crates/aspis-r1-cost-probe/examples/
shasum -a 256 -c semantic_wide.sha256
shasum -a 256 -c fixtures-sem12/SHA256SUMS
cat >review_semantic_wide.sh <<'RUN'
#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c semantic_wide.sha256
sha256sum -c fixtures-sem12/SHA256SUMS
exec systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    cargo +1.94.1 run --locked --release -j2 -p aspis-r1-cost-probe \
    --features r1p-check,aspis --example semantic_wide -- fixtures-sem12/withdrawal.bin
RUN

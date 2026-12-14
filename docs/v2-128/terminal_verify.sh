#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH" QUERIES=25
unset LOW_CAP DIAG
mkdir share2
cp -r terminal/stage2-fixtures share2/
sed 's/m=shared/m=share/;s/holdout/share2/g' holdout.sh | bash
trap 'python3 terminal_share.py' EXIT
python3 terminal_verify.py
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --offline --locked -j2 --manifest-path stage/proofs/emission/r1-cost-probe/Cargo.toml --features r1p-check --bin terminal_check >share/check.log 2>&1 || { grep -A8 '^error' share/check.log | head -30; exit 1; }
stage2-target/release/terminal_check ../rank25/pivot/stage2-fixtures seed1/stage2-fixtures
stage2-target/release/terminal_check ../rank25/holdout/stage2-fixtures terminal/stage2-fixtures

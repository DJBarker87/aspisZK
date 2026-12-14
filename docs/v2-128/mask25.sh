#!/usr/bin/env bash
# Run in the fixed-chart scratch root under a capped systemd scope.
set -euo pipefail
sha256sum -c - <<'SUMS'
c84c28ceb67e4c8b14126e2e3ba8624752b22c4de74c93ad2736dc8b2af1c762  crates/aspis-r1-cost-probe/src/prover.rs
5e8e1268ccb7ff574e0f882ac901d5010f7cec7ed31f04f35920e85ec77addd3  crates/aspis-prover/src/state_only_hiding.rs
4f99965b5fdfd3fffcad2700a0b2ecb932a4e0eef6d10dfad8218716663f8c79  crates/aspis-statement/src/pool_v1/pair_forest_hiding.rs
SUMS
h=stage/proofs/emission/r1-cost-probe
python3 - <<'PY'
from pathlib import Path
import re
src=Path("crates/aspis-r1-cost-probe/src/prover.rs").read_text().split("mod trace25 {")[1]
tables = re.findall(r"^const (?:OWN|PADDING|SEMANTIC|EXTRA):.*?=\[.*?\];",src,re.S|re.M)
assert len(tables)==4
out=Path("stage/proofs/emission/r1-cost-probe/src/bin/mask25.rs")
out.write_text(Path("mask25.rs").read_text()+"\n".join(tables)+"\n")
PY
export CARGO_TARGET_DIR="$PWD/stage2-target"
cargo +1.94.1 run --release --locked --offline -j2 --manifest-path "$h/Cargo.toml" --features r1p-check --bin mask25

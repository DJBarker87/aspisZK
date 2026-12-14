#!/usr/bin/env bash
# In a separate prepared tree, with the existing signed simulator harness and cache.
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH" CARGO_NET_OFFLINE=true
base=${1:?prepared simulator directory}
if ! test -d stage; then cp -R "$base/stage" .; fi
cp "$base"/{signed.py,unsigned.orig,holdout.sh} .
test -f ../sim-keys/oct25
unset LOW_CAP DIAG
python3 signed.py
python3 - <<'PY'
from pathlib import Path
p=Path('stage/proofs/emission/r1-cost-probe/src/bin/relayer_stage2.rs')
s=p.read_text()
i=s.index('    let mut seed=1u8;')
j=s.index('    let hash = LegacyHashFn(HOST_HASH);',i)
s=s[:i]+'''    let pinned=checked(prover::prove_point_fixture(f.public(),&f.compiled,Variant::S2,HOST_HASH,&[1;32]))?;
'''+s[j:]
p.write_text(s)
PY
python3 opening_harness.py
export CARGO_TARGET_DIR="$base/stage2-target"
cargo +1.94.1 build --release --locked --offline -j2 --manifest-path stage/proofs/emission/r1-cost-probe/Cargo.toml --features r1p-check --bin relayer_stage2 >signed-build.log 2>&1 || { tail -30 signed-build.log; exit 1; }
cp "$CARGO_TARGET_DIR/release/relayer_stage2" opening_runner

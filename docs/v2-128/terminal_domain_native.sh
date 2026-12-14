#!/usr/bin/env bash
# Precompute the four native proofs in isolation while the SPL runner is still proving.
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
h=stage/proofs/emission/r1-cost-probe
p="$h/src/bin/relayer_stage2.rs"
mkdir native
cp "$p" native/runner.rs
trap 'cp native/runner.rs "$p"' EXIT
python3 - "$p" <<'PY'
from pathlib import Path
import sys
p=Path(sys.argv[1])
s=p.read_text()
i=s.index('fn main() -> Result<()> {')
p.write_text(s[:i]+'''fn main() -> Result<()> {
    ensure!(!cfg!(debug_assertions));
    let args:Vec<_>=std::env::args().collect();
    fixture_with(args[1]=="1",args[2].parse()?,Path::new("native"),true)?;
    Ok(())
}
''')
PY
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --locked --offline -j2 --manifest-path "$h/Cargo.toml" --features r1p-check --bin relayer_stage2 >native/build.log 2>&1 || { tail -18 native/build.log; exit 1; }
cp stage2-target/release/relayer_stage2 native/make
pids=()
for op in 0 1; do for fee in 0 37; do
    native/make "$op" "$fee" >"native/$op-$fee.log" 2>&1 &
    pids+=("$!")
done; done
status=0
for pid in "${pids[@]}"; do wait "$pid" || status=1; done
test "$status" = 0
test "$(find native -name '*.bin'|wc -l)" = 4
test ! -f wide-sol-strict.log
for f in native/*.bin; do ln "$f" wide/stage2-fixtures/; done

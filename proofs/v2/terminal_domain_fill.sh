#!/usr/bin/env bash
# Fill missing cases after a single SPL withdrawal. Limit each wave to four workers.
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
    fixture_with(args[1]=="1",args[2].parse()?,Path::new("native"),args[3]=="sol")?;
    Ok(())
}
''')
PY
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --locked --offline -j2 --manifest-path "$h/Cargo.toml" --features r1p-check --bin relayer_stage2 >native/build.log 2>&1 || { tail -18 native/build.log; exit 1; }
cp stage2-target/release/relayer_stage2 native/make
for asset in sol spl; do
    pids=()
    for op in 0 1; do for fee in 0 37; do
        if [[ "$asset" = spl && "$op" = 1 && "$fee" = 37 ]]; then continue; fi
        native/make "$op" "$fee" "$asset" >"native/$asset-$op-$fee.log" 2>&1 &
        pids+=("$!")
    done; done
    status=0
    for pid in "${pids[@]}"; do wait "$pid" || status=1; done
    test "$status" = 0
done
test "$(find native -name '*.bin'|wc -l)" = 7
for f in native/*.bin; do ln "$f" wide/stage2-fixtures/; done
cp native/runner.rs "$p"
export QUERIES=25
unset LOW_CAP DIAG
sed 's/m=shared/m=wide/;s/holdout/wide/g;s/signed_runner/runner_wide/g' holdout.sh | bash

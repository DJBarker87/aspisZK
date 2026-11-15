#!/bin/bash
# Status: target not yet established. Time expected in SBF compilation.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/hb
python3 - "$D/src-d634/programs/aspis-pool/src/processor.rs" <<'PY'
from pathlib import Path
import sys
p=Path(sys.argv[1]);s=p.read_text();assert 'std::alloc::alloc(' in s;s=s.replace('std::alloc::','alloc::alloc::');n=p.with_suffix('.rs.new');n.write_text(s);n.replace(p)
PY
export PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin
cd "$D/src-d634"
T=/home/dombarker/.local/share/solana/install/releases/3.1.13/solana-release/bin/cargo-build-sbf
CARGO_TARGET_DIR="$D/target-pool-d634" CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4 CARGO_TARGET_SBPF_SOLANA_SOLANA_RUSTFLAGS='-C link-arg=--threads=4' "$T" --manifest-path "$D/src-d634/programs/aspis-pool/Cargo.toml" --sbf-out-dir "$D/elf/pool" --features r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit --skip-tools-install --offline -j 4 -- --locked > "$D/build-pool-fixed.log" 2>&1
sha256sum "$D/elf/pool/"*.so

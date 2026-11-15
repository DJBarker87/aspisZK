#!/bin/bash
# Status: target not yet established. Time expected in SBF compilation.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/hb
python3 - "$D/src-d634/crates/aspis-r1-cost-probe/src/verifier.rs" <<'PY'
from pathlib import Path
import sys
p=Path(sys.argv[1]);s=p.read_text();old='let queries=t.queries(row,v.final_message)?;';assert s.count(old)==1
s=s.replace(old,old+'''
        // Status: target not yet established. Measurement-only distinct-query telemetry.
        #[cfg(target_os="solana")]
        {
            let mut distinct = 0u64; let mut folded = 0u64;
            for i in 0..22 {
                if queries[..i].iter().all(|q| *q != queries[i]) { distinct += 1; }
                if queries[..i].iter().all(|q| *q / 4 != queries[i] / 4) { folded += 1; }
            }
            solana_program::log::sol_log_64(0x4842515545525900, 22, distinct, folded, 0);
        }
''');n=p.with_suffix('.rs.new');n.write_text(s);n.replace(p)
PY
export PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin
cd "$D/src-d634"
T=/home/dombarker/.local/share/solana/install/releases/3.1.13/solana-release/bin/cargo-build-sbf
for kind in deploy meas; do
 pool=4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1
 if [ "$kind" = meas ]; then pool=37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt; fi
 mkdir -p "$D/query-elf/$kind"
 env CARGO_TARGET_DIR="$D/target-verifier-d634" CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4 CARGO_TARGET_SBPF_SOLANA_SOLANA_RUSTFLAGS='-C link-arg=--threads=4' ASPIS_R1_POOL_PROGRAM_ID="$pool" ASPIS_R1_REGISTRY_PROGRAM_ID=9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q "$T" --manifest-path "$D/src-d634/programs/r1-cost-probe/Cargo.toml" --sbf-out-dir "$D/query-elf/$kind" --features aspis --skip-tools-install --offline -j 4 -- --locked > "$D/query-build-$kind.log" 2>&1
 sha256sum "$D/query-elf/$kind/"*.so
done
rm -rf "$D/target-verifier-d634"

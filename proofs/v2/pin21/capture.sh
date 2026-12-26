#!/usr/bin/env bash
# Capture the master after the first checkpoint for both assets and mints.
set -euo pipefail
p=$(cd "$(dirname "$0")" && pwd)
awk -F '\t' 'NR > 1 { print $3 "  elf/" $1 }' "$p/pin21-elf.tsv" | sha256sum -c -
bin=harness/stage/proofs/emission/r1-cost-probe/src/bin
src=$bin/v2_pin6_lifecycle_matrix.rs
echo "46ba211ade13a8a5c981bd2079db8a6d630074ffe297821f3ccfda53effba1f4  $src" | sha256sum -c -
python3 -B - "$src" <<'PY'
from pathlib import Path
import sys
path = Path(sys.argv[1])
s = path.read_text()
marker = '    println!("  [{asset_label}] AS2C checkpoint 0 OK'
assert s.count(marker) == 1
s = s.replace(marker, '''    let master_image = s.get_account(&addr(master_key)).unwrap().data;
    ensure!(master_image.len() == 384);
    println!("MASTER {asset_label} {}", master_image.iter().map(|b| format!("{b:02x}")).collect::<String>());
''' + marker)
path.with_name("pin7_capture.rs").write_text(s)
PY
export RAYON_NUM_THREADS=2 REG=2
bash host.sh pin7_capture
cp logs/build_harness.time logs/capture-build.time
for BUMP in 254 241; do
    export BUMP
    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
      /usr/bin/time -f '%x %e %M %W' -o "logs/capture-$BUMP.time" \
      harness-target/release/pin7_capture elf/aspis_pool.so elf/aspis_r1_cost_probe_program.so \
        elf/spl_noop.so "evidence/capture-$BUMP.json" matrix-cache >"logs/capture-$BUMP.log" 2>&1
    cmp "evidence/capture-$BUMP.json" "evidence/matrix-$BUMP-2.json"
done
awk '/^MASTER / {print $2, $3}' logs/capture-{241,254}.log | LC_ALL=C sort -u >receipts/masters.txt

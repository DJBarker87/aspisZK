#!/usr/bin/env bash
# Supply a fresh copy of the R3 production tree. Only add a host example.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:?supply the R3 source directory}"
python3 -B "$here/builder.py" .
example=crates/aspis-statement/examples/builder13.rs
echo "81130698aff3a03a7c6bbbe0aedbd3d454fc96b5019a3764de9149e4bdb4ea83  $example" | sha256sum -c -
systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  /usr/bin/time -f 'builder13\t%x\t%e\t%M\t%W' \
  cargo +1.94.1 run --offline --locked --release -j3 -p aspis-statement \
  --features r0,pool-v1-kernel,pool-v1-pair-forest-packed-range-audit,pool-v1-pair-forest-semantic-factor-audit \
  --example builder13 >builder13.tsv
diff -u <(tail -n+2 "$here/builder.tsv") builder13.tsv

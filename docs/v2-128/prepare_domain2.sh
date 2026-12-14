#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?usage: prepare_domain2.sh <new_dir> [log2_n] [queries] [--speed]}
log2_n=${2:-21}
queries=${3:-21}
speed=${4:-}

bash "$here/prepare_bincu.sh" "$out" opt7
cd "$out/source"
cp "$here/domain2_scale.py" \
   "$here/domain2_speed.py" \
   "$here/speed_kernels.rs" \
   "$here/speed_bench.rs" \
   "$here/speed_wasm_lib.rs" \
   "$here/speed_chrome_index.html" \
   "$here/speed_chrome_worker.js" \
   "$here/speed_chrome_run.py" .
cp "$here/speed_bench.rs" crates/aspis-r1-cost-probe/examples/speed_bench.rs

if [ "$log2_n" != "24" ]; then
    python3 domain2_scale.py . "$log2_n" "$queries"
fi

if [ "$speed" = "--speed" ]; then
    python3 domain2_speed.py .
fi

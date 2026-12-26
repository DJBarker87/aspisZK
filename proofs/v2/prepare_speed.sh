#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?supply a new directory}
variant=${2:-a2t}

case "$variant" in
    a4t|a2t) ;;
    *)
        echo "unknown variant: $variant (expected a4t or a2t)" >&2
        exit 1
        ;;
esac

bash "$here/prepare_ram.sh" "$out" "$variant" 5
cd "$out/source"
cp "$here/speed_kernels.rs" "$here/speed_opt.py" "$here/speed_bench.rs" \
   "$here/speed_wasm_lib.rs" "$here/speed_chrome_index.html" \
   "$here/speed_chrome_worker.js" "$here/speed_chrome_run.py" \
   "$here/speed_profile_overlay.py" "$here/speed_profile_bench.rs" \
   "$here/speed_profile_wasm_lib.rs" "$here/speed_profile_wasm_run.js" .
cp "$here/speed_bench.rs" crates/aspis-r1-cost-probe/examples/speed_bench.rs
cp "$here/speed_profile_bench.rs" crates/aspis-r1-cost-probe/examples/speed_profile_bench.rs

python3 speed_opt.py

if [ -f "$here/speed-${variant}-sources.sha256" ]; then
    cp "$here/speed-${variant}-sources.sha256" speed-sources.sha256
    shasum -a 256 -c speed-sources.sha256
fi

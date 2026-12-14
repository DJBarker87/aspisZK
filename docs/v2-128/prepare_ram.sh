#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?supply a new directory}
variant=${2:-a2t}
stage=${3:-5}

case "$variant" in
    a4t|a2t) ;;
    *)
        echo "unknown variant: $variant (expected a4t or a2t)" >&2
        exit 1
        ;;
esac

bash "$here/prepare_arity.sh" "$out" "$variant"
cd "$out/source"
cp "$here/ram_reduce.py" "$here/ram_profile_hooks.py" \
   "$here/ram_prover_bench.rs" "$here/ram_prover_profile.rs" \
   "$here/ram_wasm_cargo.toml" "$here/ram_wasm_lib.rs" "$here/ram_wasm_run.js" .
cp "$here/ram_prover_bench.rs" crates/aspis-r1-cost-probe/examples/ram_prover_bench.rs
cp "$here/ram_prover_profile.rs" crates/aspis-r1-cost-probe/examples/ram_prover_profile.rs

python3 ram_reduce.py --stage "$stage"

if [ "$stage" = "5" ] && [ -f "$here/ram-${variant}-sources.sha256" ]; then
    cp "$here/ram-${variant}-sources.sha256" ram-sources.sha256
    shasum -a 256 -c ram-sources.sha256
fi

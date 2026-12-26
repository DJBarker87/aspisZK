#!/usr/bin/env bash
# Run on the Linux build host in a new sibling of the PIN-6 workspace.
set -euo pipefail
source_dir=$(realpath "${1:?specify the prepared PIN-6 directory}")
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "$(dirname "$source_dir")/cubudget.XXXXXXXX")
cd "$work"
printf 'Working directory %s\n' "$PWD"
mkdir logs
cp -a "$source_dir/elfrel" elf
cp "$source_dir/elf-aux/spl_noop.so" elf/
cp -a --reflink=auto "$source_dir/harness-target" harness-target
cp -a "$source_dir/harness" harness
sha256sum -c - <<EOF
7ba70e6bd8f9808e87b5da94536f6a59b9c167947ac8f48ff7554fa6aabc5a54  $source_dir/build_harness.sh
74863c578f1540bac3dc79c7c8a798a07fda93dcb5c1b74b90993026d5892486  elf/aspis_pool.so
e164995bde7cf163ab94bff7224abd0a6b7167e751c59fdd2c60314c8b0373ed  elf/aspis_r1_cost_probe_program.so
79ece80b350da5e04b53288585a3b5ba662019227d52f443c716c4c0b94387c9  elf/spl_noop.so
EOF
# Register tracing adds hex and nom. Verify the resulting offline lock.
sed 's/-j 3/-j 2/; s/--locked //' "$source_dir/build_harness.sh" >build.sh
crate=stage/proofs/emission/r1-cost-probe
programs=(elf/aspis_pool.so elf/aspis_r1_cost_probe_program.so elf/spl_noop.so)
scope() {
    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
        /usr/bin/time -f '%x %e %M %W' "$@"
}
build() {
    bash build.sh "$1"
    grep -q 'Finished .*release' logs/build_harness.log
    echo "f536a6a6e255aaee383b5cbfdf871b61db623b7a8fee952cb487c2ec7f4b94a8  harness/$crate/Cargo.lock" | sha256sum -c -
}
for mode in original rollover mint; do
    for f in "$crate"/{Cargo.toml,Cargo.lock,src/bin/v2_pin6_worst_cu.rs} crates/aspis-r1-cost-probe/src/f5w24_prover.rs; do
        cp "$source_dir/harness/$f" "harness/$f"
    done
    python3 -B "$here/overlay.py" harness "$mode"
    build v2_pin6_worst_cu
    scope harness-target/release/v2_pin6_worst_cu "${programs[@]}" "$mode.json" 1500000 >"$mode.log"
    if [[ $mode != original ]]; then cmp "$here/evidence/$mode.json" "$mode.json"; fi
done
scope python3 -B "$here/collect.py" traces/*/
for variant in baseline selected; do
    f=$crate/src/bin/v2_pin6_lifecycle_matrix.rs
    cp "$source_dir/harness/$f" harness/"$f"
    python3 -B "$here/lifecycle.py" harness "$variant"
    build v2_pin6_lifecycle_matrix
    mkdir "$variant"
    SBF_TRACE_DIR="$variant/live" scope harness-target/release/v2_pin6_lifecycle_matrix \
        "${programs[@]}" "$variant.json" matrix-cache >"$variant.log"
    scope python3 -B "$here/collect.py" "$variant"/S*/
done
cmp selected.json "$here/evidence/lifecycle.json"
scope python3 -B "$here/audit.py" .

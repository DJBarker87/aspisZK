#!/usr/bin/env bash
# Run in a fresh directory on the build host. Supply the four pinned ELFs,
# the verifier cache (src and lib), the Aeneas Lake tree and optional symbols.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
elf=$(realpath "$1")
cache=$(realpath "$2")
aeneas=$(realpath "$3")
shift 3
work=$PWD
test ! -e "$work/field.bin"
export CARGO_TARGET_DIR="$work/target"
export LEAN_PATH="$cache/lib"

measure() {
    local label=$1
    shift
    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
        /usr/bin/time -f "$label exit=%x wall=%e rss_KiB=%M swaps=%W" "$@"
}
measure pin python3 "$here/pin.py" "$elf" "$cache" "$@"
(cd "$aeneas" && measure blocks lake env lean -j2 "$here/Blocks.lean")
(cd "$aeneas" && measure roots lake env lean -j2 "$here/Roots.lean")
measure generate python3 "$here/cases.py" 1024 4
measure build cargo +1.94.1 build --locked --offline --release -j2 --manifest-path "$here/Cargo.toml"
measure interpret "$work/target/release/elfcorr" "$elf/aspis_r1_cost_probe_program.so"
(cd "$aeneas" && measure evaluate lake env bash -ec \
    'cd "$1"; exec timeout 240 lean -j2 --run "$2" 2>lean.trace' bash "$work" "$here/Compare.lean")
measure compare python3 "$here/cases.py" compare

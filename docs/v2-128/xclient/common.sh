set -euo pipefail
unset PYTHONOPTIMIZE RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER CARGO_ENCODED_RUSTFLAGS \
    CHARON_TOOLCHAIN_IS_IN_PATH ASPIS_R1_POOL_PROGRAM_ID ASPIS_R1_REGISTRY_PROGRAM_ID
export PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
export PATH="${CARGO_BIN:-$HOME/.cargo/bin}:/usr/bin:/bin"
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
v2=$(dirname "$here")
export CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=3 RAYON_NUM_THREADS=1
scope() {
    local label=$1
    shift
    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
        /usr/bin/time -f '%x\t%e\t%M\t%W' -o "$out/$label.time" "$@" \
        >"$out/$label.log" 2>&1 || { tail -30 "$out/$label.log" >&2; return 1; }
    printf '%s\t' "$label"
    cat "$out/$label.time"
    awk 'NF!=4 || $1!=0 || $4!=0 {exit 1}' "$out/$label.time"
}

#!/usr/bin/env bash
# Run in a new workspace with src6 and src6pr already overlaid for PIN-7.
set -euo pipefail
v=$(cd "$(dirname "$0")/.." && pwd)
: "${LEAN_BIN:?}" "${AENEAS_LEAN:?}" "${ASPIS_TOOLS_BIN:?}"
export V2_PIN5_VP_TREE="$PWD/src6" V2_PIN5_PROVER_TREE="$PWD/src6pr"
export V2_POOL_CHARON_TARGET="$PWD/charon-target" V2_VERIFIER_CHARON_TARGET="$PWD/charon-target" V2_PROVER_CHARON_TARGET="$PWD/charon-target"
mkdir -p kit/pin5 kit/extract logs
cp "$v"/extract/{inventory.py,tools.sha256} kit/extract/
sed -e 's/CARGO_BUILD_JOBS=3/CARGO_BUILD_JOBS=2/' -e 's/--jobs 3/--jobs 2/' \
    -e 's/Pin5$/Pin7/' -e 's|"$LEAN_BIN" -j1|"$(dirname "$LEAN_BIN")/lake" env lean -j1|' \
    -e '/^mkdir -p "src\/\$ns"/a printf '\''name = "pin7"\\n'\'' > lakefile.toml' \
    "$v/pin5/emit_v2_pin5.sh" >kit/pin5/emit_v2_pin5.sh
for ns in "$@"; do
    case "$ns" in pool|verifier|prover) ;; *) exit 2 ;; esac
    test ! -e "emit/$ns"
    bash kit/pin5/emit_v2_pin5.sh "$ns" "emit/$ns" >"logs/$ns.out" 2>&1
    tail -1 "logs/$ns.out"
done

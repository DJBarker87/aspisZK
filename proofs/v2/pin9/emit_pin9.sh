#!/usr/bin/env bash
# Reproducible Charon 0.1.315 + Aeneas 0d21a9ec + Lean 4.36.0-rc2 strict extraction for V2-PIN-9:
#   - verifier -> AspisV2       (src9)
#   - prover   -> AspisV2Prover (src9pr)
#   - client   -> AspisV2Client (client9)
#
# Run in pin9.work with tool-env.sh sourced (LEAN_BIN, AENEAS_LEAN, ASPIS_TOOLS_BIN set).
# Usage: bash emit_pin9.sh <docs/v2-128 dir> [verifier|prover|client ...]
set -euo pipefail
V=$(realpath "${1:?docs/v2-128 directory}")
shift
if [[ $# -eq 0 ]]; then
    set -- verifier prover client
fi
: "${LEAN_BIN:?}" "${AENEAS_LEAN:?}" "${ASPIS_TOOLS_BIN:?}"

export V2_PIN5_VP_TREE="$PWD/src9"
export V2_PIN5_PROVER_TREE="$PWD/src9pr"
export V2_VERIFIER_CHARON_TARGET="$PWD/charon-target-verifier"
export V2_PROVER_CHARON_TARGET="$PWD/charon-target-prover"
export V2_CLIENT_CHARON_TARGET="$PWD/charon-target-client"

mkdir -p kit/pin5 kit/extract logs emit
cp "$V"/extract/{inventory.py,tools.sha256} kit/extract/
sed -e 's/CARGO_BUILD_JOBS=3/CARGO_BUILD_JOBS=2/' -e 's/--jobs 3/--jobs 2/' \
    -e 's/Pin5$/Pin9/' -e 's|"$LEAN_BIN" -j1|"$(dirname "$LEAN_BIN")/lake" env lean -j1|' \
    -e '/^mkdir -p "src\/\$ns"/a printf '\''name = "pin9"\\n'\'' > lakefile.toml' \
    "$V/pin5/emit_v2_pin5.sh" >kit/pin5/emit_v2_pin5.sh

for ns in "$@"; do
    case "$ns" in
        verifier|prover)
            test ! -e "emit/$ns"
            bash kit/pin5/emit_v2_pin5.sh "$ns" "emit/$ns" >"logs/emit-$ns.out" 2>&1
            tail -8 "logs/emit-$ns.out"
            ;;
        client)
            test ! -e "emit/client"
            bash "$V/pin24/emit_client8.sh" "$PWD/client9" "emit/client" "$V2_CLIENT_CHARON_TARGET" "$V" \
              >"logs/emit-client.out" 2>&1
            tail -8 "logs/emit-client.out"
            ;;
        *)
            echo "unknown target: $ns" >&2
            exit 2
            ;;
    esac
done

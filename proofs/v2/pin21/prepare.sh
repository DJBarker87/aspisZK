#!/usr/bin/env bash
# Construct the Pool, profile N, prover and R13 trees without compiling Rust.
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
v=$(cd "$(dirname "$0")/.." && pwd)
root=$(cd "$v/../.." && pwd)
mkdir "${1:?new output directory}"
w=$(cd "$1" && pwd)
cd "$root"
git cat-file -e '43efee80665356da7e07ca4cbb9617f7f1f01cbc^{commit}'
bash "$v/pin5/prepare_v2_pin5.sh" "$w/vp" >"$w/overlay.log"
bash "$v/pin5/prepare_v2_pin5_prover.sh" "$w/pr" >>"$w/overlay.log"
mv "$w/vp/source" "$w/src6"
mv "$w/pr/source" "$w/src6pr"
overlay() {
    python3 "$v/pin18/v2_pin6.py" "$@" >>"$w/overlay.log"
}
# Keep the two intermediate copies outside the emission inputs.
for tree in src6 src6pr; do
    for group in programs/r1-cost-probe crates/aspis-r1-cost-probe; do
        bak="$w/$tree/$group/src/lib.rs.bak"
        if test -f "$bak"; then mv "$bak" "$w/$tree-${group##*/}.bak"; fi
    done
done
overlay "$w/src6" --mode verifier-pool
overlay "$w/src6pr" --mode prover
python3 "$v/vaultbump/candidate.py" "$w/src6" >"$w/changes.sha256"
cmp "$w/changes.sha256" "$v/vaultbump/src6.sha256"
cp -R "$w/src6" "$w/src6n"
overlay "$w/src6n" --mode sbf-n
mkdir "$w/client"
git ls-files -z -- Cargo.toml crates programs v2-browser-wallet v2-wallet-service \
    docs/v2-128/cli-wallet docs/v2-128/wallet/litesvm-rpc |
    tar -cf - --null -T - | tar -xf - -C "$w/client"
overlay "$w/client" --mode client --wasm-integrity sha256-txfvMEmew0faQuxxs4T7m4ppXLzwyHhIb8C2rVtpUS8=
python3 "$v/pin20/v2_wallet13.py" "$w/client"
python3 "$v/vaultbump/client.py" "$w/client" >"$w/client.sha256"
cmp "$w/client.sha256" "$v/vaultbump/src6.sha256"

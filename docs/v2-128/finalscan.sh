set -eu
export QUERIES=25 PATH="$HOME/.cargo/bin:$HOME/.local/share/solana/install/active_release/bin:$PATH" CARGO_NET_OFFLINE=true
export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
for mode in word4 word6 word12 word16; do
 python3 finalscan.py "$mode"
 cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$PWD/full25" --features aspis --tools-version v1.57 --arch v3 -j 3 -- --locked >"$mode.build" 2>&1 || { tail -10 "$mode.build"; exit 1; }
 cp full25/aspis_r1_cost_probe_program.so "$mode.so"
 sed "s/m=contiguous/m=$mode/;s/f=\"signed-/f=\"$mode-/" settle.sh | bash
done

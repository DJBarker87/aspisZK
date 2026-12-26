set -eu
export QUERIES=25
cp sem.clean crates/aspis-r1-cost-probe/src/r1_semantic.rs
python3 q.py 25
python3 opt.py
python3 mix.py "$1"
cp crates/aspis-r1-cost-probe/src/one_tx.rs oct.orig
cp crates/aspis-r1-cost-probe/src/candidate.rs candidate.orig
cp sem.clean sem.orig
cp programs/r1-cost-probe/src/lib.rs lib.orig
python3 width.py fast8
python3 hot.py contiguous mix
bash signed.sh
export PATH="$HOME/.cargo/bin:$HOME/.local/share/solana/install/active_release/bin:$PATH" CARGO_NET_OFFLINE=true
export CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=4"
cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml --sbf-out-dir "$PWD/full25" --features aspis --tools-version v1.57 --arch v3 -j 3 -- --locked >contiguous.build 2>&1 || { tail -12 contiguous.build; exit 1; }
cp full25/aspis_r1_cost_probe_program.so contiguous.so
bash settle.sh

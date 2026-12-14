set -eu
q=$1
export PATH="$HOME/.cargo/bin:$PATH" CARGO_NET_OFFLINE=true
cp "$HOME/project-offloads/review-cu-43efee8/crates/aspis-r1-cost-probe/src/r1_semantic.rs" crates/aspis-r1-cost-probe/src/r1_semantic.rs
python3 q.py "$q"
python3 opt.py
python3 oct.py "$q"
python3 native.py
python3 retry.py
cp crates/aspis-r1-cost-probe/src/r1_semantic.rs sem.orig
cp programs/r1-cost-probe/src/lib.rs lib.orig
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --locked --offline -j2 --manifest-path stage/proofs/emission/r1-cost-probe/Cargo.toml --features r1p-check --bin relayer_stage2 >host.log 2>&1 || { tail -12 host.log; exit 1; }
cp stage2-target/release/relayer_stage2 .
export QUERIES="$q"
bash run.sh fast8 base

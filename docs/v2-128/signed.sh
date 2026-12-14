set -eu
export PATH="$HOME/.cargo/bin:$PATH" CARGO_NET_OFFLINE=true
python3 signed.py
CARGO_TARGET_DIR="$PWD/stage2-target" cargo +1.94.1 build --release --locked --offline -j2 --manifest-path stage/proofs/emission/r1-cost-probe/Cargo.toml --features r1p-check --bin relayer_stage2 >signed.build 2>&1 || { grep -A6 '^error' signed.build |head -22; exit 1; }
cp stage2-target/release/relayer_stage2 signed_runner

#!/usr/bin/env bash
# Build only in a new workspace with a copy of the PIN-6 client sources.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
p=$(realpath "$1")
(cd "$p/files" && sha256sum -c "$p/pin20-client-r13.sha256")
cp -a "$p/files/." client/
(cd client && sha256sum -c "$p/pin20-client-r13.sha256")
python3 -B "$here/client.py" client >client.sha256
cmp client.sha256 src6.sha256
export PATH=$HOME/.cargo/bin:$PATH
export CARGO_TARGET_DIR=$PWD/client/target
cd client
run() {
    local name=$1 command=$2
    shift 2
    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
        /usr/bin/time -f '%x %e %M %W' -o "../logs/$name.time" \
        cargo +1.94.1 "$command" --release --locked --offline -j2 "$@" >"../logs/$name.log" 2>&1
}
run keeper test -p v2-wallet-service --bin keeper_v2
run wallet build -p v2-browser-wallet --bin wallet_v2
run cli build --manifest-path docs/v2-128/cli-wallet/Cargo.toml

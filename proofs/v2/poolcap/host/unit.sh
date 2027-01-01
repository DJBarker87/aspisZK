#!/usr/bin/env bash
# usage: unit.sh W SRC TAG [features]
set -uo pipefail
W=$(realpath "$1"); SRC=$2; TAG=$3; FEAT=${4:-v7-pair-forest-one-tx-candidate,r1-split-checkpoint}
export PATH=$HOME/.local/share/solana/install/active_release/bin:$HOME/.cargo/bin:$PATH
cd "$W/$SRC"
CARGO_TARGET_DIR=$W/tgt-pool-test systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  /usr/bin/time -f "%x %e %M %W" -o "$W/logs/$TAG.time" \
  cargo test -p aspis-pool --release --offline --locked -j 2 --features "$FEAT" >"$W/logs/$TAG.log" 2>&1
echo "$TAG $(cat $W/logs/$TAG.time)"

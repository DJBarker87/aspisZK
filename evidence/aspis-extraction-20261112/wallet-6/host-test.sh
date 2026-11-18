#!/bin/bash
# Status: target not yet established. Work is optimized compilation and wallet tests, no proof generation.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-6"
export PATH="$HOME/.cargo/bin:$PATH" CARGO_BUILD_JOBS=2 TMPDIR="$W/tmp"
case "$1" in
  final)
    export CARGO_TARGET_DIR="$W/target"
    cd "$W/src/crates/aspis-wallet"
    cargo +1.94.1 test --release --locked --lib
    cargo +1.94.1 test --release --locked --test quiet_panic
    cargo +1.94.1 build --release --locked --examples
    ;;
  cap|wipe|panic)
    export CARGO_TARGET_DIR="$W/plant-target"
    cd "$W/plants/crates/aspis-wallet"
    # This tree is exclusively ours. Restore source before each independent mutation.
    cp "$W/src/crates/aspis-wallet/src/lib.rs" src/lib.rs
    cp "$W/src/crates/aspis-wallet/src/upload.rs" src/upload.rs
    cp "$W/src/crates/aspis-wallet/tests/quiet_panic.rs" tests/quiet_panic.rs
    python3 - "$1" <<'PY'
from pathlib import Path
import sys
if sys.argv[1]=='cap':
    p=Path('src/lib.rs'); s=p.read_text(); old='if calls > MAX_PROVER_CALLS_PER_PAYMENT_SESSION {'; assert old in s; p.write_text(s.replace(old,'if false {'))
elif sys.argv[1]=='wipe':
    p=Path('src/upload.rs'); s=p.read_text(); old='#[derive(Zeroize, ZeroizeOnDrop)]\npub(crate) struct CallKeys'; assert old in s; p.write_text(s.replace(old,'#[derive(Zeroize)]\npub(crate) struct CallKeys'))
else:
    p=Path('tests/quiet_panic.rs'); s=p.read_text(); old='aspis_wallet::install_silent_panic_hook(); // WALLET6 hook plant'; assert old in s; p.write_text(s.replace(old,'// WALLET6 hook deliberately absent'))
PY
    find src tests -type f -print0 | sort -z | xargs -0 sha256sum > "$W/plant-$1.sha256"
    set +e
    if [ "$1" = panic ]; then
      cargo +1.94.1 test --release --locked --test quiet_panic > "$W/plant-$1.log" 2>&1
    else
      FILTER=wallet6_call_cap
      [ "$1" = wipe ] && FILTER=wallet6_wiping_types
      cargo +1.94.1 test --release --locked --lib "$FILTER" > "$W/plant-$1.log" 2>&1
    fi
    rc=$?
    set -e
    echo "plant $1 cargo exit=$rc (expected 101)"
    test "$rc" = 101
    case "$1" in
      cap) rg 'wallet6_call_cap .*FAILED' "$W/plant-$1.log";;
      wipe) rg 'CallKeys:.*ZeroizeOnDrop|ZeroizeOnDrop.*not satisfied' "$W/plant-$1.log";;
      panic) rg 'child stderr:' "$W/plant-$1.log";;
    esac
    ;;
esac

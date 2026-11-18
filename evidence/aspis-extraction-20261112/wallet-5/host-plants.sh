#!/bin/bash
# Status: target not yet established. Expected work: optimized focused mutation tests.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-5"
export PATH="$HOME/.cargo/bin:$PATH" CARGO_TARGET_DIR="$W/plant-target" CARGO_BUILD_JOBS=2 TMPDIR="$W/tmp"
cd "$W/plants/crates/aspis-wallet"
cp src/spend.rs "$W/spend.real"
cp src/notes.rs "$W/notes.real"
python3 - <<'PY'
from pathlib import Path
p=Path('src/spend.rs');p.write_text(p.read_text().replace('change_value(witness.change.value)?;', 'positive_value(witness.change.value)?;'))
PY
set +e
cargo +1.94.1 test --release --locked --lib wallet5_full > "$W/plant-positive.log" 2>&1
code=$?
set -e
test "$code" = 101
rg 'wallet5_full_(value_one|larger) .*FAILED' "$W/plant-positive.log"
cp "$W/spend.real" src/spend.rs
python3 - <<'PY'
from pathlib import Path
p=Path('src/spend.rs');p.write_text(p.read_text().replace('fn redemption(value: u32, amount: u32, change_value: u32) -> Result<PreparedSpend, Error> {', 'fn redemption(value: u32, amount: u32, change_value: u32) -> Result<PreparedSpend, Error> {\n        if amount != value { return redemption(1, 1, 0); }'))
PY
set +e
cargo +1.94.1 test --release --locked --lib wallet5_refusals > "$W/plant-refusal.log" 2>&1
code=$?
set -e
test "$code" = 101
rg 'wallet5_refusals .*FAILED' "$W/plant-refusal.log"
cp "$W/spend.real" src/spend.rs
python3 - <<'PY'
from pathlib import Path
p=Path('src/notes.rs');p.write_text(p.read_text().replace('change_value(opening.value())?;', 'positive_value(opening.value())?;'))
PY
set +e
cargo +1.94.1 test --release --locked --lib wallet5_zero_change_delivery > "$W/plant-delivery.log" 2>&1
code=$?
set -e
test "$code" = 101
rg 'wallet5_zero_change_delivery .*FAILED' "$W/plant-delivery.log"
cp "$W/notes.real" src/notes.rs

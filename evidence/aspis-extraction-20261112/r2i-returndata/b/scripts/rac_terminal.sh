#!/bin/bash
# Status: target not yet established. Focused terminal-root check before the complete post driver.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
B=$W/r2ib
D=$B/results/rac-terminal-1
mkdir "$D"
LLBC=$B/x7/runs/d634ff96a62/pool/charon/out.llbc
SDK=$(ls /home/dombarker/.cargo/registry/src/index.crates.io-*/solana-system-interface-1.0.0/src/instruction.rs | head -1)
sha256sum "$LLBC" "$SDK" "$B/x7/bin/fv_emit_rac_reasons.py" "$B/x7/bin/r2ib_bindings.py" "$B/x7/bin/r2i_rac_seen.py" > "$D/inputs.sha256"
python3 -I "$B/x7/bin/fv_emit_rac_reasons.py" "$LLBC" --sdk-system "$SDK" --root aspis_pool::pair_forest::process_pair_forest_terminal_v1 --keep 64 --json "$D/report.json" > "$D/report.txt" 2>&1
python3 -I "$B/x7/bin/r2i_rac_seen.py" "$D/report.txt" "$LLBC" > "$D/coverage.txt" 2>&1
cat "$D/coverage.txt"

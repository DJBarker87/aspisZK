#!/usr/bin/env bash
# Args: clean source export, new workspace, private native cache, pinned bench CLI.
source "$(dirname "$0")/common.sh"
tree=$(realpath "${1:?source}")
mkdir "${2:?output}"
out=$(realpath "$2")
CARGO_TARGET_DIR=$(realpath -m "${3:?cache}")
export CARGO_TARGET_DIR
reference=$(realpath "${4:?folded bench CLI}")
echo "$(awk '$1=="bench-cli"{print $3}' "$v2/pin10/artifacts.tsv")  $reference" | sha256sum --quiet -c -
mkdir "$out/source"
cp -R "$tree/." "$out/source/"
cd "$out/source"
python3 -B "$here/overlay.py" .
sha256sum --quiet -c "$here/candidate.sha256"
unset RUSTFLAGS CARGO_PROFILE_RELEASE_CODEGEN_UNITS CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS RUSTUP_TOOLCHAIN
scope tests cargo +1.94.1 test --release --locked --offline -j3 -p v2-browser-wallet --lib -- --test-threads=1
# Add fixed-master exports only to this test copy, after the production tests.
cat "$v2/pin8/test_driver.rs" >> crates/aspis-r1-cost-probe/src/f5w24_prover.rs
cat "$v2/pin9/fixture.rs" >> v2-browser-wallet/src/lib.rs
cp "$here/parity.rs" v2-browser-wallet/src/bin/xclient_parity.rs
scope build cargo +1.94.1 build --release --locked --offline -j3 -p v2-browser-wallet --bin xclient_parity
scope reference "$reference" parity
scope ranges "$CARGO_TARGET_DIR/release/xclient_parity"
cd "$out"
cmp reference.log ranges.log
python3 - "$v2/pin10/parity.json" <<'PY'
from pathlib import Path
import hashlib, json, sys
expected = json.loads(Path(sys.argv[1]).read_text())
proof = Path("ranges.log").read_bytes()
actual = hashlib.sha256(proof).hexdigest()
if len(proof) != expected["proof_bytes"] or actual != expected["sha256"]:
    sys.exit("proof mismatch")
Path("parity.tsv").write_text(f"bytes\tsha256\n{len(proof)}\t{actual}\n")
PY

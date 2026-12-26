"""Apply the 5-file deterministic parity test delta to a disposable copy of the V2-PIN-5R8 tree.

Production builds omit the fixed-master parity entry points and pin the production wasm SRI digest.
This script is used only to verify parity between the V2-PIN-5R8 CLI and 1/2/4/8-thread Chromium
workers against docs/v2-128/pin14/bench.sha256.
"""
import hashlib
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
repo = here.parents[2]
if len(sys.argv) != 2:
    sys.exit("Usage: bench_delta.py DISPOSABLE_COPY")
root = Path(sys.argv[1]).resolve()
if root == repo:
    sys.exit("Refusing to apply bench test delta to the repository root")

PROD_SRI = "sha256-k5wIPRrzBdPGAmCnRjbVn1Tp6Use+DBm+lOaAFv84RU="
BENCH_SRI = "sha256-ggrYh+woI+wevdefx4ZgI/4Biwh9z2x9DvmIR9VmLH8="

def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected exactly 1 occurrence of: {old!r}")
    return text.replace(old, new, 1)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

# 0. Verify starting copy matches the V2-PIN-5R8 production manifest (47 files).
folded = (here / "folded-client.sha256").read_text().splitlines()
for line in folded:
    digest, rel = line.split()
    got = sha(root / rel)
    if got != digest:
        raise ValueError(f"input mismatch before bench delta: {rel} ({got} != {digest})")

pin8 = here.parent / "pin8"
pin9 = here.parent / "pin9"

# 1. crates/aspis-r1-cost-probe/src/f5w24_prover.rs: append test_driver.rs.
probe = root / "crates/aspis-r1-cost-probe/src/f5w24_prover.rs"
probe.write_text(probe.read_text() + (pin8 / "test_driver.rs").read_text())

# 2. v2-browser-wallet/src/lib.rs: append pin9/fixture.rs (canonical builder fixture).
lib = root / "v2-browser-wallet/src/lib.rs"
lib.write_text(lib.read_text() + (pin9 / "fixture.rs").read_text())

# 3. v2-browser-wallet/src/bin/wallet_v2.rs: add `parity` CLI subcommand.
cli = root / "v2-browser-wallet/src/bin/wallet_v2.rs"
cli.write_text(replace_once(
    cli.read_text(),
    "fn main() {",
    """fn main() {
    if std::env::args().nth(1).as_deref() == Some("parity") {
        use std::io::Write;
        std::io::stdout().write_all(&v2_browser_wallet::parity(None)).unwrap();
        return;
    }""",
))

# 4. v2-browser-wallet/src/browser_payment_v2.rs: export parity_proof to wasm_bindgen.
bp = root / "v2-browser-wallet/src/browser_payment_v2.rs"
bp.write_text(bp.read_text() + """
#[wasm_bindgen]
pub fn parity_proof(parallel: bool) -> Vec<u8> {
    crate::parity(if parallel { Some(sweep) } else { None })
}
""")

# 5. v2-browser-wallet/web/flow-worker.js: swap production SRI digest for bench wasm SRI digest.
fw = root / "v2-browser-wallet/web/flow-worker.js"
fw.write_text(replace_once(
    fw.read_text(),
    f"export const WASM_INTEGRITY='{PROD_SRI}';",
    f"export const WASM_INTEGRITY='{BENCH_SRI}';",
))

# Verify resulting 47-file copy matches pin14/bench.sha256 byte-for-byte.
expected = (here / "bench.sha256").read_text().splitlines()
for line in expected:
    digest, rel = line.split()
    got = sha(root / rel)
    if got != digest:
        raise ValueError(f"bench delta mismatch: {rel} ({got} != {digest})")
print(f"PASS  bench delta matches pin14/bench.sha256 ({len(expected)} files)")

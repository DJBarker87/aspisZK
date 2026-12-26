#!/usr/bin/env python3
"""V2-PIN-5-EDGENET (not the proven pin): swap the delivery-carrier program ID in the
wallet-side copies, in addition to the Pool/statement constant handled by
edgenet2/edgenet_carrier_overlay.py.

usage: edgenet_wallet_overlay.py TREE_ROOT CARRIER_BASE58 [CLI_WALLET_MAIN_RS]

TREE_ROOT is a tree from docs/v2-128/wallet/prepare_v2_wallet.sh.  Steps:
  1. run edgenet2/edgenet_carrier_overlay.py on TREE_ROOT (statement constant);
  2. replace the SPL Noop ID string in each wallet-side copy listed below.
Every replacement refuses to run unless the old ID occurs exactly once in the file
(string literal), and every file named here must exist.  The optional third argument
is a copy of docs/v2-128/cli-wallet/src/main.rs, patched in place (the repository
file is never edited).
"""
import hashlib, subprocess, sys
from pathlib import Path

OLD_ID = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV"
HERE = Path(__file__).resolve().parent
TREE_FILES = [
    "v2-browser-wallet/src/balance_v2.rs",            # wallet scan, NOOP_PROGRAM
    "v2-browser-wallet/src/bin/wallet_v2.rs",         # older CLI binary, NOOP_PROGRAM
    "crates/aspis-pool-wallet-v1/src/tx_v1_ciphertext_carrier_v2.rs",  # carrier constant
]


def patch(path: Path, new_id: str) -> None:
    text = path.read_text()
    assert text.count(OLD_ID) == 1, f"{path}: old ID occurs {text.count(OLD_ID)} times, expected 1"
    out = text.replace(OLD_ID, new_id)
    path.write_text(out)
    print("patched", path.name, hashlib.sha256(out.encode()).hexdigest())


def main() -> None:
    root, new_id = Path(sys.argv[1]), sys.argv[2]
    assert new_id != OLD_ID
    subprocess.run([sys.executable, str(HERE.parent / "edgenet2/edgenet_carrier_overlay.py"), str(root), new_id], check=True)
    for rel in TREE_FILES:
        patch(root / rel, new_id)
    if len(sys.argv) > 3:
        patch(Path(sys.argv[3]), new_id)


if __name__ == "__main__":
    main()

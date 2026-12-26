#!/usr/bin/env python3
"""Generate RealWithdrawalWitness8.lean proving `HonestInputPrecondition` on the
pinned V2-PIN-5 withdrawal witness `step3_withdrawal_C1_to_C2`."""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
V2 = HERE.parent
CP7_WW = V2 / "clientproof7" / "withdrawal_witness.py"


def main() -> None:
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("proof8/src")
    out.mkdir(parents=True, exist_ok=True)
    subprocess.run([sys.executable, "-B", str(CP7_WW), str(out)], check=True)
    src = out / "RealWithdrawalWitness.lean"
    text = src.read_text()
    assert "import HonestPremises\n" in text
    text = text.replace("import HonestPremises\n", "import HonestPremises8\n", 1)
    dst = out / "RealWithdrawalWitness8.lean"
    dst.write_text(text)
    src.unlink()


if __name__ == "__main__":
    main()

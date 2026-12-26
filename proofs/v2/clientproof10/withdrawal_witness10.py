#!/usr/bin/env python3
"""Generate RealWithdrawalWitness10.lean proving `HonestInputPrecondition10`
(including `fingerprints = pinnedFingerprints`) on the pinned V2-PIN-5
withdrawal witness `step3_withdrawal_C1_to_C2`."""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
V2 = HERE.parent
CP7_WW = V2 / "clientproof7" / "withdrawal_witness.py"


def main() -> None:
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("proof10/src")
    out.mkdir(parents=True, exist_ok=True)
    subprocess.run([sys.executable, "-B", str(CP7_WW), str(out)], check=True)
    src = out / "RealWithdrawalWitness.lean"
    text = src.read_text()
    assert "import HonestPremises\n" in text
    text = text.replace("import HonestPremises\n", "import StdLib10\n", 1)
    assert "  fingerprints := fun _ => 0\n" in text
    text = text.replace(
        "  fingerprints := fun _ => 0\n",
        "  fingerprints := V2.ProverRefine2.pinnedFingerprints\n",
        1,
    )
    old_thm = """theorem realWithdrawal_honestInput :
    HonestInputPrecondition
      (fun (_ : Unit) (_ : Unit) => realPay)
      (fun (_ : Unit) (_ : Unit) => realArgs) 1 where
  valid _ _ := realValid
  fields_match _ _ := realFields_eq
  correct_tree _ _ := realCorrectTree
  budget := realBudget"""
    new_thm = """theorem realWithdrawal_honestInput10 :
    HonestInputPrecondition10
      (fun (_ : Unit) (_ : Unit) => realPay)
      (fun (_ : Unit) (_ : Unit) => realArgs) 1 where
  valid _ _ := realValid
  fields_match _ _ := realFields_eq
  correct_tree _ _ := realCorrectTree
  budget := realBudget
  fingerprints _ _ := rfl"""
    assert old_thm in text
    text = text.replace(old_thm, new_thm, 1)
    text = text.replace("#print axioms realWithdrawal_honestInput\n", "#print axioms realWithdrawal_honestInput10\n", 1)
    text = text.replace("namespace V2.ClientProof.RealWitness", "namespace V2.ClientProof.RealWitness10", 1)
    text = text.replace("end V2.ClientProof.RealWitness", "end V2.ClientProof.RealWitness10", 1)
    dst = out / "RealWithdrawalWitness10.lean"
    dst.write_text(text)
    src.unlink()


if __name__ == "__main__":
    main()

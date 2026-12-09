#!/usr/bin/env python3
"""Compare custody headline theorem statements between origin/main and HEAD."""
import json
import re
import subprocess
import sys

HEADLINES = [
    ("AspisRefine.FeeL1.sequence_solvency_fee58", "proofs/soundness/verifier-and-pool/refine/AspisFeeSeq58.lean", "sequence_solvency_fee58"),
    ("AspisRefine.BorrowFix25.withdraw_layer1_25", "proofs/soundness/relayer-updates/refine/AspisWithdrawLayer1Statement25.lean", "withdraw_layer1_25"),
    ("AspisRefine.BorrowFix25.Statement25", "proofs/soundness/relayer-updates/refine/AspisWithdrawLayer1Statement25.lean", "Statement25"),
    ("AspisRefine.FeeL1.withdraw_fee_layer1_30", "proofs/soundness/verifier-and-pool/refine/AspisFeeL1Statement30.lean", "withdraw_fee_layer1_30"),
    ("AspisRefine.FeeL1.FeeStatement30", "proofs/soundness/verifier-and-pool/refine/AspisFeeL1Statement30.lean", "FeeStatement30"),
    ("AspisRefine.NativeSol.native_physical_sequence_solvency_additive", "proofs/soundness/verifier-and-pool/refine/AspisNativePhysicalSeq.lean", "native_physical_sequence_solvency_additive"),
    ("AspisRefine.BorrowFix41.layer2_all_kinds41", "proofs/soundness/relayer-updates/refine/AspisAllKinds41.lean", "layer2_all_kinds41"),
    ("AspisRefine.FeeL1.layer2_all_kinds_fee31", "proofs/soundness/verifier-and-pool/refine/AspisFeeAllKinds31.lean", "layer2_all_kinds_fee31"),
    ("AspisRefine.BorrowFix58.sequence_solvency58", "proofs/soundness/verifier-and-pool/refine/AspisCheckpointClass58.lean", "sequence_solvency58"),
    ("AspisRefine.BorrowFix18m.deposit_layer1_17m", "proofs/soundness/relayer-updates/refine/AspisDepositLayer1Statement17m.lean", "deposit_layer1_17m"),
    ("AspisRefine.BorrowFix29.deposit_layer1_29", "proofs/soundness/relayer-updates/refine/AspisGenesisStatement29.lean", "deposit_layer1_29"),
    ("AspisRefine.BorrowFix34.deposit_layer1_34", "proofs/soundness/relayer-updates/refine/AspisRolloverOwnedStatement34.lean", "deposit_layer1_34"),
    ("AspisRefine.BorrowFix25.relative_whole_and_consistent25", "proofs/soundness/relayer-updates/refine/AspisWithdrawJointWitness25.lean", "relative_whole_and_consistent25"),
    ("AspisRefine.Fee32.fee_satisfier32", "proofs/custody/pool-v2-notes/lean/AspisFeeRelayerSatisfier32.lean", "fee_satisfier32"),
]

def extract_decl(text: str, name: str) -> str:
    pat = re.compile(rf"^((?:theorem|def)\s+{re.escape(name)}\b.*?)(?=\n(?:theorem|def|lemma|inductive|structure|abbrev|#print|end\b)|\Z)", re.M | re.S)
    m = pat.search(text)
    if not m:
        return "<NOT FOUND>"
    body = m.group(1)
    # Truncate at `:= by` or `:=` for theorem statements
    idx = body.find(":= by")
    if idx != -1:
        return body[:idx].strip()
    return body.strip()

def git_show(rev: str, path: str) -> str:
    return subprocess.check_output(["git", "show", f"{rev}:{path}"]).decode()

def main():
    base = sys.argv[1] if len(sys.argv) > 1 else "61abe449c8f"
    for fq, path, name in HEADLINES:
        before = extract_decl(git_show(base, path), name)
        after = extract_decl(open(path).read(), name)
        same = (before == after)
        print(f"=== {fq} ({'IDENTICAL' if same else 'CHANGED'}) ===")
        if not same:
            b_lines = before.splitlines()
            a_lines = after.splitlines()
            for l in b_lines:
                if l not in a_lines:
                    print(f"  - {l}")
            for l in a_lines:
                if l not in b_lines:
                    print(f"  + {l}")

if __name__ == "__main__":
    main()

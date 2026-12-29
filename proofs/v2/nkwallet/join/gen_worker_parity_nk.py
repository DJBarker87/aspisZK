#!/usr/bin/env python3
"""Generate WorkerParityNK.lean: parity theorems for unchanged worker/pack/session helpers
in AspisV2ClientPin8 vs AspisV2Client."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from gen_parity_nk import build_module

WORKER_ROOTS = [
    "f5w24_prover.serialize_c1_packed",
    "f5w24_prover.serialize_c2_packed",
    "f5w24_prover.serialize_q1_packed",
    "f5w24_prover.deserialize_top_leaves",
    "f5w24_prover.PrunedArityTree.from_top_leaves",
    "f5w24_prover.PrunedArityTree.root",
    "f5w24_prover.SharedLoPoints.new",
    "f5w24_prover.SUBTREE_LEAVES",
    "f5w24_prover.STREAM_BLOCK",
    "f5w24_prover.Host.Insts.Aspis_coreDigestDigest32",
    "f5w24_format.encode_record_f5",
    "f5w24_prover.pack_c1_channel_coeffs",
    "f5w24_prover.pack_c2_channel_coeffs",
    "f5w24_prover.pack_q1_g_coeffs",
    "aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.Insts.CoreCloneClone.clone",
    "f5w24_prover.commit_c1_f5",
    "f5w24_prover.commit_c2_f5",
    "f5w24_prover.commit_folded_g",
]


def main() -> None:
    if len(sys.argv) != 4:
        raise SystemExit("usage: gen_worker_parity_nk.py <pin7-client-funs> <pin8-client-funs> <out-dir>")
    c7, c8, out = [Path(a) for a in sys.argv[1:]]
    build_module(
        c7, c8, "AspisV2Client", "AspisV2ClientPin8",
        out / "WorkerParityNK.lean", "V2.NKWallet.WorkerParityNK",
        WORKER_ROOTS, [],
    )


if __name__ == "__main__":
    main()

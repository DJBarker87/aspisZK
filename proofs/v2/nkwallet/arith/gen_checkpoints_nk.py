#!/usr/bin/env python3
"""Generate CheckpointsNK.lean: exact monadic prefix checkpoints (beforeHelpersNK,
beforeSumNK, beforeOpeningNK, beforeCertNK, beforeReplayNK) extracted directly from
AspisV2ProverPin8/Funs.lean (4c82b27d), reusing HelpersIn/SumIn/OpeningIn/ReplayIn
from Checkpoints6."""

from pathlib import Path
import re
import sys

HEADER = """import AspisV2ProverPin8.Funs
import Checkpoints6
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
noncomputable section
namespace AspisV2ProverPin8
open AspisV2Prover
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic AspisV2Prover.aspis_core.field.decic

"""


def generate(source: str) -> str:
    def project(name: str, probe: str, result: str, start: str, end: int, value: str, count: int = 1) -> str:
        body = source.split("def f5w24_prover." + name + "\n", 1)[1].split("\n\n", 1)[0]
        body = re.sub(r"\(\(alloc.vec.Vec Std.U8\) × \(Array Std.Usize\s+4#usize\)\)", result, body)
        pattern = r"^( +)" + re.escape(start) + r".*?(?=^" + " " * end + r"\| core.ops.control_flow.ControlFlow.Break)"
        body, n = re.subn(pattern, lambda m: m[1] + value + "\n", body, flags=re.M | re.S)
        if n != count:
            raise ValueError(f"{name}: found {n} sites, expected {count}")
        return f"def {probe}\n" + "\n".join(line.rstrip() for line in body.splitlines()) + "\n\n"

    attempt = project(
        "prove_f5w24_attempt", "beforeHelpersNK", "HelpersIn",
        "f5w24_prover.commit_helpers aspis_", 18,
        "ok (core.result.Result.Ok ⟨val8, base_coeffs1, a6, val, noised, base_rows1, val4, val5, val6, c1_salt_seed, c2_salt_seed, folded_salt_seed⟩)",
    )
    sums = project(
        "commit_helpers", "beforeSumNK", "SumIn",
        "let (r8, state8, sem_bytes9)", 18,
        "ok (core.result.Result.Ok ⟨{ base := base_rows, h1 := h1_rows, h2 := h2_rows, d := d_rows }, d_coeffs, wide7⟩)",
        2,
    )
    opening = project(
        "commit_helpers", "beforeOpeningNK", "OpeningIn",
        "f5w24_prover.prove_opening", 26,
        "ok (core.result.Result.Ok ⟨val4, a1, a2, sem_bytes10, state31, alpha, z0, z1, z2⟩)",
        2,
    )
    paths = project(
        "append_paths", "beforeCertNK", "ReplayIn",
        "let s3 := alloc.vec.Vec.deref prefix3", 12,
        "ok (core.result.Result.Ok ⟨prefix3, alpha, z, kappa, rho, pair, queries, state⟩)",
    )
    paths = paths.replace(
        "def beforeCertNK\n",
        """def beforeCertNK
  (alpha : Array Quintic 10#usize) (z : Array QuinticCirclePoint 3#usize)
  (kappa rho : Quintic) (pair : Array Decic 2#usize) (state : Array U8 32#usize)
""",
    )
    replay = project(
        "prove_opening", "beforeReplayNK", "ReplayIn",
        "f5w24_prover.append_paths aspis_", 12,
        """beforeCertNK alpha (Array.make 3#usize [z0, z1, z2]) kappa draw.1
                (Array.make 2#usize [alpha0, alpha1]) draw.2.state
                aspis_coredigestDigest32Inst «public» hash fast_sha shared1024 shared256
                c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
                c2_tree h1_coeffs h2_coeffs val1 q1 val2 ranks prefix11""",
    )
    assert replay.count("let _ ←") == 1
    replay = replay.replace("let _ ←", "let draw ←")
    return HEADER + attempt + sums + opening + paths + replay + "end AspisV2ProverPin8\nend\n"


def main() -> None:
    if len(sys.argv) != 3:
        raise SystemExit("usage: gen_checkpoints_nk.py <AspisV2ProverPin8/Funs.lean> <out.lean>")
    src = Path(sys.argv[1]).read_text()
    out = Path(sys.argv[2])
    out.write_text(generate(src))
    print(f"Wrote {out} ({out.stat().st_size} bytes)")


if __name__ == "__main__":
    main()

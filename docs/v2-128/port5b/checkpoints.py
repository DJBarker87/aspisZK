"""Read arguments at four call sites in the PIN-5 Aeneas emission.

Each projection keeps the control flow up to the call, including early exits.
The Lean proofs reduce the original and the projection on the same inputs.
"""
import re

HEADER = """import AspisV2Prover.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
noncomputable section
namespace AspisV2Prover
open aspis_core.field aspis_core.field.quintic aspis_core.field.decic

structure HelpersIn where
  c1 : f5w24_prover.PrunedArityTree
  coeffs : Array (Array M31 1024#usize) 27#usize
  dc : Array Quintic 1024#usize
  encoded : alloc.vec.Vec U8
  noised : aspis_statement.pool_v1.f5w24_trace.Trace24
  base : Array (Array M31 1024#usize) 27#usize
  d : Array Quintic 1024#usize
  pad1 : Array Quintic 1024#usize
  pad2 : Array Quintic 1024#usize
  salt1 : Array U8 32#usize
  salt2 : Array U8 32#usize
  salt3 : Array U8 32#usize

structure SumIn where
  cols : f5w24_prover.ColumnsRef
  dc : Array Quintic 1024#usize
  wide : Array Quintic 17#usize

structure OpeningIn where
  c2 : f5w24_prover.PrunedArityTree
  a1 : Array Quintic 1024#usize
  a2 : Array Quintic 1024#usize
  sem : alloc.vec.Vec U8
  state : Array U8 32#usize
  alpha : Array Quintic 10#usize
  z0 : QuinticCirclePoint
  z1 : QuinticCirclePoint
  z2 : QuinticCirclePoint

structure ReplayIn where
  buf : alloc.vec.Vec U8
  alpha : Array Quintic 10#usize
  z : Array QuinticCirclePoint 3#usize
  kappa : Quintic
  rho : Quintic
  pair : Array Decic 2#usize
  queries : Array U32 21#usize
  state : Array U8 32#usize

"""

def generate(source):
    def project(name, probe, result, start, end, value, count=1):
        body = source.split("def f5w24_prover." + name + "\n", 1)[1].split("\n\n", 1)[0]
        body = re.sub(r"\(\(alloc.vec.Vec Std.U8\) × \(Array Std.Usize\s+4#usize\)\)", result, body)
        pattern = r"^( +)" + re.escape(start) + r".*?(?=^" + " " * end + r"\| core.ops.control_flow.ControlFlow.Break)"
        body, n = re.subn(pattern, lambda m: m[1] + value + "\n", body, flags=re.M | re.S)
        if n != count:
            raise ValueError(f"{name}: found {n} sites, expected {count}")
        return f"def {probe}\n" + "\n".join(line.rstrip() for line in body.splitlines()) + "\n\n"

    attempt = project("prove_f5w24_attempt", "beforeHelpers", "HelpersIn",
        "f5w24_prover.commit_helpers aspis_", 18,
        "ok (core.result.Result.Ok ⟨val8, base_coeffs1, a6, val, noised, base_rows1, val4, val5, val6, c1_salt_seed, c2_salt_seed, folded_salt_seed⟩)")
    sums = project("commit_helpers", "beforeSum", "SumIn",
        "let (r8, state8, sem_bytes9)", 18,
        "ok (core.result.Result.Ok ⟨{ base := base_rows, h1 := h1_rows, h2 := h2_rows, d := d_rows }, d_coeffs, wide7⟩)", 2)
    opening = project("commit_helpers", "beforeOpening", "OpeningIn",
        "f5w24_prover.prove_opening", 26,
        "ok (core.result.Result.Ok ⟨val4, a1, a2, sem_bytes10, state31, alpha, z0, z1, z2⟩)", 2)
    paths = project("append_paths", "beforeCert", "ReplayIn",
        "let s3 := alloc.vec.Vec.deref prefix3", 12,
        "ok (core.result.Result.Ok ⟨prefix3, alpha, z, kappa, rho, pair, queries, state⟩)")
    paths = paths.replace("def beforeCert\n", """def beforeCert
  (alpha : Array Quintic 10#usize) (z : Array QuinticCirclePoint 3#usize)
  (kappa rho : Quintic) (pair : Array Decic 2#usize) (state : Array U8 32#usize)
""")
    replay = project("prove_opening", "beforeReplay", "ReplayIn",
        "f5w24_prover.append_paths aspis_", 12,
        """beforeCert alpha (Array.make 3#usize [z0, z1, z2]) kappa draw.1
                (Array.make 2#usize [alpha0, alpha1]) draw.2.state
                aspis_coredigestDigest32Inst «public» hash fast_sha shared1024 shared256
                c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
                c2_tree h1_coeffs h2_coeffs val1 q1 val2 ranks prefix11""")
    # Rust discards the row 35 draw. Record both components for verifier replay.
    assert replay.count("let _ ←") == 1
    replay = replay.replace("let _ ←", "let draw ←")
    return HEADER + attempt + sums + opening + paths + replay + "end AspisV2Prover\nend\n"

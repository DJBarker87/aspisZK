"""Generate the monolithic AspisV2Client post-secrets continuation from PIN-5 sources."""
from pathlib import Path

src = Path("proof4/src/ClientResume.lean").read_text()
out = Path("proof6/src")

i1 = src.index("namespace AspisV2Client")
i2 = src.index("namespace V2.ClientProof.Seeded", i1)
body = src[i1:i2]
body = body[:body.index("  let attempt ←")] + body[body.index("  let nonce_store ←"):]
body = body.replace("f5w24_prover.resume", "f5w24_prover.withSecretsMono")
body = body.replace(
    "  (val : alloc.vec.Vec U8) (inputs : V2.ClientProof.Seeded.Inputs) :",
    """  (shared1024 : f5w24_prover.SharedLoPoints)
  (shared256 : f5w24_prover.SharedLoPoints)
  (val : alloc.vec.Vec U8) (inputs : V2.ClientProof.Seeded.Inputs)
  (attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets) :""",
)
body = body.replace(
    """  Result (core.result.Result (f5w24_prover.ProverSessionC1 × (alloc.vec.Vec
    Std.U8) × (Array Std.U8 32#usize)) verifier.Error)""",
    """  Result (core.result.Result ((alloc.vec.Vec Std.U8) × (Array Std.Usize
    4#usize)) verifier.Error)""",
)
body = body.replace(
    """                let c1_packed ←
                  f5w24_prover.serialize_c1_packed base_coeffs1 a6
                ok (core.result.Result.Ok
                  ({
                     «public»,
                     public_bytes := val,
                     c1_salt_seed,
                     c2_salt_seed,
                     folded_salt_seed,
                     noised,
                     base_rows := base_rows1,
                     base_coeffs := base_coeffs1,
                     d_rows := val4,
                     d_coeffs := a6,
                     h1_pad_rows := val5,
                     h2_pad_rows := val6
                   }, c1_packed, c1_salt_seed))""",
    """                let r15 ←
                  f5w24_prover.commit_c1_f5
                    f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () true
                    shared1024 base_coeffs1 a6 c1_salt_seed
                let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r15
                match cf8 with
                | core.ops.control_flow.ControlFlow.Continue val8 =>
                  f5w24_prover.commit_helpers
                    f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 «public»
                    () true shared1024 shared256 c1_salt_seed c2_salt_seed
                    folded_salt_seed val8 base_coeffs1 a6 val noised base_rows1
                    val4 val5 val6
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    ((alloc.vec.Vec Std.U8) × (Array Std.Usize 4#usize))
                    (core.convert.FromSame verifier.Error) residual""",
)
import re
body = re.sub(
    r"\(f5w24_prover\.ProverSessionC1\s*×\s*\(alloc\.vec\.Vec\s+Std\.U8\)\s*×\s*\(Array\s+Std\.U8\s+32#usize\)\)",
    "((alloc.vec.Vec Std.U8) × (Array Std.Usize 4#usize))",
    body,
)
assert "ProverSessionC1 ×" not in body, "Unreplaced ProverSessionC1 tuple in body!"

header = """import ConstructedSecrets
noncomputable section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.proofs false
set_option pp.maxSteps 150

"""
footer = """
namespace V2
open Lean
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let _ ← (ClientProof.Shared.abstractHash ``AspisV2Client.f5w24_prover.withSecretsMono
      (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}
end V2
"""
(out / "MonoContinuation.lean").write_text(header + body + footer)

import AspisV2Wrap3.Funs
import AspisV2.Funs
import AspisV2Prover.Funs
import ProverBase

/-!
# Wrap3Predicate — Shared Live-Oracle `Digest32` and Verification Predicates

Shared by both:
- `Wrap3Witness.lean` (completeness-track non-vacuous real-proof witness via `iff.TopIff` and
  `iff.AcceptingFixture`, on `V2-PIN-5` withdrawal `ae8c6915...`), and
- `Rel2RelBrowserV3.lean` (single combined live-oracle + full `AS2REL01`-framed browser privacy
  theorem from `BrowserPayment::new`, via `SubmittedBound15`).

Uses only `V2-PIN-5` base objects (`AspisV2`, `AspisV2Prover`, `ProverBase`) and `AspisV2Wrap3`,
with zero `sorry`, zero `native_decide`, and zero new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

noncomputable section
namespace V2.Wrap3

open Aeneas Aeneas.Std Result ControlFlow
open V2.Sound.RO V2.Sound.RO.Exchange V2.ProverRefine2

/-- Exact prover receipt output type (definitionally equal to `V2.Coupling.Retry5.Output`). -/
abbrev ProverOutput : Type :=
  Result (core.result.Result
    (alloc.vec.Vec Std.U8 × Array Std.Usize 4#usize × Std.U8)
    AspisV2Prover.verifier.Error)

/-- Exact random-oracle type (definitionally equal to `MultiRho3.Hash`). -/
abbrev ROFunction : Type := Bytes → Digest

/-- 32-byte `Array Std.U8 32#usize` representation of a model `Digest` (definitionally equal
    to `V2.Coupling.R3.block`). -/
def digestBlock (d : Digest) : Array Std.U8 32#usize :=
  blockOfBytes (octets d)

/-- Random-oracle `Digest32 AspisV2.SolanaDigest` instance for `AspisV2Wrap3` wired directly to
    a live oracle `H : Bytes → Digest`. Its image under `AspisV2Wrap3.toVerifierDigest32` matches
    `V2.Refine.Iff.pureDispatch (V2.Refine.oracle (fun k => digestBlock (H k)))` definitionally. -/
def roDigest32At (H : ROFunction) : AspisV2Wrap3.aspis_core.digest.Digest32 AspisV2.SolanaDigest :=
  { coremarkerCopyInst := AspisV2.SolanaDigest.Insts.CoreMarkerCopy
    digest := fun _ parts => Result.ok (digestBlock (H (keyBytes parts)))
    digest_into := fun _ parts _ => Result.ok (digestBlock (H (keyBytes parts))) }

/-- Host hash-oracle predicate identifying pinned `aspis_prover.host_hashv` (from `AspisV2Prover`,
    used by `HostDigest24` in `browser_payment_new_24_host_with_mode`) with a live oracle `H`. -/
def HostOracle (H : ROFunction) : Prop :=
  ∀ parts : Slice (Slice Std.U8),
    _root_.aspis_prover.host_hashv parts = Result.ok (digestBlock (H (keyBytes parts)))

/-- Minimal per-receipt verifier-acceptance premise for the combined live-oracle + full-`AS2REL01`
    browser privacy theorem: whenever the multi-attempt prover succeeds within the eight-attempt
    budget (`attempt < 8`), the produced proof has length 65,372 bytes and passes pinned
    `V2-PIN-5` `AspisV2` `verify_unobserved` under `(dInst, digest)`.
    Notice that request encoding, afterstate encoding, and carrier length checks are NOT assumed
    here because both the emitted browser wrapper and the public framing post-processor execute
    them identically. -/
def Wrap3ProofVerified {HD : Type}
    (dInst : AspisV2Wrap3.aspis_core.digest.Digest32 HD) (digest : HD)
    (stmt : AspisV2Wrap3.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (o : ProverOutput) : Prop :=
  ∀ (proof : alloc.vec.Vec Std.U8) (ranks : Array Std.Usize 4#usize) (attempt : Std.U8),
    o = .ok (.Ok (proof, ranks, attempt)) →
    attempt.val < 8 →
    proof.val.length = 65372 ∧
      AspisV2Wrap3.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved
        dInst stmt (alloc.vec.Vec.deref proof) digest = .ok (.Ok ())

/-- Full 4-conjunct per-receipt publication predicate (the `V2-PIN-5R7` counterpart of
    `Wrap2ReceiptPasses`), requiring request encoding, candidate-afterstate encoding,
    carrier-length bound (`≤ 65535`), and `Wrap3ProofVerified`. In `Wrap3Witness.lean`,
    this predicate is inhabited with an actual 65,372-byte `V2-PIN-5` withdrawal proof
    (`ae8c6915...`) where `o = .ok (.Ok (proof, ranks, 0#u8))` and `verify_unobserved`
    accepts non-vacuously. -/
def Wrap3ReceiptPasses {HD : Type}
    (dInst : AspisV2Wrap3.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap3.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap3.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (carrier : Slice Std.U8) (o : ProverOutput) : Prop :=
  (∃ req_bytes, AspisV2Wrap3.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.encode req =
      .ok (.Ok req_bytes)) ∧
  (∃ after_bytes, AspisV2Wrap3.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode
      stmt.transition.candidate_afterstate = .ok after_bytes) ∧
  carrier.val.length ≤ 65535 ∧
  Wrap3ProofVerified dInst digest stmt o

end V2.Wrap3

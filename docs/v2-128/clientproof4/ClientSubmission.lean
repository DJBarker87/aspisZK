import ClientPayload
noncomputable section
namespace V2.ClientProof.Workspace
open Aeneas Aeneas.Std AspisV2Client f5w24_prover
open V2.ClientProof.Interval (Seed Output)
open Coupling Coupling.Fourteen.Worker Sound.RO Sound.RO.Exchange
set_option autoImplicit false
set_option maxRecDepth 8192
set_option pp.maxSteps 180
set_option maxHeartbeats 550000

theorem residual {S : Type} (n : Nat) (r : core.result.Result Never verifier.Error) :
    Produced (S := S) n (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (S × Output × Seed) (core.convert.FromSame verifier.Error) r) := by
  cases r with
  | Ok v => cases v
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_ok]
    exact rejected _ e

variable (H : MultiRho3.Hash)

theorem submittedFirst (s : CPublic) (t : CTrace) (seed : Seed) :
    Produced 131072 (ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.start_attempt
      (host H) (fast H) s t seed) := by
  unfold ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.start_attempt
  repeat' first
    | exact packStep _ _ _ _ (c1Length _ _)
    | (apply ignoreStep; intro x)
    | apply residual
    | (split)

theorem submittedSecond (x : ProverSessionC1) (data : Slice U8) :
    Produced 49152 (ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.finish_c1
      (host H) (fast H) x data) := by
  unfold ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.finish_c1
  repeat' first
    | exact packStep _ _ _ _ (c2Length _ _)
    | (apply ignoreStep; intro x)
    | apply rejected
    | apply residual
    | (split)

theorem submittedFolded (x : ProverSessionC2) (data : Slice U8) :
    Produced 12288 (ClientHash.AspisV2Client.f5w24_prover.ProverSessionC2.finish_c2
      (host H) (fast H) x data) := by
  unfold ClientHash.AspisV2Client.f5w24_prover.ProverSessionC2.finish_c2
  repeat' first
    | exact packStep _ _ _ _ (qLength _)
    | (apply ignoreStep; intro x)
    | apply rejected
    | apply residual
    | (split)

#print axioms submittedFirst
#print axioms submittedSecond
#print axioms submittedFolded
end V2.ClientProof.Workspace

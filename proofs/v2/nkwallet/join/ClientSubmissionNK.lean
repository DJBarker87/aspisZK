import nkwallet.join.SessionsNK
import nkwallet.join.WorkerParityNK
import ClientSubmission

noncomputable section
namespace V2.ClientProof.Workspace.NK
open Aeneas Aeneas.Std AspisV2Client f5w24_prover
open V2.ClientProof.Interval (Seed Output)
open V2.ClientProof.Workspace (Produced packStep ignoreStep rejected residual c1Length c2Length qLength)
open V2.NKWallet.WorkerParityNK
open Coupling Coupling.Fourteen.Worker Sound.RO Sound.RO.Exchange
set_option autoImplicit false
set_option maxRecDepth 8192
set_option pp.maxSteps 180
set_option maxHeartbeats 550000

variable (H : MultiRho3.Hash)

theorem submittedFirstNK (s : CPublic) (t : CTrace) (seed : Seed) :
    Produced 131072 (ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC1.start_attempt
      (host H) (fast H) s t seed) := by
  unfold ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC1.start_attempt
  simp only [eq_f5w24_prover_serialize_c1_packed]
  repeat' first
    | exact packStep _ _ _ _ (c1Length _ _)
    | (apply ignoreStep; intro x)
    | apply residual
    | (split)

theorem submittedSecondNK (x : ProverSessionC1) (data : Slice U8) :
    Produced 49152 (ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC1.finish_c1
      (host H) (fast H) x data) := by
  unfold ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC1.finish_c1
  simp only [eq_f5w24_prover_serialize_c2_packed]
  repeat' first
    | exact packStep _ _ _ _ (c2Length _ _)
    | (apply ignoreStep; intro x)
    | apply rejected
    | apply residual
    | (split)

theorem submittedFoldedNK (x : ProverSessionC2) (data : Slice U8) :
    Produced 12288 (ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC2.finish_c2
      (host H) (fast H) x data) := by
  unfold ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC2.finish_c2
  simp only [eq_f5w24_prover_serialize_q1_packed]
  repeat' first
    | exact packStep _ _ _ _ (qLength _)
    | (apply ignoreStep; intro x)
    | apply rejected
    | apply residual
    | (split)

#print axioms submittedFirstNK
#print axioms submittedSecondNK
#print axioms submittedFoldedNK
end V2.ClientProof.Workspace.NK

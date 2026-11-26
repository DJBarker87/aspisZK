import AspisPrivacyCertificate63_64t

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Original modes and first-touch flags of the real stopping branch. -/
theorem reservation_trace64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) (sec : Secrets)
    (precheck_added : publicPrecheck21 s0 = true)
    (entropy_added : getSecrets (coinsOf50 (jointCoins62 u) 0) (s0.data 0).available = .ok sec)
    (reserved_added : ∃ old ∈ store, old.2 = sec.nonce) :
    AspisRR.Round147.trace (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x) (tapeOf58 u)
      (hitCode62 s0 store publish0 (jointCoins62 u)) (fun _ => none) 0 =
      [(.memo,false),(.memo,true)] := by
  rw [hitCode_reservation64 s0 store publish0 _ sec precheck_added entropy_added reserved_added]
  have ne := precommit_ne_statement64 s0.publicInput.pubBytes s0.variant
    (sharedHash62 s0 store x s0.publicInput.pubBytes) sec.nonce
  simp only [AspisRR.Round147.trace,put,ite_true,ite_false,if_neg ne,ne,not_true_eq_false,decide_false,
    decide_true,not_false_eq_true]

/-- The real branch has a constant public path shape, including modes. -/
theorem reservation_path64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) (sec : Secrets)
    (precheck_added : publicPrecheck21 s0 = true)
    (entropy_added : getSecrets (coinsOf50 (jointCoins62 u) 0) (s0.data 0).available = .ok sec)
    (reserved_added : ∃ old ∈ store, old.2 = sec.nonce) :
    AspisRR.Round150.pathShape (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x) (tapeOf58 u)
      (hitCode62 s0 store publish0 (jointCoins62 u)) = (2,[.memo,.memo]) := by
  unfold AspisRR.Round150.pathShape
  rw [hitCode_run62,sim_reservation64 s0 store publish0 x u sec precheck_added entropy_added reserved_added,
    reservation_trace64 s0 store publish0 x u sec precheck_added entropy_added reserved_added]
  rfl

#print axioms reservation_trace64
#print axioms reservation_path64
end PTOP.AspisPrivacyCertificate62

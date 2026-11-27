import AspisPrivacyCertificate63_64s8

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Explicit nonzero State used only as a mathematical counterexample value. -/
def witnessState64 : State := fun _ => 1

theorem witnessState_nonzero64 : nonzero witnessState64 := by
  exact ⟨0,by decide⟩

/-- All coin coordinates equal one nonzero State, so entropy succeeds at fill
zero whenever that actual OS-availability input is true. -/
theorem witness_entropy64 (available : Fin 16 → Bool)
    (available_added : available 0 = true) :
    getSecrets (coinsOf50 (jointCoins62 (fun _ => witnessState64)) 0) available =
      .ok ⟨witnessState64,witnessState64,witnessState64⟩ := by
  simp only [getSecrets,coinsOf50,jointCoins62,witnessState_nonzero64,ite_true]
  rw [List.finRange_succ]
  simp only [entropy,available_added,Bool.not_true,Bool.false_eq_true,ite_false,
    witnessState_nonzero64,and_self,ite_true]

/-- Explicit counterexample to a stable extension for consumedInventory64:
all coordinates are witnessState64 and the store contains its nonce. This
retains only ADDED public admission and first-fill OS availability; it does
not refute the existence of a different provenance-based inventory. -/
theorem consumedInventory_counterexample64 {C D Pi : Type} (s0 : CallInputs21 C D)
    (publish0 : Publication → Pi)
    (precheck_added : publicPrecheck21 s0 = true)
    (available_added : (s0.data 0).available 0 = true) :
    ¬∃ ext, StableRemaining62 s0 [(witnessState64,witnessState64)]
      (consumedInventory64 s0 [(witnessState64,witnessState64)] publish0) ext := by
  rintro ⟨ext,stable_added⟩
  have guard : sourcePublicCheck s0.publicInput = true := (Bool.and_eq_true_iff.mp precheck_added).2
  apply consumedInventory_not_stable_reservation64 s0 [(witnessState64,witnessState64)] publish0
    (fun _ => witnessState64) (fun _ => witnessState64)
    ⟨witnessState64,witnessState64,witnessState64⟩ (1,.nonce) ext precheck_added guard
    (witness_entropy64 _ available_added)
    (by exact ⟨(witnessState64,witnessState64),by simp,rfl⟩) rfl (by decide) stable_added

#print axioms witnessState_nonzero64
#print axioms witness_entropy64
#print axioms consumedInventory_counterexample64
end PTOP.AspisPrivacyCertificate62

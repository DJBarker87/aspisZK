import AspisPrivacyCertificate62v1
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PTOP.ComposeCollision30P
set_option autoImplicit false
/-- The state denominator, with finite enumeration kept symbolic until its
established cardinality theorem is applied. -/
theorem state_den62 : (Fintype.card State : ℚ) = (2 : ℚ)^256 := by
  rw [state_card30]
  norm_num

theorem collision_value62 : Coll30 = (404048742200040 : ℚ) / (2 : ℚ)^256 := by
  norm_num [Coll30,Nat.choose_two_right]

theorem attempts_value62 : (CallLawPivot.K : ℚ) = 8 := rfl
#print axioms state_den62
#print axioms collision_value62
#print axioms attempts_value62
end PTOP.AspisPrivacyCertificate62

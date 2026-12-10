import AspisPrivacyCertificate62x1
import HvzkNoPole46
import HvzkNoPoleWr
import HvzkNoPole_62w23
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PTOP.ComposeCollision30P PTOP.ComposeStop45P
set_option autoImplicit false
/-- Expand the constants separately from every game term and finite sum. -/
theorem full_constants62_np (Q1 Q2 nk nr h k : Nat) (epsChk : ℚ) :
    (0 : ℚ)/1 +
      ((Q1 : ℚ) * ((28423216 : Nat) + nk) / Fintype.card State + (Q1 : ℚ) * nr / (2 : ℚ)^h) +
      (156044361 : ℚ) * ((Q2 : ℚ)+1256) * ((28423472 : ℚ)/(2 : ℚ)^256+(k : ℚ)/(2 : ℚ)^h) +
      CallLawPivot.K * epsChk + Coll30 =
      ((Q1 : ℚ) * ((28423216 : ℚ) + nk) / (2 : ℚ)^256 + (Q1 : ℚ) * nr / (2 : ℚ)^h) +
      (156044361 : ℚ) * ((Q2 : ℚ)+1256) * ((28423472 : ℚ)/(2 : ℚ)^256+(k : ℚ)/(2 : ℚ)^h) +
      8 * epsChk +
      (403939589679720 : ℚ)/(2 : ℚ)^256 := by
  rw [state_den62,collision_value62,attempts_value62]
  simp only [zero_div,zero_add,Nat.cast_add,Nat.cast_ofNat]

theorem full_constants_distinct62_np (Q1 Q2 nk nr h k : Nat) (epsChk delta : ℚ) :
    (0 : ℚ)/1 +
      ((Q1 : ℚ) * ((28423216 : Nat) + nk) / Fintype.card State + (Q1 : ℚ) * nr / (2 : ℚ)^h) / delta +
      ((156044361 : ℚ) * ((Q2 : ℚ)+1256) * ((28423472 : ℚ)/(2 : ℚ)^256+(k : ℚ)/(2 : ℚ)^h)) / delta +
      CallLawPivot.K * epsChk + Coll30 =
      ((Q1 : ℚ) * ((28423216 : ℚ) + nk) / (2 : ℚ)^256 + (Q1 : ℚ) * nr / (2 : ℚ)^h) / delta +
      ((156044361 : ℚ) * ((Q2 : ℚ)+1256) * ((28423472 : ℚ)/(2 : ℚ)^256+(k : ℚ)/(2 : ℚ)^h)) / delta +
      8 * epsChk +
      (403939589679720 : ℚ)/(2 : ℚ)^256 := by
  rw [state_den62,collision_value62,attempts_value62]
  simp only [zero_div,zero_add,Nat.cast_add,Nat.cast_ofNat]
#print axioms full_constants62_np
#print axioms full_constants_distinct62_np
end PTOP.AspisPrivacyCertificate62

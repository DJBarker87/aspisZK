import AspisPrivacyCertificate62x0
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PTOP.ComposeCollision30P PTOP.ComposeStop45P
set_option autoImplicit false
/-- Expand the constants separately from every game term and finite sum. -/
theorem full_constants62 (Q1 Q2 nk nr h k : Nat) (epsChk : ℚ) :
    (0 : ℚ)/1 +
      ((Q1 : ℚ) * ((28427056 : Nat) + nk) / Fintype.card State + (Q1 : ℚ) * nr / (2 : ℚ)^h) +
      (156044361 : ℚ) * ((Q2 : ℚ)+1256) * ((28427312 : ℚ)/(2 : ℚ)^256+(k : ℚ)/(2 : ℚ)^h) +
      CallLawPivot.K * (((4096*fibre45 : Nat) : ℚ)/(256^32 : Nat)+epsChk) + Coll30 =
      ((Q1 : ℚ) * ((28427056 : ℚ) + nk) / (2 : ℚ)^256 + (Q1 : ℚ) * nr / (2 : ℚ)^h) +
      (156044361 : ℚ) * ((Q2 : ℚ)+1256) * ((28427312 : ℚ)/(2 : ℚ)^256+(k : ℚ)/(2 : ℚ)^h) +
      8 * (((4096*fibre45 : Nat) : ℚ)/(256^32 : Nat)+epsChk) +
      (404048742200040 : ℚ)/(2 : ℚ)^256 := by
  rw [state_den62,collision_value62,attempts_value62]
  simp only [zero_div,zero_add,Nat.cast_add,Nat.cast_ofNat]

theorem full_constants_distinct62 (Q1 Q2 nk nr h k : Nat) (epsChk delta : ℚ) :
    (0 : ℚ)/1 +
      ((Q1 : ℚ) * ((28427056 : Nat) + nk) / Fintype.card State + (Q1 : ℚ) * nr / (2 : ℚ)^h) / delta +
      ((156044361 : ℚ) * ((Q2 : ℚ)+1256) * ((28427312 : ℚ)/(2 : ℚ)^256+(k : ℚ)/(2 : ℚ)^h)) / delta +
      CallLawPivot.K * (((4096*fibre45 : Nat) : ℚ)/(256^32 : Nat)+epsChk) + Coll30 =
      ((Q1 : ℚ) * ((28427056 : ℚ) + nk) / (2 : ℚ)^256 + (Q1 : ℚ) * nr / (2 : ℚ)^h) / delta +
      ((156044361 : ℚ) * ((Q2 : ℚ)+1256) * ((28427312 : ℚ)/(2 : ℚ)^256+(k : ℚ)/(2 : ℚ)^h)) / delta +
      8 * (((4096*fibre45 : Nat) : ℚ)/(256^32 : Nat)+epsChk) +
      (404048742200040 : ℚ)/(2 : ℚ)^256 := by
  rw [state_den62,collision_value62,attempts_value62]
  simp only [zero_div,zero_add,Nat.cast_add,Nat.cast_ofNat]
#print axioms full_constants62
#print axioms full_constants_distinct62
end PTOP.AspisPrivacyCertificate62

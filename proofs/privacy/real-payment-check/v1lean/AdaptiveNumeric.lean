import AspisAdaptiveHit
import AspisPrivacyCertificate63_69mc
noncomputable section
namespace PTOP.AspisPrivacyCertificate62.AdaptiveWallet
open PTOP.ComposeWidths35P PTOP.ComposeCollision30P PTOP.ComposeStop45P
open PrivacyGame PTOP.CallLawPivot AspisV8R19.SourceDuplexStep PVSim.Causal
set_option autoImplicit false

theorem conditioned_numeric (Q1 Q2 nk nr : Nat) (epsChk : ℚ)
    (hnk : nk ≤ 264) (hnr : nr ≤ 8) :
    (0 : ℚ)/1 +
      ((Q1 : ℚ) * ((N_call : ℚ) + nk) / Fintype.card State + (Q1 : ℚ) * nr / (2 ^ 190 : ℚ)) / delta190_63 +
      ManyHit.hitCharge Q2 190 K / delta190_63 +
      K * (((4096 * fibre45 : Nat) : ℚ) / (256^32 : Nat) + epsChk) + Coll30 ≤
      (Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsChk := by
  unfold ManyHit.hitCharge
  rw [call_capacity_numbers.2]
  have constants := full_constants_distinct62 Q1 Q2 nk nr 190 K epsChk delta190_63
  simp only [Nat.cast_add,Nat.cast_ofNat] at constants ⊢
  rw [constants]
  have denom : ((256^32 : Nat) : ℚ) = (2 : ℚ)^256 := by norm_num
  rw [denom,attempts_value62]
  exact total190_distinct63 Q1 Q2 nk nr epsChk hnk hnr
#print axioms conditioned_numeric
end PTOP.AspisPrivacyCertificate62.AdaptiveWallet

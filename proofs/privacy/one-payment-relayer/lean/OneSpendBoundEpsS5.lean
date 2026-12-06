import OneSpendBound

namespace PTOP.AspisPrivacyCertificate62

/-- Arithmetic only: the self-check contribution remains explicit. -/
theorem privacy_one_spend_eps_100 (Q1 Q2 : Nat) (epsChk : ℚ) :
    ((Q1 : ℚ) / 2^186 + ((Q2 : ℚ) + 1256) / 2^159 +
      1/2^108 + 1/2^200 + 8*epsChk) + 56/(2 : ℚ)^190 ≤
      ((Q1 : ℚ) + Q2 + 1) / 2^100 + 8*epsChk := by
  have h := privacy_one_spend_100 Q1 Q2
  linarith

#check privacy_one_spend_eps_100
#print axioms privacy_one_spend_eps_100
end PTOP.AspisPrivacyCertificate62

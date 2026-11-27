import Mathlib.Tactic

namespace PTOP.AspisPrivacyCertificate62

/-- Rational arithmetic for the one-spend expression, for natural query counts. -/
theorem privacy_one_spend_100 (Q1 Q2 : ℕ) :
    ((Q1 : ℚ) / 2^186 + ((Q2 : ℚ) + 1256) / 2^159 +
      1/2^108 + 1/2^200) + 56/(2 : ℚ)^190 ≤
      ((Q1 : ℚ) + Q2 + 1) / 2^100 := by
  have h1 : (0 : ℚ) ≤ Q1 := Nat.cast_nonneg Q1
  have h2 : (0 : ℚ) ≤ Q2 := Nat.cast_nonneg Q2
  norm_num
  linarith

#check privacy_one_spend_100
#print axioms privacy_one_spend_100
end PTOP.AspisPrivacyCertificate62

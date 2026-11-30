import Mathlib.Tactic

namespace PTOP.AspisPrivacyCertificate62

/-- Rational arithmetic only: the one-spend expression with the pole term
8 * epsPole included, for natural query counts, when 8 * epsPole is at most
2^-109 + 2^-137 (the range proved for the per-attempt pole constant by
total_numeric46). -/
theorem privacy_one_spend_eps_100 (Q1 Q2 : ℕ) (epsPole : ℚ)
    (h : 8 * epsPole ≤ 1/2^109 + 1/2^137) :
    ((Q1 : ℚ) / 2^186 + ((Q2 : ℚ) + 1256) / 2^159 +
      1/2^108 + 1/2^200 + 8 * epsPole) + 56/(2 : ℚ)^190 ≤
      ((Q1 : ℚ) + Q2 + 1) / 2^100 := by
  have h1 : (0 : ℚ) ≤ Q1 := Nat.cast_nonneg Q1
  have h2 : (0 : ℚ) ≤ Q2 := Nat.cast_nonneg Q2
  have h' : 8 * epsPole ≤ (1:ℚ)/2^109 + 1/2^137 := h
  norm_num at h' ⊢
  linarith

end PTOP.AspisPrivacyCertificate62

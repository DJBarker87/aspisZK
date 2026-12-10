import Mathlib.Tactic

/-! HVZK pin step 3b: arithmetic for the pole-free one-spend bound.  The stated bounds of the `_np`
headlines (`privacy_one_spend_final_np`, `privacy_one_spend_final_quick_np`, `privacy_one_spend_simulated_np`)
no longer contain the `1/2^108` pole term. -/
namespace PTOP.AspisPrivacyCertificate62

/-- `Q1/2^186 + (Q2+1256)/2^159 + 1/2^200 + 56/2^190 ≤ (Q1+Q2+1)/2^100`: the pole-free one-spend bound is below
the 100-bit expression for natural query counts. -/
theorem privacy_one_spend_nopole_100 (Q1 Q2 : ℕ) :
    ((Q1 : ℚ) / 2^186 + ((Q2 : ℚ) + 1256) / 2^159 + 1/2^200) + 56/(2 : ℚ)^190 ≤
      ((Q1 : ℚ) + Q2 + 1) / 2^100 := by
  have h1 : (0 : ℚ) ≤ Q1 := Nat.cast_nonneg Q1
  have h2 : (0 : ℚ) ≤ Q2 := Nat.cast_nonneg Q2
  norm_num
  linarith

/-- The same with the self-check slot `8 * epsChk` kept explicit (as in the `_eps` headlines). -/
theorem privacy_one_spend_nopole_eps_100 (Q1 Q2 : ℕ) (epsChk : ℚ) :
    ((Q1 : ℚ) / 2^186 + ((Q2 : ℚ) + 1256) / 2^159 + 1/2^200 + 8*epsChk) + 56/(2 : ℚ)^190 ≤
      ((Q1 : ℚ) + Q2 + 1) / 2^100 + 8*epsChk := by
  have h := privacy_one_spend_nopole_100 Q1 Q2
  linarith

#print axioms privacy_one_spend_nopole_100
#print axioms privacy_one_spend_nopole_eps_100
end PTOP.AspisPrivacyCertificate62

import AspisPrivacyCertificate63n

/- Pure numeric specialization only; it does not supply hChk. -/
noncomputable section
namespace PTOP.ComposeCheckZero
open ComposeStop45P AspisPrivacyCertificate62
set_option autoImplicit false

theorem privacy_numeric_zero (Q1 Q2 nk nr : Nat)
    (nonkey_count_added : nk ≤ 264) (key_count_added : nr ≤ 8) :
    ((Q1 : ℚ) * ((28427056 : ℚ)+nk) / (2 : ℚ)^256 +
      (Q1 : ℚ)*nr / (2 : ℚ)^190) / delta190_63 +
    ((156044361 : ℚ)*((Q2 : ℚ)+1256)*((28427312 : ℚ)/(2 : ℚ)^256+8/(2 : ℚ)^190)) / delta190_63 +
    8*((4096*fibre45 : Nat) : ℚ)/(2 : ℚ)^256 +
      (404048742200040 : ℚ)/(2 : ℚ)^256 ≤
    (Q1 : ℚ)/(2 : ℚ)^186 + ((Q2 : ℚ)+1256)/(2 : ℚ)^159 +
      1/(2 : ℚ)^108 + 1/(2 : ℚ)^200 := by
  have h := total190_distinct63 Q1 Q2 nk nr 0 nonkey_count_added key_count_added
  simpa only [add_zero, mul_zero, mul_div_assoc] using h

/-- The owner's full numeric expression loses exactly the self-check term at zero;
the independent wallet charge and every other coefficient remain unchanged. -/
theorem wallet_expression_zero (Q1 Q2 : Nat) :
    ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*0) + 56/(2 : ℚ)^190 =
    ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200) + 56/(2 : ℚ)^190 := by
  rw [mul_zero, add_zero]

#print axioms privacy_numeric_zero
#print axioms wallet_expression_zero
end PTOP.ComposeCheckZero
end

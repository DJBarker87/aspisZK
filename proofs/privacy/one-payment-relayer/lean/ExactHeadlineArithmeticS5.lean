import ExactTapeCountsS5

/-! Numeric coefficients only. Source count, rank, and game hypotheses are separate. -/
set_option maxRecDepth 4096
namespace PTOP.ExactHeadlineArithmeticS5

def distinctDenom : ℚ := 1 - 56 / (2 : ℚ)^190

theorem call_nonkey_cap : 28423216 + 264 = (28423480 : Nat) := by norm_num
theorem call_pair_count : (28423216 : Nat) * (28423216 - 1) / 2 = 403939589679720 := by norm_num

theorem improved_numerators :
    28423480 + 3840 = (28427320 : Nat) ∧
    403939589679720 + 109152520320 = (404048742200040 : Nat) := by norm_num

theorem pre_coefficient :
    ((28423480 : ℚ)/(2 : ℚ)^256 + 8/(2 : ℚ)^190) / distinctDenom ≤
      1/(2 : ℚ)^186 := by norm_num [distinctDenom]

theorem hit_coefficient :
    (156044361 : ℚ)*((28423472 : ℚ)/(2 : ℚ)^256 + 8/(2 : ℚ)^190) / distinctDenom ≤
      1/(2 : ℚ)^159 := by norm_num [distinctDenom]

theorem collision_coefficient :
    (403939589679720 : ℚ)/(2 : ℚ)^256 ≤ 1/(2 : ℚ)^200 := by norm_num

theorem pre_improves :
    ((28423480 : ℚ)/(2 : ℚ)^256 + 8/(2 : ℚ)^190) / distinctDenom ≤
    ((28427320 : ℚ)/(2 : ℚ)^256 + 8/(2 : ℚ)^190) / distinctDenom := by
  norm_num [distinctDenom]

theorem hit_improves :
    (156044361 : ℚ)*((28423472 : ℚ)/(2 : ℚ)^256 + 8/(2 : ℚ)^190) / distinctDenom ≤
    (156044361 : ℚ)*((28427312 : ℚ)/(2 : ℚ)^256 + 8/(2 : ℚ)^190) / distinctDenom := by
  norm_num [distinctDenom]

theorem collision_improves :
    (403939589679720 : ℚ)/(2 : ℚ)^256 ≤ (404048742200040 : ℚ)/(2 : ℚ)^256 := by norm_num

#check pre_coefficient
#print axioms call_nonkey_cap
#print axioms call_pair_count
#print axioms improved_numerators
#print axioms pre_coefficient
#print axioms hit_coefficient
#print axioms collision_coefficient
#print axioms pre_improves
#print axioms hit_improves
#print axioms collision_improves
end PTOP.ExactHeadlineArithmeticS5

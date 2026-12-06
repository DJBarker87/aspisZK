import RplBoundTerms15
import RplBoundTerm6

/-! Uniform security-bit theorems for the unrounded FixD redirect-resistance bound
`B_explicit b initLen`:
1. On `1 ≤ w + s + c`, `w ≤ 2^100`, `s ≤ 2^100`, `c ≤ 2^29`, `initLen ≤ 2^32`:
   `B_explicit b initLen ≤ (w + s + c) / 2^101` (101 bits uniformly, hence 100-bit line holds).
2. On `1 ≤ w + s + c`, `w ≤ 2^100`, `s ≤ 2^100`, `c ≤ 2^32`, `initLen ≤ 2^32`:
   `B_explicit b initLen ≤ (w + s + c) / 2^95` (95 bits uniformly). -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace ManySpend.RplBound

theorem uniform_101bit_calls_le_29 (b : HonestCall.Budget) (initLen : Nat)
    (hpos : 1 ≤ contractCount b)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^29) (hinit : initLen ≤ 2^32) :
    B_explicit b initLen ≤ (contractCount b : ℚ) / (2 : ℚ)^101 := by
  have hc32 : b.calls ≤ 2^32 := le_trans hc (by norm_num)
  have h1 := term1_linear_bound b hpos hw hs hc32
  have h2 := term2_linear_bound b hw hs hc32
  have h3 := term3_linear_bound b hc32
  have h4 := term4_linear_bound b hc32
  have h5 := term5_linear_bound b hc32
  have h6 := term6_linear_bound_29 b initLen hc hinit
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hcnt : (contractCount b : ℚ) = (b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ) := by
    unfold contractCount; push_cast; ring
  rw [hcnt]
  unfold B_explicit
  have hsum : (term1Klevel b + term2Root b + term3B4 b + term4B3w b + term5Swap b + term6Eps0 b initLen) *
      (2 : ℚ)^100 ≤ (1 : ℚ) / 2 * ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) := by
    linarith
  linarith

theorem uniform_100bit_calls_le_29 (b : HonestCall.Budget) (initLen : Nat)
    (hpos : 1 ≤ contractCount b)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^29) (hinit : initLen ≤ 2^32) :
    B_explicit b initLen ≤ (contractCount b : ℚ) / (2 : ℚ)^100 := by
  have h := uniform_101bit_calls_le_29 b initLen hpos hw hs hc hinit
  have hcnt0 : (0 : ℚ) ≤ (contractCount b : ℚ) := Nat.cast_nonneg _
  linarith

theorem uniform_95bit_calls_le_32 (b : HonestCall.Budget) (initLen : Nat)
    (hpos : 1 ≤ contractCount b)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^32) (hinit : initLen ≤ 2^32) :
    B_explicit b initLen ≤ (contractCount b : ℚ) / (2 : ℚ)^95 := by
  have h1 := term1_linear_bound b hpos hw hs hc
  have h2 := term2_linear_bound b hw hs hc
  have h3 := term3_linear_bound b hc
  have h4 := term4_linear_bound b hc
  have h5 := term5_linear_bound b hc
  have h6 := term6_linear_bound_32 b initLen hc hinit
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hcnt : (contractCount b : ℚ) = (b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ) := by
    unfold contractCount; push_cast; ring
  rw [hcnt]
  unfold B_explicit
  have hsum : (term1Klevel b + term2Root b + term3B4 b + term4B3w b + term5Swap b + term6Eps0 b initLen) *
      (2 : ℚ)^100 ≤ 32 * ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) := by
    linarith
  linarith

end ManySpend.RplBound
end

import RplBoundDefs

/-! Uniform linear upper bounds for Term 6 (`eps0Unrounded`) on `calls ≤ 2^29` and `calls ≤ 2^32`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace ManySpend.RplBound

theorem term6_linear_bound_29 (b : HonestCall.Budget) (initLen : Nat)
    (hc : b.calls ≤ 2^29) (hinit : initLen ≤ 2^32) :
    term6Eps0 b initLen * (2 : ℚ)^100 ≤
      (1 : ℚ) / 10^3 * ((b.work : ℚ) + (b.submissions : ℚ)) + (36 : ℚ) / 100 * (b.calls : ℚ) := by
  unfold term6Eps0 eps0Unrounded ManySpend.Arithmetic.manyPaymentBound
    ManySpend.Arithmetic.localTotal ManySpend.Arithmetic.keyTerm ManySpend.Arithmetic.progTerm
    footprintVal bndVal
  rw [ManySpend.SimFresh.epsPProved_eq, ManySpend.SimCons.epsCProved_eq,
      ManySpend.Capacity.providerReadCap_eq]
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hcU : (b.calls : ℚ) ≤ (2 : ℚ)^29 := by exact_mod_cast hc
  have hinitU : (initLen : ℚ) ≤ (2 : ℚ)^32 := by exact_mod_cast hinit
  have hcm1 : ((b.calls - 1 : Nat) : ℚ) ≤ (b.calls : ℚ) := by
    exact_mod_cast Nat.sub_le b.calls 1
  set w : ℚ := (b.work : ℚ)
  set s : ℚ := (b.submissions : ℚ)
  set c : ℚ := (b.calls : ℚ)
  have hcast1 : ((b.work + b.submissions * 1111 + 0 * 0 + b.calls * 28423216 : Nat) : ℚ) =
      w + 1111 * s + 28423216 * c := by
    dsimp [w, s, c]; push_cast; ring
  have hcast2 : ((b.work + b.submissions * 1111 + 0 * 0 + b.calls * 28423216 + b.calls * 1437 + 1 : Nat) : ℚ) =
      w + 1111 * s + 28424653 * c + 1 := by
    dsimp [w, s, c]; push_cast; ring
  have hcast3 : ((2 * (b.calls - 1) * 8 * 8 + 2 * 8 * initLen : Nat) : ℚ) =
      128 * ((b.calls - 1 : Nat) : ℚ) + 16 * (initLen : ℚ) := by
    push_cast; ring
  rw [hcast1, hcast2, hcast3]
  have hc2 : c * c ≤ (2 : ℚ)^29 * c := mul_le_mul hcU (le_refl c) hc0 (by positivity)
  have hc3 : c * c * c ≤ (2 : ℚ)^58 * c := by
    have := mul_le_mul hc2 hcU hc0 (by positivity)
    linarith
  have hcw : c * w ≤ (2 : ℚ)^29 * w := mul_le_mul hcU (le_refl w) hw0 (by positivity)
  have hcs : c * s ≤ (2 : ℚ)^29 * s := mul_le_mul hcU (le_refl s) hs0 (by positivity)
  have hc2w : c * c * w ≤ (2 : ℚ)^58 * w := by
    have : c * c ≤ (2 : ℚ)^58 := by
      have := mul_le_mul hcU hcU hc0 (by positivity); linarith
    exact mul_le_mul this (le_refl w) hw0 (by positivity)
  have hc2s : c * c * s ≤ (2 : ℚ)^58 * s := by
    have : c * c ≤ (2 : ℚ)^58 := by
      have := mul_le_mul hcU hcU hc0 (by positivity); linarith
    exact mul_le_mul this (le_refl s) hs0 (by positivity)
  have hc_cm1 : c * ((b.calls - 1 : Nat) : ℚ) ≤ (2 : ℚ)^29 * c :=
    mul_le_mul hcU hcm1 (Nat.cast_nonneg _) (by positivity)
  have hc_init : c * (initLen : ℚ) ≤ c * (2 : ℚ)^32 :=
    mul_le_mul (le_refl c) hinitU (Nat.cast_nonneg _) hc0
  linarith

theorem term6_linear_bound_32 (b : HonestCall.Budget) (initLen : Nat)
    (hc : b.calls ≤ 2^32) (hinit : initLen ≤ 2^32) :
    term6Eps0 b initLen * (2 : ℚ)^100 ≤
      (1 : ℚ) / 10^2 * ((b.work : ℚ) + (b.submissions : ℚ)) + 21 * (b.calls : ℚ) := by
  unfold term6Eps0 eps0Unrounded ManySpend.Arithmetic.manyPaymentBound
    ManySpend.Arithmetic.localTotal ManySpend.Arithmetic.keyTerm ManySpend.Arithmetic.progTerm
    footprintVal bndVal
  rw [ManySpend.SimFresh.epsPProved_eq, ManySpend.SimCons.epsCProved_eq,
      ManySpend.Capacity.providerReadCap_eq]
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hcU : (b.calls : ℚ) ≤ (2 : ℚ)^32 := by exact_mod_cast hc
  have hinitU : (initLen : ℚ) ≤ (2 : ℚ)^32 := by exact_mod_cast hinit
  have hcm1 : ((b.calls - 1 : Nat) : ℚ) ≤ (b.calls : ℚ) := by
    exact_mod_cast Nat.sub_le b.calls 1
  set w : ℚ := (b.work : ℚ)
  set s : ℚ := (b.submissions : ℚ)
  set c : ℚ := (b.calls : ℚ)
  have hcast1 : ((b.work + b.submissions * 1111 + 0 * 0 + b.calls * 28423216 : Nat) : ℚ) =
      w + 1111 * s + 28423216 * c := by
    dsimp [w, s, c]; push_cast; ring
  have hcast2 : ((b.work + b.submissions * 1111 + 0 * 0 + b.calls * 28423216 + b.calls * 1437 + 1 : Nat) : ℚ) =
      w + 1111 * s + 28424653 * c + 1 := by
    dsimp [w, s, c]; push_cast; ring
  have hcast3 : ((2 * (b.calls - 1) * 8 * 8 + 2 * 8 * initLen : Nat) : ℚ) =
      128 * ((b.calls - 1 : Nat) : ℚ) + 16 * (initLen : ℚ) := by
    push_cast; ring
  rw [hcast1, hcast2, hcast3]
  have hc2 : c * c ≤ (2 : ℚ)^32 * c := mul_le_mul hcU (le_refl c) hc0 (by positivity)
  have hc3 : c * c * c ≤ (2 : ℚ)^64 * c := by
    have := mul_le_mul hc2 hcU hc0 (by positivity)
    linarith
  have hcw : c * w ≤ (2 : ℚ)^32 * w := mul_le_mul hcU (le_refl w) hw0 (by positivity)
  have hcs : c * s ≤ (2 : ℚ)^32 * s := mul_le_mul hcU (le_refl s) hs0 (by positivity)
  have hc2w : c * c * w ≤ (2 : ℚ)^64 * w := by
    have : c * c ≤ (2 : ℚ)^64 := by
      have := mul_le_mul hcU hcU hc0 (by positivity); linarith
    exact mul_le_mul this (le_refl w) hw0 (by positivity)
  have hc2s : c * c * s ≤ (2 : ℚ)^64 * s := by
    have : c * c ≤ (2 : ℚ)^64 := by
      have := mul_le_mul hcU hcU hc0 (by positivity); linarith
    exact mul_le_mul this (le_refl s) hs0 (by positivity)
  have hc_cm1 : c * ((b.calls - 1 : Nat) : ℚ) ≤ (2 : ℚ)^32 * c :=
    mul_le_mul hcU hcm1 (Nat.cast_nonneg _) (by positivity)
  have hc_init : c * (initLen : ℚ) ≤ c * (2 : ℚ)^32 :=
    mul_le_mul (le_refl c) hinitU (Nat.cast_nonneg _) hc0
  linarith

end ManySpend.RplBound
end

import AspisPrivacyCertificate63i1
import AspisPrivacyCertificate55fP
import AspisV8R19.UniformStateFirstHit

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.Satisfier
open PTOP.PrivacyGame PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- Uniform independent coordinates, including all eight nonce coordinates. -/
def walletNu (_ : CoinCoord50) (b : State) : ℚ := uniform b

def walletMu (pc : PC50) : ℚ := ∏ cn, walletNu cn (pc cn)

/-- A cardinality comparison through powers, without computing 2^256. -/
theorem state_has_190_bits : (2 : ℚ)^190 ≤ (Fintype.card State : ℚ) := by
  rw [AspisV8R19.UniformStateFirstHit.state_card, Nat.cast_pow, Nat.cast_ofNat]
  calc
    (2 : ℚ)^190 ≤ 2^256 := pow_le_pow_right₀ (by decide) (by omega)
    _ = (256 : ℚ)^32 := by
      rw [show (256 : ℚ) = 2^8 by norm_num, ← pow_mul]

/-- This is a probability-law witness, independent of any fixed payment seed. -/
theorem wallet_product :
    KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 walletMu 190 walletNu := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro cn b
    exact div_nonneg (by decide) (Nat.cast_nonneg _)
  · intro cn
    have hn : (Fintype.card State : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [walletNu, uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hn
  · intro pc
    rfl
  · intro cn _ b
    exact le_rfl
  · intro cn _ b
    exact one_div_le_one_div_of_le (by positivity) state_has_190_bits

#print axioms wallet_product
end PTOP.Satisfier
end

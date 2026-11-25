import AspisPrivacyCertificate63_67u

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate55gP
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The announced nonce event is charged under the original wallet law.
ADDED walletKeys_added is the existing product-law contract. -/
theorem nonceDistinct_mass67 (mu : PC50 → ℚ) (h : Nat) (nu : CoinCoord50 → State → ℚ)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu h nu) :
    1 - 56 / (2 : ℚ)^h ≤ ∑ c, if Dc67 c then mu c else 0 := by
  have charged_added := distinct_mass55 (_root_.Equiv.refl PC50) nonceKey63 mu h nu walletKeys_added
    ((Finset.univ : Finset CoinCoord50).filter nonceKey63)
    (fun i hi => (Finset.mem_filter.mp hi).2)
  simp only [nonceKey_card63] at charged_added
  have binding_added : ∀ c, Dc67 c ↔ Distinct55 (_root_.Equiv.refl PC50)
      ((Finset.univ : Finset CoinCoord50).filter nonceKey63) c := nonceDistinct_binding65
  simp_rw [← binding_added] at charged_added
  norm_num only [Nat.cast_ofNat] at charged_added
  convert charged_added using 1 <;> norm_num

/-- Upper bound, not an asserted exact collision probability. -/
theorem nonceNondistinct_charge67 (mu : PC50 → ℚ) (h : Nat) (nu : CoinCoord50 → State → ℚ)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu h nu) :
    (∑ c, if Dc67 c then 0 else mu c) ≤ 56 / (2 : ℚ)^h := by
  have good_added := nonceDistinct_mass67 mu h nu walletKeys_added
  have total_added := keysProduct_total55 (_root_.Equiv.refl PC50) nonceKey63 mu h nu walletKeys_added
  have split_added : (∑ c, if Dc67 c then mu c else 0) + (∑ c, if Dc67 c then 0 else mu c) = 1 := by
    rw [← total_added,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> simp
  linarith

/-- Generic bounded-test supplier for the real, unconditioned wallet law.
ADDED conditioned_added remains explicit until the real-call Hit proof joins. -/
theorem wallet_decondition19067 (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (f : PC50 → ℚ) (eps : ℚ) (bounded_added : ∀ c, |f c| ≤ 1) (eps_added : 0 ≤ eps)
    (conditioned_added : |∑ c, condLaw55 mu Dc67 c * f c| ≤ eps) :
    |∑ c, mu c * f c| ≤ eps + 56 / (2 : ℚ)^190 := by
  have ke_added := keysEntropy_of_product55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu walletKeys_added
  have positive_added : 0 < ∑ c, if Dc67 c then mu c else 0 :=
    lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1 - 56 / (2 : ℚ)^190)
      (nonceDistinct_mass67 mu 190 nu walletKeys_added)
  exact (decondition_advantage67 mu Dc67 f eps ke_added.nonneg ke_added.total positive_added
    bounded_added eps_added conditioned_added).trans
    (add_le_add (le_refl eps) (nonceNondistinct_charge67 mu 190 nu walletKeys_added))

/-- Numeric charged form for the existing conditioned numeric expression.
This is a bounded-test transport with conditioned_added, not a real-call final. -/
theorem wallet_numeric_charged67 (Q1 Q2 : Nat) (epsChk : ℚ) (epsChk_added : 0 ≤ epsChk)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (f : PC50 → ℚ) (bounded_added : ∀ c, |f c| ≤ 1)
    (conditioned_added : |∑ c, condLaw55 mu Dc67 c * f c| ≤
      (Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsChk) :
    |∑ c, mu c * f c| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsChk) +
      56/(2 : ℚ)^190 := by
  apply wallet_decondition19067 mu nu walletKeys_added f _ bounded_added _ conditioned_added
  positivity

#print axioms nonceDistinct_mass67
#print axioms nonceNondistinct_charge67
#print axioms wallet_decondition19067
#print axioms wallet_numeric_charged67
end PTOP.AspisPrivacyCertificate62

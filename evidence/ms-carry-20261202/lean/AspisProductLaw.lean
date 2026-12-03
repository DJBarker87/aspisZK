import AspisInstanceLaw

/-! A normalized finite-horizon instance of the named law contract.
KeysProduct55 is retained; no physical randomness theorem is asserted. -/
noncomputable section
open Classical
open scoped BigOperators
namespace ManySpend2.InstanceLaw
open PTOP.Weighted55P PTOP.PrivacyGame
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] Finset.sum Finset.univ Fintype.card

def coinProduct (calls : Nat) (mu : PC50 → ℚ) (c : OrdinalCoins calls) : ℚ := ∏ i, mu (c i)
def tapeProduct (calls : Nat) (nu : CoinCoord50 → State → ℚ) (t : OrdinalTapes calls) : ℚ :=
  ∏ i, pw (jointNu62 nu) (t i)
def productDraw {A : Type} [Fintype A] (calls : Nat) (mu : PC50 → ℚ)
    (nu : CoinCoord50 → State → ℚ) (z : Draw A calls) : ℚ :=
  uniform z.1 * (coinProduct calls mu z.2.1 * tapeProduct calls nu z.2.2)

theorem product_law {A : Type} [Fintype A] (calls entropy : Nat)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu entropy nu) :
    AspisLaw A calls (productDraw calls mu nu) (coinProduct calls mu)
      (tapeProduct calls nu) mu nu entropy := ⟨keys,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem coinProduct_total (calls entropy : Nat) (mu : PC50 → ℚ)
    (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu entropy nu) :
    ∑ c, coinProduct calls mu c = 1 := by
  unfold coinProduct
  rw [sum_pi_prod]
  simp only [keysProduct_total55 _ _ _ _ _ keys, Finset.prod_const_one]

theorem tapeProduct_total (calls entropy : Nat) (mu : PC50 → ℚ)
    (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu entropy nu) :
    ∑ t, tapeProduct calls nu t = 1 := by
  unfold tapeProduct
  rw [sum_pi_prod]
  simp only [pw_sum _ (jointNu_total63 mu nu nonceKey63 entropy keys), Finset.prod_const_one]

theorem productDraw_nonneg {A : Type} [Fintype A] (calls entropy : Nat)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu entropy nu)
    (z : Draw A calls) : 0 ≤ productDraw calls mu nu z := by
  apply mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun i _ => (keysEntropy_of_product55 _ _ _ _ _ keys).nonneg _)
  · exact Finset.prod_nonneg (fun i _ => pw_nonneg _ (jointNu_nonneg63 mu nu nonceKey63 entropy keys) _)

theorem productDraw_total {A : Type} [Fintype A] (calls entropy : Nat)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu entropy nu) :
    ∑ z : Draw A calls, productDraw calls mu nu z = 1 := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ x : A → State, uniform x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Fintype.sum_prod_type]
      simp only [productDraw, ←mul_assoc, ←Finset.mul_sum,
        tapeProduct_total calls entropy mu nu keys, mul_one,
        coinProduct_total calls entropy mu nu keys]
    _ = 1 := sum_uniform51

/-- Marginal at an arbitrary selected ordinal. Adaptive reached-prefix
freshness still requires the separate structural no-selected-seed-read proof. -/
theorem selected_coin_marginal (calls entropy : Nat) (mu : PC50 → ℚ)
    (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu entropy nu)
    (i : Fin calls) (F : PC50 → ℚ) :
    ∑ c, coinProduct calls mu c * F (c i) = ∑ pc, mu pc * F pc :=
  pi_marginal (fun (_ : Fin calls) pc => mu pc)
    (fun _ => keysProduct_total55 _ _ _ _ _ keys) i F

#print axioms product_law
#print axioms coinProduct_total
#print axioms tapeProduct_total
#print axioms productDraw_nonneg
#print axioms productDraw_total
#print axioms selected_coin_marginal
end ManySpend2.InstanceLaw

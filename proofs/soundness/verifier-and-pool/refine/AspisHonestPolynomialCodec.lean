import AspisHonestCoefficientDescent
import R1SemanticCoefficientCodec
import Mathlib.Algebra.Polynomial.Degree.Support

/-! Exact serialization of descended degree-27 polynomials. The input
coefficient condition is explicit and local, not a semantic endpoint or
acceptance contract. All reconstruction is symbolic in the coefficient index. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestPolynomialCodec
attribute [local instance] Classical.propDecidable Classical.typeDecidableEq
open Polynomial AspisR1.SemanticCoefficientCodec
open AspisV8R15.ExactTowerBase AspisWideTower

abbrev lowField : Subfield WideExact := (algebraMap QM31Exact WideExact).fieldRange

local instance : Fintype lowField := Fintype.ofFinite lowField

theorem low_mem_iff (x : WideExact) : x ∈ lowField ↔ x.im = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro h
    exact RingHom.mem_fieldRange.mpr ⟨x.re, by ext <;> simp [h]⟩

theorem low_card : 27 < Fintype.card lowField := by
  rw [← Fintype.card_congr (algebraMap QM31Exact WideExact).rangeRestrictFieldEquiv.toEquiv,
    AspisV8R15.ExactTowerFinite.qm31Exact_card]
  norm_num [P]

def coefficients (p : WideExact[X]) (hp : ∀ j, (p.coeff j).im = 0) : Coefficients :=
  fun j => ⟨p.coeff j.val, hp j.val⟩

theorem polynomial_coefficients (p : WideExact[X]) (hd : p.natDegree ≤ 27)
    (hp : ∀ j, (p.coeff j).im = 0) : polynomial (coefficients p hp) = p := by
  unfold polynomial coefficients
  change (∑ i : Fin 28, C (p.coeff i.val) * X ^ i.val) = p
  rw [Fin.sum_univ_eq_sum_range (fun j : Nat => C (p.coeff j) * X ^ j)]
  exact (p.as_sum_range_C_mul_X_pow' (by omega : p.natDegree < 28)).symm

theorem serialized_readback (p : WideExact[X]) (hd : p.natDegree ≤ 27)
    (hp : ∀ j, (p.coeff j).im = 0) :
    (decodeCoefficients (encodeCoefficients (coefficients p hp))).map polynomial = some p := by
  rw [decodeCoefficients_encode, Option.map_some, polynomial_coefficients p hd hp]

/-- Apply descent to the actual forward constructor, then encode its coefficients. -/
def honestCoefficients (n : Nat) (G : (Fin n → WideExact) → WideExact)
    (hd : R0P.Sumcheck.IndDeg 27 n G)
    (closed : ∀ v, (∀ i, v i ∈ lowField) → G v ∈ lowField)
    (alpha : Fin n → WideExact) (ha : ∀ i, alpha i ∈ lowField)
    (i : Fin n) : Coefficients :=
  coefficients (HonestSumcheck.polys 27 n G hd alpha i)
    (fun j => (low_mem_iff _).mp
      (HonestCoefficientDescent.polys_coeff_mem lowField 27 n low_card G hd closed alpha ha i j))

theorem honest_polynomial (n : Nat) (G : (Fin n → WideExact) → WideExact)
    (hd : R0P.Sumcheck.IndDeg 27 n G)
    (closed : ∀ v, (∀ i, v i ∈ lowField) → G v ∈ lowField)
    (alpha : Fin n → WideExact) (ha : ∀ i, alpha i ∈ lowField) (i : Fin n) :
    polynomial (honestCoefficients n G hd closed alpha ha i) =
      HonestSumcheck.polys 27 n G hd alpha i :=
  polynomial_coefficients _ (HonestCoefficientDescent.polys_degree 27 n G hd alpha i) _

#print axioms low_mem_iff
#print axioms low_card
#print axioms polynomial_coefficients
#print axioms serialized_readback
#print axioms honest_polynomial
end AspisRefine.HonestPolynomialCodec

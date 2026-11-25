import OracleExtraAlgebra41a
noncomputable section
open scoped BigOperators
namespace I3
open Polynomial PTOP.EarlyRows PTOP.ProtocolRecords

theorem extraL_polynomial41 {F : Type} [Field F] {n : Nat}
    (dc : Column F n →ₗ[F] Vec F 56) (v : Column F n) (get : Nat → F)
    (a b : F) (coeffs : ∀ i : Fin 56, get i.val = dc v i) :
    extraL dc a b v =
      (∑ i : Fin 28, Polynomial.monomial i.val (get i.val)).eval a +
      (∑ i : Fin 28, Polynomial.monomial i.val (get (28+i.val))).eval b := by
  rw [extraL_split41]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [coeffs ⟨i.val, by omega⟩]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [coeffs ⟨28+i.val, by omega⟩]

#print axioms extraL_polynomial41
end I3

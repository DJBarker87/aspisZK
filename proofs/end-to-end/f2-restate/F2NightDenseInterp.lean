import AspisRRFastDecInterp
import GSConstraintCount
import GSInterpolationBudget

/-! The matrix passed to the existing concrete initial interpolation backend.
The size proof uses dimensions alone. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open CompPoly CompPoly.GuruswamiSudan
open AspisR1.GSConcreteInterpolation

variable {K : Type} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

def initialDenseMatrix (points : Array (K × K)) : DenseMatrix K :=
  interpolationMatrixOnBasis
    (AspisWide.GSInterpolationRowBasis.basis 1024 114689 112) points initialParams

attribute [local irreducible] AspisWide.GSInterpolationRowBasis.basis
  interpolationMatrixOnBasis denseLinearKernelContext normalizeInterpolationPolynomialOnBasis?

theorem denseInitial_uses_matrix (points : Array (K × K)) :
    initial points =
      (normalizeInterpolationPolynomialOnBasis?
        (AspisWide.GSInterpolationRowBasis.basis 1024 114689 112) =<<
          (denseLinearKernelContext K).homogeneousWitness (initialDenseMatrix points)) := by
  delta initial denseInterpolateWithBasisAndKernel initialDenseMatrix
  rfl

theorem denseInitial_interpOK : AspisRRFastDec.InterpOK (initial (K := K)) :=
  fun points hsize _ => initial_exists points hsize

omit [BEq K] [LawfulBEq K] [DecidableEq K] in
theorem initialDenseMatrix_dimensions (points : Array (K × K)) :
    (initialDenseMatrix points).rows = 6 * points.size ∧
      (initialDenseMatrix points).cols = 6480098 ∧
      (initialDenseMatrix points).data.size = (6 * points.size) * 6480098 := by
  have hrows := AspisWide.GSConstraintCount.interpolationConstraints_size_three points
  have hcols : (AspisWide.GSInterpolationRowBasis.basis 1024 114689 112).size = 6480098 := by
    rw [AspisWide.GSInterpolationRowBasis.basis_size,
      AspisWide.GSInterpolationRowBasis.rowCount_eq_weightedMonomialCount 1024 114689 112
        (by decide : 1024 * 112 ≤ 114689)]
    exact AspisWide.GSInterpolationBudget.initial_weighted_count
  simp only [initialDenseMatrix, interpolationMatrixOnBasis, initialParams,
    interpolationConstraintMatrixOnBasis, DenseMatrix.ofFn, Array.size_ofFn, hrows, hcols,
    and_self]

omit [BEq K] [LawfulBEq K] [DecidableEq K] in
theorem initialDenseMatrix_entries (points : Array (K × K)) (hsize : points.size = 1048576) :
    (initialDenseMatrix points).data.size = 40769251442688 := by
  rw [(initialDenseMatrix_dimensions points).2.2, hsize]

#print axioms denseInitial_uses_matrix
#print axioms denseInitial_interpOK
#print axioms initialDenseMatrix_dimensions
#print axioms initialDenseMatrix_entries

end AspisE2E.F2Night

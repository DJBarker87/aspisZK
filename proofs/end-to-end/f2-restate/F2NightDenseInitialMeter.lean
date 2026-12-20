import F2NightDenseFinish

/-! Specialize the interpolation meters to the original initial matrix. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open CompPoly CompPoly.DenseMatrix CompPoly.GuruswamiSudan
open AspisR1.GSConcreteInterpolation

variable {K : Type} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

abbrev initialMetered (points : Array (K × K)) : Option (CBivariate K) × InterpolationWork :=
  meterDenseMatrix (AspisWide.GSInterpolationRowBasis.basis 1024 114689 112) (initialDenseMatrix points)

attribute [local irreducible] initialDenseMatrix witnessMetered initial
  finishMetered normalizeInterpolationPolynomialOnBasis? AspisWide.GSInterpolationRowBasis.basis

private theorem initialBasis_size :
    (AspisWide.GSInterpolationRowBasis.basis 1024 114689 112).size = 6480098 := by
  rw [AspisWide.GSInterpolationRowBasis.basis_size,
    AspisWide.GSInterpolationRowBasis.rowCount_eq_weightedMonomialCount 1024 114689 112
      (by decide : 1024 * 112 ≤ 114689)]
  exact AspisWide.GSInterpolationBudget.initial_weighted_count

omit [BEq K] [LawfulBEq K] [DecidableEq K] in
private theorem initialDenseMatrix_basis (points : Array (K × K)) :
    (AspisWide.GSInterpolationRowBasis.basis 1024 114689 112).size =
      (initialDenseMatrix points).cols :=
  initialBasis_size.trans (initialDenseMatrix_dimensions points).2.1.symm

omit [BEq K] [LawfulBEq K] [DecidableEq K] in
private theorem initialDenseMatrix_cells (points : Array (K × K)) :
    (initialDenseMatrix points).data.size =
      (initialDenseMatrix points).rows * (initialDenseMatrix points).cols :=
  (initialDenseMatrix_dimensions points).2.2.trans
    (congrArg₂ Nat.mul (initialDenseMatrix_dimensions points).1
      (initialDenseMatrix_dimensions points).2.1).symm

attribute [local irreducible] meterDenseMatrix InterpolationOp.cap

theorem initialMetered_spec (points : Array (K × K)) :
    let out := meterDenseMatrix (AspisWide.GSInterpolationRowBasis.basis 1024 114689 112)
      (initialDenseMatrix points)
    out.1 =
      (normalizeInterpolationPolynomialOnBasis?
        (AspisWide.GSInterpolationRowBasis.basis 1024 114689 112) =<<
        (denseLinearKernelContext K).homogeneousWitness (initialDenseMatrix points)) ∧
    ∀ op, out.2 op ≤ op.cap (initialDenseMatrix points).rows (initialDenseMatrix points).cols :=
  meterDenseMatrix_spec (AspisWide.GSInterpolationRowBasis.basis 1024 114689 112)
    (initialDenseMatrix points) (initialDenseMatrix_basis points) (initialDenseMatrix_cells points)

theorem initialMetered_result (points : Array (K × K)) :
    (initialMetered points).1 = initial points :=
  (initialMetered_spec points).1.trans (denseInitial_uses_matrix points).symm


#print axioms initialMetered_result
#print axioms initialMetered_spec

end AspisE2E.F2Night

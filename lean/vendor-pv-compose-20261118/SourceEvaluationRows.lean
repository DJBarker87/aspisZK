import SourceRowMath
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PVSim.SourceGuard

/-- Reuses the symbolic five-digit row and inverse-row results. -/
def evaluationRows : Fin 1024 ≃ Fin 1024 where
  toFun j := ⟨rowPerm j.val,rowPerm_bound _⟩
  invFun r := ⟨PVSim.Guard.inverseRow r.val,inverseRow_bound _⟩
  left_inv j := Fin.ext (inverse_rowPerm j.val j.isLt)
  right_inv r := Fin.ext (rowPerm_inverse r.val r.isLt)

/-- Reindexing an inner product does not require unfolding its 1024 terms. -/
theorem physical_row_inner_product {Q : Type} [Semiring Q]
    (column raw : Fin 1024 → Q) :
    (∑ r : Fin 1024, column r * raw (evaluationRows.symm r)) =
      ∑ j : Fin 1024, column (evaluationRows j) * raw j := by
  have h := Equiv.sum_comp evaluationRows
    (fun r => column r * raw (evaluationRows.symm r))
  simpa only [Equiv.symm_apply_apply] using h.symm

#print axioms evaluationRows
#print axioms physical_row_inner_product
end PVSim.SourceGuard

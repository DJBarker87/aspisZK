import GuardModelDefs
import GuardModelChartCore

/-! Guard4 consequences for the authored model, following the one-column
preflight in GuardModelChartCore. No inverse-section premise is retained.
The identification of these free chart combinations with aSource is separate. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EndLink

theorem model_own_rank {Ch : Type} (c : Public Ch) (passed : guard4 c) :
    (searchColumns (List.ofFn (fun j => balancedRaw c 0 (ownRows j)))).rank = 112 :=
  passed.2.2.1 ((matrices c).semanticLane 0) ⟨0,rfl⟩

theorem model_own_inverse {Ch : Type} (c : Public Ch) (passed : guard4 c)
    (y : Fin 112 → M31) : (ownMatrix c).mulVec ((ownMatrix c)⁻¹.mulVec y) = y :=
  searched_inverse_reconstruct _ (model_own_rank c passed) y

theorem model_own_sum {Ch : Type} (c : Public Ch) (passed : guard4 c)
    (y : Fin 112 → M31) :
    ∑ i, ((ownMatrix c)⁻¹.mulVec y) i • balancedRaw c 0 (ownRows i) = y :=
  searched_sum_reconstruct _ (model_own_rank c passed) y

/-- This is the literal own component canceled by semanticResidual. It
requires no ADDED local-own equation and holds for every physical row. -/
theorem model_own_residual_zero {Ch : Type} (c : Public Ch) (passed : guard4 c)
    (row : Fin 1024) :
    balancedRaw c 0 row - ∑ i,
      ((ownMatrix c)⁻¹.mulVec (balancedRaw c 0 row)) i • balancedRaw c 0 (ownRows i) = 0 := by
  rw [model_own_sum c passed, sub_self]

theorem model_gamma_det {Ch : Type} (c : Public Ch) (passed : guard4 c) :
    gammaDet c ≠ 0 := passed.2.2.2.1

#print axioms model_own_rank
#print axioms model_own_inverse
#print axioms model_own_sum
#print axioms model_own_residual_zero
#print axioms model_gamma_det
end PTOP.GuardModel

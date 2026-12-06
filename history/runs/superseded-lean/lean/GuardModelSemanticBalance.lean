import GuardModelSemanticLinear
import GuardModelBalanceCore

/-! G2 balance transport for a linear semantic map. The pivot is included in
this sparse identity, so no nonzero-row table certificate is needed. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EarlyRows PTOP.LateRowsPivot
attribute [local instance] Classical.propDecidable Classical.decEq

 theorem balanced_unit_columns {F : Type*} [Field F] {n : Nat}
    (pivot row : Fin n → Bool) (I : Finset (Fin n → Bool)) (hp : pivot∉I) (lane : Fin 29) :
    balanceColumnsAt pivot I (Pi.single lane (Pi.single row (1 : F))) =
      if row∈insert pivot I then
        Pi.single lane (Pi.single row 1)-Pi.single lane (Pi.single pivot 1)
      else Pi.single lane (Pi.single row 1) := by
  rw [PTOP.GuardBridgeEarlyDelta2.balance_single_lane,pivot_balanced_unit pivot I hp]
  by_cases h : row∈insert pivot I
  · simp only [if_pos h]
    funext l r
    by_cases hl : l=lane <;> simp [Pi.single_apply,hl]
  · simp only [if_neg h]

 theorem linear_balanced_unit {F Y : Type*} [Field F] [AddCommGroup Y] [Module F Y] {n : Nat}
    (L : Columns F n →ₗ[F] Y) (pivot row : Fin n → Bool)
    (I : Finset (Fin n → Bool)) (hp : pivot∉I) (lane : Fin 29) :
    L (balanceColumnsAt pivot I (Pi.single lane (Pi.single row 1))) =
      if row∈insert pivot I then
        L (Pi.single lane (Pi.single row 1))-L (Pi.single lane (Pi.single pivot 1))
      else L (Pi.single lane (Pi.single row 1)) := by
  rw [balanced_unit_columns pivot row I hp lane]
  split_ifs <;> simp only [map_sub]

 theorem linear_scaled_unit {F Y : Type*} [Field F] [AddCommGroup Y] [Module F Y] {n : Nat}
    (L : Columns F n →ₗ[F] Y) (lane : Fin 29) (row : Fin n → Bool) (v : F) :
    L (Pi.single lane (Pi.single row v)) = v • L (Pi.single lane (Pi.single row 1)) := by
  have he : (Pi.single lane (Pi.single row v) : Columns F n)=v • Pi.single lane (Pi.single row 1) := by
    funext l r
    by_cases hl : l=lane <;> by_cases hr : r=row <;> simp [Pi.single_apply,hl,hr]
  rw [he,map_smul]

 theorem balanced_semantic_of_units {Ch : Type} (c : Public Ch)
    (L : Columns QM31 10 →ₗ[QM31] (Fin 271 → QM31)) (lane : Fin 29)
    (AddedUnitEntries : ∀ row : Fin 1024,
      L (Pi.single lane (Pi.single (physicalRow row) 1))=semantics c lane.val row.val)
    (AddedPivotExcluded : physicalRow 0∉c.inactive) (row : Fin 1024) :
    L (balanceColumnsAt (physicalRow 0) c.inactive
      (Pi.single lane (Pi.single (physicalRow row) 1)))=balancedSemantics c lane.val row := by
  rw [linear_balanced_unit L _ _ _ AddedPivotExcluded lane]
  by_cases h : inactive c row
  · have hm : physicalRow row∈insert (physicalRow 0) c.inactive := h
    rw [if_pos hm,AddedUnitEntries row,AddedUnitEntries 0]
    exact (if_pos h).symm
  · have hm : physicalRow row∉insert (physicalRow 0) c.inactive := h
    rw [if_neg hm,AddedUnitEntries row]
    exact (if_neg h).symm

#print axioms balanced_unit_columns
#print axioms linear_balanced_unit
#print axioms linear_scaled_unit
#print axioms balanced_semantic_of_units
end PTOP.GuardModel

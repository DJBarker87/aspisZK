import RowSum42
noncomputable section
open scoped BigOperators
namespace I3
open AspisV8R15.ExactTowerBase PTOP.EarlyRows
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] rowEquiv42 rowBits42 mle

theorem row_sum_field42 {F : Type*} [Field F] (f : (Fin 10 → Bool) → F) :
    (∑ r : Fin 1024, f (rowBits42 r)) = ∑ r : Fin 10 → Bool, f r := by
  have h := Equiv.sum_comp rowEquiv42 f
  simpa only [rowEquiv42_apply_sum] using h

theorem sum_to_mle42 {F : Type*} [Field F] (v : Column F 10) (point : List F) :
    (∑ r : Fin 1024, (∏ i : Fin 10, if rowBits42 r i then point.getD i.val 0 else 1-point.getD i.val 0) * v (rowBits42 r)) =
    mle v point := by
  exact (row_sum_field42 (fun r : Fin 10 → Bool =>
    (∏ i : Fin 10, if r i then point.getD i.val 0 else 1-point.getD i.val 0) * v r)).trans
      (model_mle_as_sum42 10 v point)

#print axioms sum_to_mle42
end I3

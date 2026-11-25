import RowIndex42
noncomputable section
open scoped BigOperators
namespace I3
open AspisV8R15.ExactTowerBase PTOP.EarlyRows
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] rowEquiv42 rowBits42

theorem rowEquiv42_apply_sum (r : Fin 1024) : rowEquiv42 r = rowBits42 r := by
  unfold rowEquiv42
  rfl

theorem row_sum42 (f : (Fin 10 → Bool) → QM31Exact) :
    (∑ r : Fin 1024, f (rowBits42 r)) = ∑ r : Fin 10 → Bool, f r := by
  have h := Equiv.sum_comp rowEquiv42 f
  simpa only [rowEquiv42_apply_sum] using h

theorem model_mle_as_sum42 {F : Type*} [Field F] (n : Nat) (v : Column F n) (point : List F) :
    (∑ r : Fin n → Bool, (∏ i : Fin n, if r i then point.getD i.val 0 else 1-point.getD i.val 0) * v r) =
    mle v point := rfl

#print axioms row_sum42
end I3

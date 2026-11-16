import R0P.Occupancy

/-! Exact occupied-row inverse split. An occupied note requires its last
commitment limb to be nonzero in this family. No nonzero fact is assumed for
the chosen spend's hash; that remains a witness-construction obligation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOccupancyTrace
open R0P
variable {K : Type} [Field K]
attribute [local instance] Classical.propDecidable

def occupiedRow (digest : Digest K) (value : K) : Fin 16 → K := fun c =>
  if c.val = 0 then 1 else if c.val = 1 then (digest 7)⁻¹
  else if h : 2 ≤ c.val ∧ c.val < 10 then digest ⟨c.val-2, by omega⟩
  else if c.val = 10 then value else 0

theorem occupied_row_iff (digest : Digest K) (value : K) :
    (∀ r ∈ occupancyLanesLiteral 1 0 0 (occupiedRow digest value), r = 0) ↔
      digest 7 ≠ 0 := by
  rw [occupancy_lanes_zero_iff]
  by_cases h : digest 7 = 0
  · simp [occupiedRow, h]
  · simp [occupiedRow, mul_inv_cancel₀ h, h]

/-- The failure at zero is an actual nonzero residual, not a rejected
mathematical inverse or a new trust hypothesis. -/
theorem zero_limb_residual (digest : Digest K) (value : K) :
    (occupancyLanesLiteral 1 0 0 (occupiedRow digest value)).getD 1 0 =
      if digest 7 = 0 then -1 else 0 := by
  by_cases h : digest 7 = 0
  · simp [occupancyLanesLiteral, occupiedRow, h]
  · simp [occupancyLanesLiteral, occupiedRow, mul_inv_cancel₀ h, h]

theorem empty_withdrawal_row :
    ∀ r ∈ occupancyLanesLiteral (0 : K) 1 0 (fun _ => 0), r = 0 := by
  rw [occupancy_lanes_zero_iff]
  simp

#print axioms occupied_row_iff
#print axioms zero_limb_residual
#print axioms empty_withdrawal_row
end AspisRefine.HonestOccupancyTrace

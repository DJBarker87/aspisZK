import R2LMaterialFirstInactiveLoop

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- Finite mask expansion in emitted row order, retaining checked array
operations and both wrapping counters for arbitrary initial counter values. -/
def expandActive (masks : Aeneas.Std.Array U16 64#usize) :
    Nat → Aeneas.Std.Array Bool 1024#usize → Usize → U32 →
    Result (Aeneas.Std.Array Bool 1024#usize)
  | 0, active, _, _ => ok active
  | n+1, active, row, amount => do
    let mask ← Aeneas.Std.Array.index_usize masks (Usize.wrapping_shr row 4#u32)
    let next ← Aeneas.Std.Array.update active row
      ((mask &&& U16.wrapping_shl 1#u16 (amount &&& 15#u32)) != 0#u16)
    expandActive masks n next (Usize.wrapping_add row 1#usize)
      (U32.wrapping_add amount 1#u32)

/-- Complete emitted body, including either checked-array failure. -/
theorem active_masks_body (platform : I1.PlatformWord64)
    (masks : Aeneas.Std.Array U16 64#usize) (active : Aeneas.Std.Array Bool 1024#usize)
    (row : Usize) (amount : U32) :
    pool_v1_active_rows_from_masks_loop.body masks active row amount =
      if row < 1024#usize then (do
        let mask ← Aeneas.Std.Array.index_usize masks (Usize.wrapping_shr row 4#u32)
        let next ← Aeneas.Std.Array.update active row
          ((mask &&& U16.wrapping_shl 1#u16 (amount &&& 15#u32)) != 0#u16)
        ok (ControlFlow.cont (next, Usize.wrapping_add row 1#usize,
          U32.wrapping_add amount 1#u32)))
      else ok (ControlFlow.done active) := by
  unfold pool_v1_active_rows_from_masks_loop.body
  rw [trace_rows platform]
  simp only [bind_tc_eq, bind_ok, lift]

#print axioms active_masks_body
end PTOP.R2L.Material
end

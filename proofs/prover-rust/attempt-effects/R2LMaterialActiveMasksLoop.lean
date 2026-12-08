import R2LMaterialActiveMasks

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- Finite expansion of the exact emitted loop. The row invariant excludes
wrap of the cursor; the separate U32 counter remains arbitrary and may wrap. -/
theorem active_masks_loop (platform : I1.PlatformWord64)
    (masks : Aeneas.Std.Array U16 64#usize) (n : Nat) :
    ∀ (active : Aeneas.Std.Array Bool 1024#usize) (row : Usize) (amount : U32),
    row.val + n = 1024 →
    pool_v1_active_rows_from_masks_loop masks active row amount =
      expandActive masks n active row amount := by
  induction n with
  | zero =>
    intro active row amount hn
    have hnot : ¬row < 1024#usize := by change ¬row.val < 1024; omega
    unfold pool_v1_active_rows_from_masks_loop
    rw [loop]
    simp only [uncurry_apply_pair]
    rw [active_masks_body platform, if_neg hnot]
    simp only [bind_tc_eq, bind_ok, expandActive]
  | succ n ih =>
    intro active row amount hn
    have hlt : row < 1024#usize := by change row.val < 1024; omega
    have hnext := advance_before_end row 1024#usize hlt
    unfold pool_v1_active_rows_from_masks_loop
    rw [loop]
    simp only [uncurry_apply_pair]
    rw [active_masks_body platform, if_pos hlt]
    simp only [expandActive, bind_tc_eq, Aeneas.Std.bind_assoc]
    apply congrArg (fun k => Aeneas.Std.bind
      (Aeneas.Std.Array.index_usize masks (Usize.wrapping_shr row 4#u32)) k)
    funext mask
    apply congrArg (fun k => Aeneas.Std.bind
      (Aeneas.Std.Array.update active row
        ((mask &&& U16.wrapping_shl 1#u16 (amount &&& 15#u32)) != 0#u16)) k)
    funext next
    simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
    exact ih next (Usize.wrapping_add row 1#usize) (U32.wrapping_add amount 1#u32)
      (by rw [hnext]; omega)

/-- Exact entry expansion: 64 words to 1024 Boolean rows in source order. -/
theorem active_masks (platform : I1.PlatformWord64)
    (masks : Aeneas.Std.Array U16 64#usize) :
    pool_v1_active_rows_from_masks masks =
      expandActive masks 1024 (Aeneas.Std.Array.repeat 1024#usize false) 0#usize 0#u32 := by
  unfold pool_v1_active_rows_from_masks
  exact active_masks_loop platform masks 1024 _ 0#usize 0#u32 (by simp)

#print axioms active_masks_loop
#print axioms active_masks
end PTOP.R2L.Material
end

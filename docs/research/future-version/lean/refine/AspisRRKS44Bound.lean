import AspisRRKS44Step

set_option autoImplicit false
namespace AspisRR.RoundKS44
open Aeneas Aeneas.Std AspisX1

theorem body_true_bound (indices : Slice U32) (ok1 : Bool) (i j : Usize)
    (h : aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body indices ok1 i =
      .ok (ControlFlow.cont (true, j))) :
    ∃ b, Slice.index_usize indices i = .ok b ∧
      b.val < (U32.wrapping_shl 1#u32 aspis_r1_cost_probe.multiproof.LEAF_BITS).val := by
  obtain ⟨hok, hi, _⟩ := body_true_predecessor indices ok1 i j h
  unfold aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body at h
  simp only [if_pos hi, hok, if_true, lift] at h
  cases ha : Slice.index_usize indices (Usize.wrapping_sub i 1#usize) with
  | vis e k => simp [ha, lift] at h
  | div => simp [ha, lift] at h
  | ret a =>
    cases hb : Slice.index_usize indices i with
    | vis e k => simp [ha, hb, lift] at h
    | div => simp [ha, hb, lift] at h
    | ret b =>
      by_cases hab : a.val < b.val
      · simp [ha, hb, hab, lift] at h
        exact ⟨b, rfl, h.1⟩
      · simp [ha, hb, hab, lift] at h

#print axioms body_true_bound
end AspisRR.RoundKS44

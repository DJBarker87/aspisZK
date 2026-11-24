import AspisRRKS43Ordering

set_option autoImplicit false
namespace AspisRR.RoundKS44
open Aeneas Aeneas.Std AspisX1

theorem body_true_predecessor (indices : Slice U32) (ok1 : Bool) (i j : Usize)
    (h : aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body indices ok1 i =
      .ok (ControlFlow.cont (true, j))) :
    ok1 = true ∧ i < Slice.len indices ∧ j = Usize.wrapping_add i 1#usize := by
  unfold aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body at h
  by_cases hi : i < Slice.len indices
  · simp only [if_pos hi] at h
    have hok : ok1 = true := by
      cases ok1 <;> simp_all [lift]
    simp only [hok, if_true, lift] at h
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
          exact ⟨hok, hi, h.2.symm⟩
        · simp [ha, hb, hab, lift] at h
  · simp [hi] at h

#print axioms body_true_predecessor
end AspisRR.RoundKS44

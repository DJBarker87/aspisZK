import AspisRRKS42Gate

set_option autoImplicit false
namespace AspisRR.RoundKS43
open Aeneas Aeneas.Std AspisX1

theorem body_true_order (indices : Slice U32) (ok1 : Bool) (i j : Usize)
    (h : aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body indices ok1 i =
      .ok (ControlFlow.cont (true, j))) :
    ∃ a b, Slice.index_usize indices (Usize.wrapping_sub i 1#usize) = .ok a ∧
      Slice.index_usize indices i = .ok b ∧ a.val < b.val := by
  unfold aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body at h
  have hi : i < Slice.len indices := by
    by_contra hn
    simp [hn] at h
  simp only [if_pos hi] at h
  have hok : ok1 = true := by
    cases ok1 <;> simp_all [lift]
  simp only [hok, if_true] at h
  simp only [lift] at h
  cases ha : Slice.index_usize indices (Usize.wrapping_sub i 1#usize) with
  | vis e k => simp [ha, lift] at h
  | div => simp [ha, lift] at h
  | ret a =>
    cases hb : Slice.index_usize indices i with
    | vis e k => simp [ha, hb, lift] at h
    | div => simp [ha, hb, lift] at h
    | ret b =>
      by_cases hab : a.val < b.val
      · exact ⟨a, b, rfl, rfl, hab⟩
      · simp [ha, hb, hab, lift] at h

#print axioms body_true_order
end AspisRR.RoundKS43

import AspisGlobalRoot57

/-! Round 59, part 2a. The shape of the global root from the success of the emitted combiner alone.

`global_root_shape57` (AspisGlobalRoot57.lean) needs the premise `CanonicalNodes12 roots`. `global_root_of_ok59` needs none: from `pool_v1_pair_forest_global_root_v1 roots = .ok g` the eight lane roots and the
three levels of node hashes satisfy `Global57`. Each `pool_v1_tree_parent` call succeeded because the combiner did; nothing about the hash is evaluated. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash59
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash57

theorem bind_ok_inv59 {α β : Type} (m : Result α) (f : α → Result β) (y : β)
    (h : Aeneas.Std.bind m f = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases hm : m <;> simp [hm] at h ⊢ <;> exact h

theorem global_root_of_ok59 (roots : Array Digest12 8#usize) (g : Digest12)
    (h : pair_forest.pool_v1_pair_forest_global_root_v1 roots = .ok g) :
    Global57 (fun i => roots.val[i.val]'(by simp)) g := by
  have r0 := read57 roots 0 (by omega)
  have r1 := read57 roots 1 (by omega)
  have r2 := read57 roots 2 (by omega)
  have r3 := read57 roots 3 (by omega)
  have r4 := read57 roots 4 (by omega)
  have r5 := read57 roots 5 (by omega)
  have r6 := read57 roots 6 (by omega)
  have r7 := read57 roots 7 (by omega)
  unfold pair_forest.pool_v1_pair_forest_global_root_v1 at h
  simp only [UScalar.ofNat] at r0 r1 r2 r3 r4 r5 r6 r7
  simp only [r0, r1, r2, r3, r4, r5, r6, r7, bind_ok] at h
  obtain ⟨a2, p2, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨a5, p5, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨a8, p8, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨a11, p11, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨m0, m1, m2, m3⟩ := make4_57 a2 a5 a8 a11
  simp only [m0, m1, m2, m3, bind_ok] at h
  obtain ⟨a14, p14, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨a17, p17, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨n0, n1⟩ := make2_57 a14 a17
  simp only [n0, n1, bind_ok] at h
  exact ⟨a2, a5, a8, a11, a14, a17, p2, p5, p8, p11, p14, p17, h⟩

#print axioms bind_ok_inv59
#print axioms global_root_of_ok59
end AspisRefine.PoolHash59
end

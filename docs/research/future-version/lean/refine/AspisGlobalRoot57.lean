import AspisPoolHashTreeParent2

/-! Round 57, part 1. The checkpoint's global root is the root of an eight-leaf tree over the eight lane roots, not a lane root.

The emitted `pair_forest.pool_v1_pair_forest_global_root_v1` (the combiner that `plan_pair_forest_checkpoint_accounts_v1` passes as `global_root` to
`plan_pool_v1_pair_forest_checkpoint_v1`) hashes lane roots pairwise with `pool_v1_tree_parent`: (0,1), (2,3), (4,5), (6,7), then the two pairs of
pairs, then the two halves. `Global57 r g` says that `g` is the result of that computation on the lane roots `r 0 .. r 7`.
`global_root_shape57` reads it off the emitted code; `global_root_exists57` shows that the combiner succeeds on canonical lane roots (every hash succeeds
by `tree_parent_success`). Nothing here says `g` equals any lane root: it is the output of three levels of the node hash over eight inputs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash57
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2

abbrev TP57 := aspis_statement.pool_v1.format.pool_v1_tree_parent

def Global57 (r : Fin 8 → Digest12) (g : Digest12) : Prop :=
  ∃ a2 a5 a8 a11 a14 a17 : Digest12,
    TP57 (r 0) (r 1) = .ok a2 ∧ TP57 (r 2) (r 3) = .ok a5 ∧ TP57 (r 4) (r 5) = .ok a8 ∧ TP57 (r 6) (r 7) = .ok a11 ∧
    TP57 a2 a5 = .ok a14 ∧ TP57 a8 a11 = .ok a17 ∧ TP57 a14 a17 = .ok g

theorem read57 (roots : Array Digest12 8#usize) (i : Nat) (bound : i < 8) :
    Array.index_usize roots (UScalar.ofNat i (by scalar_tac)) = .ok (roots.val[i]'(by simp; omega)) := by
  obtain ⟨_, he, rfl⟩ := spec_result (Array.index_usize_spec roots (UScalar.ofNat i (by scalar_tac)) (by
    simp only [Array.length, Array.length_eq]; simp; omega))
  simpa using he

theorem make4_57 (a b c d : Digest12) :
    Array.index_usize (Array.make 4#usize [a, b, c, d]) 0#usize = .ok a ∧
    Array.index_usize (Array.make 4#usize [a, b, c, d]) 1#usize = .ok b ∧
    Array.index_usize (Array.make 4#usize [a, b, c, d]) 2#usize = .ok c ∧
    Array.index_usize (Array.make 4#usize [a, b, c, d]) 3#usize = .ok d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

theorem make2_57 (a b : Digest12) :
    Array.index_usize (Array.make 2#usize [a, b]) 0#usize = .ok a ∧
    Array.index_usize (Array.make 2#usize [a, b]) 1#usize = .ok b := by
  refine ⟨?_, ?_⟩ <;> rfl

theorem global_root57 (roots : Array Digest12 8#usize) (rc : CanonicalNodes12 roots) :
    ∃ g, CanonicalWords11 g ∧ pair_forest.pool_v1_pair_forest_global_root_v1 roots = .ok g ∧
      Global57 (fun i => roots.val[i.val]'(by simp)) g := by
  have c : ∀ i (hi : i < 8), CanonicalWords11 (roots.val[i]'(by simp; omega)) :=
    fun i hi => rc _ (List.getElem_mem _)
  obtain ⟨a2, p2, c2⟩ := tree_parent_success _ _ (c 0 (by omega)) (c 1 (by omega))
  obtain ⟨a5, p5, c5⟩ := tree_parent_success _ _ (c 2 (by omega)) (c 3 (by omega))
  obtain ⟨a8, p8, c8⟩ := tree_parent_success _ _ (c 4 (by omega)) (c 5 (by omega))
  obtain ⟨a11, p11, c11⟩ := tree_parent_success _ _ (c 6 (by omega)) (c 7 (by omega))
  obtain ⟨a14, p14, c14⟩ := tree_parent_success a2 a5 c2 c5
  obtain ⟨a17, p17, c17⟩ := tree_parent_success a8 a11 c8 c11
  obtain ⟨g, pg, cg⟩ := tree_parent_success a14 a17 c14 c17
  refine ⟨g, cg, ?_, a2, a5, a8, a11, a14, a17, p2, p5, p8, p11, p14, p17, pg⟩
  obtain ⟨m0, m1, m2, m3⟩ := make4_57 a2 a5 a8 a11
  obtain ⟨n0, n1⟩ := make2_57 a14 a17
  have r0 := read57 roots 0 (by omega)
  have r1 := read57 roots 1 (by omega)
  have r2 := read57 roots 2 (by omega)
  have r3 := read57 roots 3 (by omega)
  have r4 := read57 roots 4 (by omega)
  have r5 := read57 roots 5 (by omega)
  have r6 := read57 roots 6 (by omega)
  have r7 := read57 roots 7 (by omega)
  unfold pair_forest.pool_v1_pair_forest_global_root_v1
  simp only [UScalar.ofNat] at r0 r1 r2 r3 r4 r5 r6 r7
  simp only [r0, r1, r2, r3, r4, r5, r6, r7, m0, m1, m2, m3, n0, n1, bind_ok, p2, p5, p8, p11, p14, p17, pg]

theorem global_root_shape57 (roots : Array Digest12 8#usize) (rc : CanonicalNodes12 roots) (g : Digest12)
    (h : pair_forest.pool_v1_pair_forest_global_root_v1 roots = .ok g) :
    Global57 (fun i => roots.val[i.val]'(by simp)) g := by
  obtain ⟨g', _, e, shape⟩ := global_root57 roots rc
  rw [e] at h
  have eq : g' = g := by simpa using h
  subst eq
  exact shape

#print axioms global_root57
#print axioms global_root_shape57
end AspisRefine.PoolHash57
end

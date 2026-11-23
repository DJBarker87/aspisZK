import AspisGlobalRoot57

/-! Round 57, part 3. From `Global57`, each lane root reaches the global root by three node hashes.

`LanePath57 i x g`: starting from `x` with the node on the left when the bit of `i` at that level is 0 and on the right when it is 1 (levels 0, 1, 2 from the bottom), three emitted `pool_v1_tree_parent` hashes
against some siblings give `g`. `lane_path57` proves it for every lane of the eight-leaf tree computed by `pool_v1_pair_forest_global_root_v1`.
The leaf-to-lane-root path of the deposited note is `leaf_membership56` (Climb56 to the lane's tree root); this lemma adds the three levels above the lane root. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash57
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2

def Step57 (right : Bool) (x s y : Digest12) : Prop :=
  if right then TP57 s x = .ok y else TP57 x s = .ok y

def LanePath57 (i : Nat) (x g : Digest12) : Prop :=
  ∃ s0 s1 s2 p1 p2 : Digest12,
    Step57 (i % 2 == 1) x s0 p1 ∧ Step57 (i / 2 % 2 == 1) p1 s1 p2 ∧ Step57 (i / 4 % 2 == 1) p2 s2 g

theorem lane_path57 (r : Fin 8 → Digest12) (g : Digest12) (h : Global57 r g) (i : Fin 8) :
    LanePath57 i.val (r i) g := by
  obtain ⟨a2, a5, a8, a11, a14, a17, h01, h23, h45, h67, h2, h3, h4⟩ := h
  obtain ⟨i, hi⟩ := i
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨r 1, a5, a17, a2, a14, by simpa [Step57] using h01, by simpa [Step57] using h2, by simpa [Step57] using h4⟩
  · exact ⟨r 0, a5, a17, a2, a14, by simpa [Step57] using h01, by simpa [Step57] using h2, by simpa [Step57] using h4⟩
  · exact ⟨r 3, a2, a17, a5, a14, by simpa [Step57] using h23, by simpa [Step57] using h2, by simpa [Step57] using h4⟩
  · exact ⟨r 2, a2, a17, a5, a14, by simpa [Step57] using h23, by simpa [Step57] using h2, by simpa [Step57] using h4⟩
  · exact ⟨r 5, a11, a14, a8, a17, by simpa [Step57] using h45, by simpa [Step57] using h3, by simpa [Step57] using h4⟩
  · exact ⟨r 4, a11, a14, a8, a17, by simpa [Step57] using h45, by simpa [Step57] using h3, by simpa [Step57] using h4⟩
  · exact ⟨r 7, a8, a14, a11, a17, by simpa [Step57] using h67, by simpa [Step57] using h3, by simpa [Step57] using h4⟩
  · exact ⟨r 6, a8, a14, a11, a17, by simpa [Step57] using h67, by simpa [Step57] using h3, by simpa [Step57] using h4⟩

#print axioms lane_path57
end AspisRefine.PoolHash57
end

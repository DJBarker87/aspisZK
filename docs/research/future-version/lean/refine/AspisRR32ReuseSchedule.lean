import AspisRRCampaignAccounting

/-! One Q22 opening schedule, in the ORIGINAL index space. This does not
identify a historical union of simulator openings with one schedule. The
counterexample below prevents deriving that join from a total bound of 66. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round32
open AspisRR.CampaignAccounting

/-- C1/C2 use the selected index; the folded tree uses its quarter index. -/
def treePositions (q : Fin 22 → Fin 262144) (tree : Fin 3) : Finset Nat :=
  Finset.univ.image fun i => if tree.val = 2 then (q i).val / 4 else (q i).val

def originalPositions (q : Fin 22 → Fin 262144) (tree : Fin 3) : Finset Nat :=
  if tree.val = 2 then foldedPullback (treePositions q tree) else treePositions q tree

theorem treePositions_card (q : Fin 22 → Fin 262144) (tree : Fin 3) :
    (treePositions q tree).card ≤ 22 := by
  exact Finset.card_image_le.trans (by simp)

/-- ONE count, 88, uniformly covering all three tree kinds. No factor 3 or
Q_P is inserted here, and exactly 88 distinct positions is not asserted. -/
theorem originalPositions_card (q : Fin 22 → Fin 262144) (tree : Fin 3) :
    (originalPositions q tree).card ≤ 88 := by
  unfold originalPositions
  split_ifs
  · exact (foldedPullback_card _).trans (Nat.mul_le_mul_right 4 (treePositions_card q tree))
  · exact (treePositions_card q tree).trans (by omega)

theorem folded_range (n : Nat) : foldedPullback (Finset.range n) = Finset.range (4*n) := by
  ext x
  simp only [foldedPullback, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨u,hu,r,hr,eq⟩
    omega
  · intro hx
    exact ⟨x / 4, by omega, x % 4, by omega, by omega⟩

/-- A total 66-leaf bound alone allows 264 original folded indices. Thus it
cannot discharge the per-tree Q22 schedule attachment needed for m = 88. -/
theorem total66_not_m88 :
    (Finset.range 66).card ≤ 22*3 ∧
    88 < (foldedPullback (Finset.range 66)).card := by
  rw [folded_range]
  simp

#print axioms treePositions_card
#print axioms originalPositions_card
#print axioms folded_range
#print axioms total66_not_m88
#check @originalPositions_card
end AspisRR.Round32
end

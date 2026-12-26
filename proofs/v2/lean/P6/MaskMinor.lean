import P6.Minors

noncomputable section
namespace V2.ZK.Concrete
open V2.Sound
open scoped Classical V2.Sound.Concrete

private theorem nonzero (z : G) (h : z ≠ 0) :
    ∃ i : Fin 2, coord field_tower.1.ne_zero z i ≠ 0 := by
  let b := AdjoinRoot.powerBasis field_tower.1.ne_zero
  have dim : b.dim = 2 := by
    rw [show b = AdjoinRoot.powerBasis field_tower.1.ne_zero from rfl,
      AdjoinRoot.powerBasis_dim,quadratic,Polynomial.natDegree_sub_C,Polynomial.natDegree_X_pow]
  by_contra! bad
  apply h
  apply b.basis.repr.injective
  rw [map_zero]
  ext i
  have e := bad (Fin.cast dim i)
  change (if hi : i.val < b.dim then b.basis.repr z ⟨i.val,hi⟩ else 0) = 0 at e
  rw [dif_pos i.isLt] at e
  exact e

private theorem empty (i : ℕ) : coord field_tower.1.ne_zero 0 i = 0 := by
  simp [coord]

attribute [local irreducible] column

theorem mask_minor (p : Points) (a : p.alpha ≠ 0) (b : p.beta ≠ 0) :
    64 ≤ (maskMatrix p).rank := by
  have free (i : Fin 64) : (!selected (16*i.val+14)) = true := by
    simp only [selected,Bool.not_eq_true',decide_eq_false_iff_not]; omega
  choose c hc using fun i => member spareSize
    (show 16*i.val+14 < 1024 by omega) (free i)
  let j := fun i : Fin 64 => column (fun t => !selected t) (c i)
  have eq (i : Fin 64) : j i / 16 = i.val := by unfold j; rw [hc]; omega
  have diag (i : Fin 64) : L p i (j i) ≠ 0 := by
    rw [fold_entry,eq,if_pos rfl]
    exact mul_ne_zero (pow_ne_zero _ a) (pow_ne_zero _ b)
  choose t ht using fun i => nonzero _ (diag i)
  let r := fun i : Fin 64 => (⟨92+2*i.val+(t i).val,by omega⟩ : Fin 416)
  have entry (i k : Fin 64) : maskMatrix p (r i) (c k) =
      coord field_tower.1.ne_zero (L p i (j k)) (t i) := by
    have h : 92 ≤ (r i).val := by simp only [r]; omega
    have m : ((r i).val-92)/2 = i.val := by simp only [r]; omega
    have n : (r i).val%2 = (t i).val := by simp only [r]; omega
    simp only [maskMatrix,if_neg (not_lt.mpr h),m,n,j]
  refine diagonal _ r c ?_ ?_
  · intro i; rw [entry]; exact ht i
  · intro i k ne
    rw [entry,fold_entry,eq,if_neg (fun h => ne (Fin.ext h.symm)),empty]

#print axioms mask_minor
end V2.ZK.Concrete

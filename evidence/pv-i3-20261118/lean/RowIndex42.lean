import RowEquivalence42
noncomputable section
open scoped BigOperators
namespace I3
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem rowIndex_bits42 (a : Fin 1024) : rowIndex39 (rowBits42 a) = a.val := by
  have hc : ∀ i : Fin 10, (if rowBits42 a i then 2^(9-i.val) else 0) =
      (a.val/2^(9-i.val)%2)*2^(9-i.val) := by
    intro i
    by_cases h : a.val/2^(9-i.val)%2=0
    · simp [rowBits42,h]
    · have hh : a.val/2^(9-i.val)%2=1 := by omega
      simp [rowBits42,h,hh]
  unfold rowIndex39
  rw [Finset.sum_congr rfl (fun i _ => hc i)]
  have ha := a.isLt
  norm_num [Fin.sum_univ_succ]
  omega

theorem rowIndex_inverse42 (r : Fin 10 → Bool) : rowIndex39 r = (rowEquiv42.symm r).val := by
  have he : rowBits42 (rowEquiv42.symm r) = r := rowEquiv42.apply_symm_apply r
  have h := rowIndex_bits42 (rowEquiv42.symm r)
  rw [he] at h
  exact h

#print axioms rowIndex_bits42
#print axioms rowIndex_inverse42
end I3

import I3SideFold
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- The native side fold is the sum of the side polynomial's values at 0 and 1. -/
theorem side_fold_readback (platform : I1.PlatformWord64)
    (dc : Array aspis_core.field.QM31 1024#usize) (s : Usize) (hs : s.val < 2)
    (hc : ∀ y ∈ dc.val, CanonQM31 y) (out : aspis_core.field.QM31)
    (success : host_semantic.side_fold dc s=ok out) :
    CanonQM31 out ∧ absQM31 out=(extraSidePolynomial dc s.val).eval 0+(extraSidePolynomial dc s.val).eval 1 := by
  unfold host_semantic.side_fold at success
  simp only [lift,bind_ok] at success
  have vlo : (Usize.wrapping_mul 28#usize s).val=28*s.val := by
    simpa only [show (28#usize).val=28 from rfl] using
      I2.wrap_mul_small platform 28#usize s (by simp; omega)
  have vs1 : (Usize.wrapping_add s 1#usize).val=s.val+1 := by
    simpa only [show (1#usize).val=1 from rfl] using
      I2.wrap_add_small platform s 1#usize (by simp; omega)
  have vhi : (Usize.wrapping_mul 28#usize (Usize.wrapping_add s 1#usize)).val=28*(s.val+1) := by
    have := I2.wrap_mul_small platform 28#usize (Usize.wrapping_add s 1#usize) (by
      rw [vs1]; simp; omega)
    simpa only [show (28#usize).val=28 from rfl,vs1] using this
  obtain ⟨sl,hindex,hsl⟩ := I1.bind_returns _ _ _ success
  obtain ⟨side,hindex',hside⟩ := array_slice_total dc (Usize.wrapping_mul 28#usize s)
    (Usize.wrapping_mul 28#usize (Usize.wrapping_add s 1#usize)) (by rw [vlo,vhi]; omega)
    (by simpa only [Array.length,Array.property,show (1024#usize).val=1024 from rfl] using
      (show (Usize.wrapping_mul 28#usize (Usize.wrapping_add s 1#usize)).val ≤ 1024 by rw [vhi]; omega))
  have hsl' : sl=side := Result.ok_injective (hindex.symm.trans hindex')
  subst hsl'
  obtain ⟨q0,hq0,hall⟩ := I1.bind_returns _ _ _ hsl
  have hlen : sl.length=28 := by
    change sl.val.length=28
    rw [hside,List.slice_length,dc.property,vlo,vhi]
    change min (1024-28*s.val) (28*(s.val+1)-28*s.val)=28
    omega
  have hread : ∀ i, i<28 → sl.val[i]! =dc.val[s.val*28+i]! := by
    intro i hib
    rw [hside,slice_list_read dc.val (Usize.wrapping_mul 28#usize s).val
      (Usize.wrapping_mul 28#usize (Usize.wrapping_add s 1#usize)).val i (by rw [vlo,vhi]; omega)
      (by rw [dc.property,vhi]; change 28*(s.val+1)≤1024; omega)
      (by rw [vlo,vhi]; omega),vlo]
    rw [show 28*s.val=s.val*28 by omega]
  have hcs : ∀ q ∈ sl.val, CanonQM31 q := by
    intro q hq
    rw [hside] at hq
    simp only [List.slice] at hq
    exact hc q (List.mem_of_mem_drop (List.mem_of_mem_take hq))
  have eq0 : q0=sl.val[0]! := by
    unfold Slice.index_usize at hq0
    split at hq0
    · simp at hq0
    · rename_i y he
      have hy : sl.val[(0#usize).val]! =y := List.getElem!_of_getElem? he
      have heq := Result.ok_injective hq0
      rw [←heq]
      exact hy.symm
  have cq0 : CanonQM31 q0 := I1.slice_index_preserves CanonQM31 sl 0#usize q0 hcs hq0
  obtain ⟨co,eo⟩ := add_all_loop_readback platform sl q0 out hcs cq0 (by rw [hlen]; omega) hall
  refine ⟨co,?_⟩
  rw [eo,hlen,eq0,extraSidePolynomial_eval,extraSidePolynomial_eval]
  have e0 : (∑ i ∈ Finset.range 28, absQM31 dc.val[s.val*28+i]! * (0:QM31Exact)^i)=
      absQM31 dc.val[s.val*28+0]! := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [zero_pow hb]
    · intro h0
      exact absurd (Finset.mem_range.mpr (by norm_num)) h0
  rw [e0]
  simp only [one_pow,mul_one]
  rw [hread 0 (by norm_num)]
  have hs2 : ∑ k ∈ Finset.range 28, absQM31 sl.val[k]! = ∑ k ∈ Finset.range 28, absQM31 dc.val[s.val*28+k]! := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hread k (Finset.mem_range.mp hk)]
  rw [hs2]

#print axioms side_fold_readback
end I3

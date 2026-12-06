import AspisFirstE4

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- One actual base-lane contraction into the four Wide dot states. -/
theorem first_contraction_base_step
    (dots : Array aspis_r1_cost_probe.fast_pairing.EbyKDot 4#usize)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (h : Slice (Array aspis_core.field.QM31 4#usize)) (i e : Usize)
    (hi : i.val < e.val) (he : e.val ≤ 26) (hlen : i.val < h.val.length)
    (cg : CanonE (g.val[i.val]'(by simp; omega)))
    (ch : ∀ k : Fin 4, CanonQM31 ((h.val[i.val]'hlen).val[k.val]'(by simp)))
    (hn : ∀ k : Fin 4, (dots.val[k.val]'(by simp)).count.val < 4096)
    (hb : ∀ k : Fin 4, FirstEBound (dots.val[k.val]'(by simp))) :
    ∃ next out, next.val = i.val+1 ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_base_loop.body g h ⟨i,e⟩ dots =
        Result.ok (.cont (⟨next,e⟩,out)) ∧
      ∀ k : Fin 4, FirstEUpdated (dots.val[k.val]'(by simp)) (out.val[k.val]'(by simp))
        (g.val[i.val]'(by simp; omega)) ((h.val[i.val]'hlen).val[k.val]'(by simp)) := by
  obtain ⟨out,hpush,hout⟩ := first_e4_refines dots (g.val[i.val]'(by simp; omega))
    (h.val[i.val]'hlen) cg ch hn hb
  obtain ⟨next,en,ht⟩ := usize_range_next_lt i e hi
  refine ⟨next,out,en,?_,hout⟩
  have gg : Array.index_usize g i = Result.ok (g.val[i.val]'(by simp; omega)) := by
    simp [Array.index_usize,show i.val < 29 by omega]
  have hh : Slice.index_usize h i = Result.ok (h.val[i.val]'hlen) := by
    simp [Slice.index_usize,hlen]
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_base_loop.body
  simp! only [ht,bind_ok,gg,hh,hpush,core.result.Result.Insts.CoreOpsTry.branch]

/-- Extension slots use powers 26, 27, 28. Both the exceptional source branch
and the wrapping-add branch are proved equal to 26+which without wrapping. -/
theorem first_contraction_extension_step
    (dots : Array aspis_r1_cost_probe.fast_pairing.EbyKDot 4#usize)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (extension : Array (Array aspis_core.field.QM31 4#usize) 3#usize) (i e : Usize)
    (hi : i.val < e.val) (he : e.val ≤ 3)
    (cg : CanonE (g.val[26+i.val]'(by simp; omega)))
    (ch : ∀ k : Fin 4, CanonQM31 ((extension.val[i.val]'(by simp; omega)).val[k.val]'(by simp)))
    (hn : ∀ k : Fin 4, (dots.val[k.val]'(by simp)).count.val < 4096)
    (hb : ∀ k : Fin 4, FirstEBound (dots.val[k.val]'(by simp))) :
    ∃ next out, next.val = i.val+1 ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_extension_loop.body g extension ⟨i,e⟩ dots =
        Result.ok (.cont (⟨next,e⟩,out)) ∧
      ∀ k : Fin 4, FirstEUpdated (dots.val[k.val]'(by simp)) (out.val[k.val]'(by simp))
        (g.val[26+i.val]'(by simp; omega)) ((extension.val[i.val]'(by simp; omega)).val[k.val]'(by simp)) := by
  obtain ⟨out,hpush,hout⟩ := first_e4_refines dots (g.val[26+i.val]'(by simp; omega))
    (extension.val[i.val]'(by simp; omega)) cg ch hn hb
  obtain ⟨next,en,ht⟩ := usize_range_next_lt i e hi
  have ha : (Usize.wrapping_add 26#usize i).val = 26+i.val := by
    rw [geometry_small_add,UScalar.ofNatCore_val_eq]
    change 26+i.val < 4294967296
    omega
  have gg : Array.index_usize g (Usize.wrapping_add 26#usize i) =
      Result.ok (g.val[26+i.val]'(by simp; omega)) := by
    simp [Array.index_usize,ha,show 26+i.val < 29 by omega]
  have hh : Array.index_usize extension i = Result.ok (extension.val[i.val]'(by simp; omega)) := by
    simp [Array.index_usize,show i.val < 3 by omega]
  refine ⟨next,out,en,?_,hout⟩
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_extension_loop.body
  simp! only [ht,bind_ok]
  by_cases h : i = 2#usize
  · have ei : i.val = 2 := by rw [h]; rfl
    simp! only [if_pos h,bind_ok]
    have gg2 : Array.index_usize g 28#usize = Result.ok (g.val[26+i.val]'(by simp; omega)) := by
      simp [Array.index_usize,ei]
    simp! only [gg2,hh,hpush,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  · simp! only [h,ite_false,bind_ok,gg,hh,hpush,core.result.Result.Insts.CoreOpsTry.branch]

#print axioms first_contraction_base_step
#print axioms first_contraction_extension_step
end AspisRefine

import I3ExtraSide
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem add_all_loop_readback (platform : I1.PlatformWord64) (h : Slice aspis_core.field.QM31)
    (seed out : aspis_core.field.QM31) (hc : ∀ q ∈ h.val, CanonQM31 q) (cseed : CanonQM31 seed)
    (hsmall : h.length < 65536)
    (success : host_semantic.add_all_loop h seed 0#usize=ok out) :
    CanonQM31 out ∧ absQM31 out=absQM31 seed+∑ k ∈ Finset.range h.length, absQM31 h.val[k]! := by
  have hlen : (Slice.len h).val=h.length := by simp [Slice.len]
  unfold host_semantic.add_all_loop at success
  apply I1.loop_return_invariant
    (fun s => host_semantic.add_all_loop.body h s.1 s.2)
    (fun s => s.2.val ≤ h.length ∧ CanonQM31 s.1 ∧
      absQM31 s.1=absQM31 seed+∑ k ∈ Finset.range s.2.val, absQM31 h.val[k]!)
    (fun t => CanonQM31 t ∧ absQM31 t=absQM31 seed+∑ k ∈ Finset.range h.length, absQM31 h.val[k]!)
    ?_ (seed,0#usize) ⟨by change 0 ≤ h.length; omega,cseed,by simp⟩ out success
  rintro ⟨acc,j⟩ ⟨hj,cacc,eacc⟩ flow hh
  dsimp only at hj cacc eacc
  unfold host_semantic.add_all_loop.body at hh
  simp only [lift,bind_ok] at hh
  by_cases hlt : j < Slice.len h
  · have hjv : j.val < h.length := by
      have := hlt
      change j.val < (Slice.len h).val at this
      omega
    simp only [hlt,ite_true] at hh
    obtain ⟨q,hq,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨acc1,hadd,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have cq := I1.slice_index_preserves CanonQM31 h j q hc hq
    have eqv : q=h.val[j.val]! := by
      unfold Slice.index_usize at hq
      split at hq
      · simp at hq
      · rename_i y he
        have hy : h.val[j.val]! =y := List.getElem!_of_getElem? he
        have heq := Result.ok_injective hq
        rw [←heq,hy]
    obtain ⟨z,hz,cz,ez⟩ := qm31_add_refines acc q cacc cq
    have hz' : acc1=z := Result.ok_injective (hadd.symm.trans hz)
    subst hz'
    have hnext : (Usize.wrapping_add j 1#usize).val=j.val+1 := by
      simpa only [show (1#usize).val=1 from rfl] using
        I2.wrap_add_small platform j 1#usize (by simp; omega)
    refine ⟨by change (Usize.wrapping_add j 1#usize).val ≤ h.length; rw [hnext]; omega,cz,?_⟩
    change absQM31 acc1=absQM31 seed+∑ k ∈ Finset.range (Usize.wrapping_add j 1#usize).val, absQM31 h.val[k]!
    rw [hnext,Finset.sum_range_succ,←add_assoc,←eacc,ez,eqv]
  · simp only [hlt,ite_false] at hh
    cases Result.ok_injective hh
    have hjv : j.val=h.length := by
      have : ¬ j.val < (Slice.len h).val := hlt
      omega
    exact ⟨cacc,by simpa only [hjv] using eacc⟩

#print axioms add_all_loop_readback
end I3

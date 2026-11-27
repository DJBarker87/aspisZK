import I3PackBaseReadback
import I3ArraySlice
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem pack_group_polynomial (platform : I1.PlatformWord64) (input : Array aspis_core.field.QM31 16#usize)
    (group : Usize) (hg : group.val < 4) (s : Slice aspis_core.field.QM31) (out : aspis_core.field.QM31)
    (ci : ∀ q ∈ input.val, CanonQM31 q) (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i < 16 → (p i).eval x=absQM31 input[i]!)
    (indexed : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice aspis_core.field.QM31)) input
      {start:=Usize.wrapping_mul 4#usize group,«end»:=Usize.wrapping_add (Usize.wrapping_mul 4#usize group) 4#usize}=ok s)
    (success : aspis_core.field.qm31_pack_base4 s=ok out) :
    CanonQM31 out ∧ absQM31 out=(towerPackPolynomial p (4*group.val)).eval x := by
  have estart : (Usize.wrapping_mul 4#usize group).val=4*group.val := by
    simpa only [show (4#usize).val=4 from rfl] using I2.wrap_mul_small platform 4#usize group (by simp; omega)
  have eend : (Usize.wrapping_add (Usize.wrapping_mul 4#usize group) 4#usize).val=4*group.val+4 := by
    rw [I2.wrap_add_small platform _ 4#usize (by rw [estart]; simp; omega),estart]
    rfl
  have es := array_slice_readback input _ _ s indexed
  rw [estart,eend] at es
  have hi : 4*group.val+4 ≤ input.val.length := by simp only [Array.property,show (16#usize).val=16 from rfl]; omega
  have hlen : s.val.length=4 := by
    rw [es]
    simp only [List.slice,List.length_take,List.length_drop]
    simp only [Array.property,show (16#usize).val=16 from rfl]
    omega
  have cs : ∀ q ∈ s.val, CanonQM31 q := by
    intro q hq
    rw [es] at hq
    exact ci q (List.mem_of_mem_drop (List.mem_of_mem_take hq))
  obtain ⟨co,eo⟩ := qm31_pack_four s out hlen cs success
  have er : ∀ k, k < 4 → s.val[k]! = input[4*group.val+k]! := by
    intro k hk
    rw [es]
    simpa only [Array.getElem!_Nat_eq] using slice_list_read input.val (4*group.val) (4*group.val+4) k (by omega) hi (by omega)
  refine ⟨co,?_⟩
  rw [eo,towerPackPolynomial_eval]
  simp only [towerPack4,er 0 (by decide),er 1 (by decide),er 2 (by decide),er 3 (by decide),Nat.add_zero,
    ep (4*group.val) (by omega),ep (4*group.val+1) (by omega),ep (4*group.val+2) (by omega),ep (4*group.val+3) (by omega)]

#print axioms pack_group_polynomial
end I3

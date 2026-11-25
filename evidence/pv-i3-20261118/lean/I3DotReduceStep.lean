import I3DotChunkLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem dot_reduce_step (raw sums out : Array U64 4#usize)
    (iter iter1 : core.ops.range.Range Usize) (k : Usize)
    (hk : k.val < 4) (hb : sums[k.val]!.val < 2^40)
    (hn : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter=ok (some k,iter1))
    (success : aspis_core.field.qm31_m31_dot_loop1_loop1.body raw iter sums=ok (.cont (iter1,out))) :
    (∀ j, j≠k.val → out[j]! = sums[j]!) ∧
    out[k.val]!.val < sums[k.val]!.val+P ∧
    (out[k.val]!.val : M31Exact)=(sums[k.val]!.val : M31Exact)+(raw[k.val]!.val : M31Exact) := by
  unfold aspis_core.field.qm31_m31_dot_loop1_loop1.body at success
  simp only [hn,bind_ok,lift] at success
  obtain ⟨r,hr,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m,hm,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨s,hs,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨out1,hu,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  have er := I2.index_read raw k r hr
  have es := I2.index_read sums k s hs
  obtain ⟨actual,ha,ca,ea⟩ := m31_reduce_u64_refines r
  cases Result.ok_injective (ha.symm.trans hm)
  have cm : m.val < P := ca
  have ew := wide_word m
  change (UScalar.cast .U64 m).val=m.val at ew
  have eu : (U64.wrapping_add s (UScalar.cast .U64 m)).val=s.val+m.val := by
    rw [u64_wrap_add_small _ _ (by rw [ew,es]; unfold P at cm; omega),ew]
  have eo := I2.update_read_written sums out k _ (by simpa only [Array.length,Array.property,show (4#usize).val=4 from rfl] using hk) hu
  refine ⟨fun j hj => I2.update_read_frame sums out k _ j (Ne.symm hj) hu,?_,?_⟩
  · rw [eo,eu,es]
    omega
  · rw [eo,eu,Nat.cast_add,es]
    change _+absM31 m=_+_
    rw [ea,er]

#print axioms dot_reduce_step
end I3

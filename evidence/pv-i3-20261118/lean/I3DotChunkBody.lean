import I3DotReduceLoop
import I3DotStepBy
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem dot_slice_len_seven {T : Type} (s : Slice T) (hs : s.val.length=7) :
    Slice.len s=7#usize := by
  apply UScalar.eq_of_val_eq
  simp [Slice.len,hs]

theorem dot_min_zero (platform : I1.PlatformWord64) :
    core.cmp.min core.cmp.OrdUsize (Usize.wrapping_add 0#usize 4#usize) 7#usize=ok 4#usize := by
  have e : Usize.wrapping_add 0#usize 4#usize=4#usize := by
    apply UScalar.eq_of_val_eq
    simpa using I2.wrap_add_small platform 0#usize 4#usize (by simp)
  rw [e]
  simp [core.cmp.min,core.cmp.impls.OrdUsize.min]

theorem dot_min_four (platform : I1.PlatformWord64) :
    core.cmp.min core.cmp.OrdUsize (Usize.wrapping_add 4#usize 4#usize) 7#usize=ok 7#usize := by
  have e : Usize.wrapping_add 4#usize 4#usize=8#usize := by
    apply UScalar.eq_of_val_eq
    simpa using I2.wrap_add_small platform 4#usize 4#usize (by simp)
  rw [e]
  simp [core.cmp.min,core.cmp.impls.OrdUsize.min]

theorem dot_chunk_body (weights : Slice aspis_core.field.QM31) (values : Slice U32)
    (iter iter1 : core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize))
    (start stop : Usize) (sums out : Array U64 4#usize) (B : Nat)
    (cw : ∀ q ∈ weights.val, CanonQM31 q) (cv : ∀ m ∈ values.val, CanonM31 m)
    (hs : start.val ≤ stop.val) (he : stop.val ≤ 7) (hc : stop.val-start.val ≤ 4)
    (hw : stop.val ≤ weights.val.length) (hv : stop.val ≤ values.val.length)
    (hB : B ≤ 2^39) (hb : ∀ l : Fin 4, sums[l.val]!.val < B)
    (hn : core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter=ok (some start,iter1))
    (hmin : core.cmp.min core.cmp.OrdUsize (Usize.wrapping_add start 4#usize) (Slice.len weights)=ok stop)
    (success : aspis_core.field.qm31_m31_dot_loop1.body weights values iter sums=ok (.cont (iter1,out))) :
    (∀ l : Fin 4, out[l.val]!.val < B+P) ∧ ∀ l : Fin 4,
      (out[l.val]!.val : M31Exact)=(sums[l.val]!.val : M31Exact)+
        (dotChunkSum weights values start.val (stop.val-start.val) l.val : M31Exact) := by
  unfold aspis_core.field.qm31_m31_dot_loop1.body at success
  simp only [hn,bind_ok,lift] at success
  obtain ⟨actualStop,hstop,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective (hmin.symm.trans hstop)
  obtain ⟨raw,hr,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨out1,ho,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  have er := dot_chunk_loop weights values {start,«end»:=stop} raw cw cv hs he hc hw hv hr
  obtain ⟨bound,read⟩ := dot_reduce_loop raw sums out B hB hb ho
  exact ⟨bound,fun l => by rw [read l,er l]⟩

#print axioms dot_slice_len_seven
#print axioms dot_min_zero
#print axioms dot_min_four
#print axioms dot_chunk_body
end I3

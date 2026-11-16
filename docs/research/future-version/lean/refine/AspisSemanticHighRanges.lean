import AspisSemanticHighSum
import TrustedStd_rangeClone
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Actual one-range slice runner, retaining the source's range order. -/
theorem sum_high_one_refines (contract : AspisContracts.TrustedStd.rangeClone) (s : Selectors) (a b : Usize) (he : b.val≤64)
    (hc : ∀ j, CanonQM31 (arrayAt s.high j)) :
    ∃ out, sum_high s (Array.to_slice (Array.make 1#usize
        [({start:=a,«end»:=b} : core.ops.range.Range Usize)])) = .ok out ∧
      CanonQM31 out ∧ absQM31 out=highSum s a.val (b.val-a.val) := by
  obtain ⟨out,ho,co,eo⟩ := sum_high_range_refines s aspis_core.field.QM31.ZERO a b he qm31_zero_canon hc
  let ranges := Array.to_slice (Array.make 1#usize
    [({start:=a,«end»:=b} : core.ops.range.Range Usize)])
  have done : sum_high_loop0 ⟨ranges,1⟩ s out = .ok out := by
    unfold sum_high_loop0
    rw [loop.eq_1]
    simp [uncurry,sum_high_loop0.body,core.slice.iter.IteratorSliceIter.next,
      ranges,Array.to_slice,Slice.from_val,Array.make,Array.from_val,Slice.len,Slice.length]
  refine ⟨out,?_,co,by simpa only [absQM31_zero,zero_add] using eo⟩
  simp only [sum_high,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  change sum_high_loop0 ⟨ranges,0⟩ s aspis_core.field.QM31.ZERO = _
  unfold sum_high_loop0
  rw [loop.eq_1]
  have clone := contract ({start:=a,«end»:=b} : core.ops.range.Range Usize)
  have body : sum_high_loop0.body ⟨ranges,0⟩ s aspis_core.field.QM31.ZERO =
      .ok (.cont (⟨ranges,1⟩,s,out)) := by
    simp [sum_high_loop0.body,core.slice.iter.IteratorSliceIter.next,
      ranges,Array.to_slice,Slice.from_val,Array.make,Array.from_val,Slice.len,Slice.length,
      clone,ho]
  simp only [uncurry,body,bind_ok]
  exact done

/-- Actual two-range slice runner, with a single carried accumulator. -/
theorem sum_high_pair_refines (contract : AspisContracts.TrustedStd.rangeClone)
    (s : Selectors) (a b c d : Usize) (hb : b.val≤64) (hd : d.val≤64)
    (hc : ∀ j, CanonQM31 (arrayAt s.high j)) :
    ∃ out, sum_high s (Array.to_slice (Array.make 2#usize
        [({start:=a,«end»:=b} : core.ops.range.Range Usize),{start:=c,«end»:=d}])) = .ok out ∧
      CanonQM31 out ∧ absQM31 out=highSum s a.val (b.val-a.val)+highSum s c.val (d.val-c.val) := by
  obtain ⟨v,hv,cv,ev⟩ := sum_high_range_refines s aspis_core.field.QM31.ZERO a b hb qm31_zero_canon hc
  obtain ⟨out,ho,co,eo⟩ := sum_high_range_refines s v c d hd cv hc
  let ranges := Array.to_slice (Array.make 2#usize
    [({start:=a,«end»:=b} : core.ops.range.Range Usize),{start:=c,«end»:=d}])
  have clone0 := contract ({start:=a,«end»:=b} : core.ops.range.Range Usize)
  have clone1 := contract ({start:=c,«end»:=d} : core.ops.range.Range Usize)
  have done : sum_high_loop0 ⟨ranges,2⟩ s out = .ok out := by
    unfold sum_high_loop0
    rw [loop.eq_1]
    simp [uncurry,sum_high_loop0.body,core.slice.iter.IteratorSliceIter.next,
      ranges,Array.to_slice,Slice.from_val,Array.make,Array.from_val,Slice.len]
  have tail : sum_high_loop0 ⟨ranges,1⟩ s v = .ok out := by
    have body : sum_high_loop0.body ⟨ranges,1⟩ s v = .ok (.cont (⟨ranges,2⟩,s,out)) := by
      simp [sum_high_loop0.body,core.slice.iter.IteratorSliceIter.next,
        ranges,Array.to_slice,Slice.from_val,Array.make,Array.from_val,Slice.len,clone1,ho]
    unfold sum_high_loop0
    rw [loop.eq_1]
    simp only [uncurry,body,bind_ok]
    exact done
  refine ⟨out,?_,co,by rw [eo,ev,absQM31_zero,zero_add]⟩
  simp only [sum_high,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  change sum_high_loop0 ⟨ranges,0⟩ s aspis_core.field.QM31.ZERO = _
  have body : sum_high_loop0.body ⟨ranges,0⟩ s aspis_core.field.QM31.ZERO =
      .ok (.cont (⟨ranges,1⟩,s,v)) := by
    simp [sum_high_loop0.body,core.slice.iter.IteratorSliceIter.next,
      ranges,Array.to_slice,Slice.from_val,Array.make,Array.from_val,Slice.len,clone0,hv]
  unfold sum_high_loop0
  rw [loop.eq_1]
  simp only [uncurry,body,bind_ok]
  exact tail

#print axioms sum_high_one_refines
#print axioms sum_high_pair_refines
end AspisRefine.Semantic

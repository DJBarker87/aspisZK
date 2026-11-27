import AspisGeometryRangeCases

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- Empty ranges succeed, even if queries outside the range are invalid. -/
theorem geometry_for_range_empty (q : Array U32 22#usize) (s : Usize)
    (hs : s.val ≤ 22) :
    aspis_r1_cost_probe.verifier.QueryGeometry.for_range q s s =
      Result.ok (core.result.Result.Ok
        { start := s, inverses := alloc.vec.Vec.new _, line_z := alloc.vec.Vec.new _ }) := by
  have hg : ¬s > s := by change ¬s.val < s.val; omega
  have he : ¬s > Slice.len (Array.to_slice q) := by
    change ¬(Slice.len (Array.to_slice q)).val < s.val
    simpa using (show ¬22 < s.val by omega)
  unfold aspis_r1_cost_probe.verifier.QueryGeometry.for_range
  simp only [hg, ite_false, bind_lift, he, bind_ok]
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index]
  have hb : s ≤ s ∧ s.val ≤ (Array.to_slice q).length := by
    constructor
    · change s.val ≤ s.val; omega
    · simpa using hs
  simp [hb, hs,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  unfold aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop
  rw [loop]
  simp [aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop.body,
    core.slice.iter.IteratorSliceIter.next, alloc.vec.Vec.with_capacity,
    alloc.vec.Vec.is_empty, alloc.vec.Vec.new, List.slice]

#print axioms geometry_for_range_empty
end AspisRefine

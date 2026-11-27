import AspisPoolHashShape4

set_option autoImplicit false
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.Payment.Codecs AspisRefine.Pool

theorem frontier_next4 (a : Frontier12) (i : Usize) (hi : i.val < 20) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter Digest12) (frontierIter a i) =
      .ok (some (i,frontierAt a ⟨i.val,hi⟩),frontierIter a (Usize.wrapping_add i 1#usize)) := by
  have hn := (frontier_indices i hi).2.2.2
  have hl : a.val.length = 20 := by simp
  have hs : (i + 1#usize : Result Usize) = .ok (Usize.wrapping_add i 1#usize) :=
    AspisRefine.Parser.usize_add_result _ _ _ (by rw [hn]; scalar_tac)
  simp [frontierIter,frontierAt,core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next,core.iter.traits.iterator.IteratorSliceIter,
    hs,hn,hl,hi,Array.to_slice,Slice.len,Slice.length]
  <;> rfl

theorem frontier_done4 (a : Frontier12) (i : Usize) (hi : 20 ≤ i.val) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter Digest12) (frontierIter a i) =
      .ok (none,frontierIter a i) := by
  have hl : a.val.length = 20 := by simp
  have large : ¬i.val < 20 := by omega
  simp [frontierIter,core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next,core.iter.traits.iterator.IteratorSliceIter,
    hl,large,Array.to_slice,Slice.len,Slice.length]

#print axioms frontier_next4
#print axioms frontier_done4
end AspisRefine.PoolHash4

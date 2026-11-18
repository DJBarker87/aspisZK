import AspisPoolHashReconstruct3
import AspisPoolHashRequestFinding2
import AspisDepositPageFrontier13

/-! Symbolic byte projections for the page image. The unused suffix remains
one replicate term. No page validator or digest is evaluated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.PoolHash2

abbrev page3 (lane first second : Array U8 32#usize) : Slice U8 :=
  Array.to_slice (PageImage13 lane first second)

abbrev zeroBytes3 (n : Usize) : Array U8 n := Array.repeat n (0#u8)

 theorem page_parts3 (lane first second : Array U8 32#usize) :
    rangeSlice2 (page3 lane first second) 8#usize 40#usize = .ok (Array.to_slice lane) ∧
    rangeSlice2 (page3 lane first second) 40#usize 48#usize = .ok (Array.to_slice (zeroBytes3 8#usize)) ∧
    rangeSlice2 (page3 lane first second) 48#usize 56#usize = .ok (Array.to_slice (zeroBytes3 8#usize)) ∧
    rangeSlice2 (page3 lane first second) 56#usize 58#usize =
      .ok (Array.to_slice (core.num.U16.to_le_bytes (2#u16))) ∧
    rangeSlice2 (page3 lane first second) 58#usize 64#usize = .ok (Array.to_slice (zeroBytes3 6#usize)) ∧
    rangeSlice2 (page3 lane first second) 64#usize 96#usize = .ok (Array.to_slice first) ∧
    rangeSlice2 (page3 lane first second) 96#usize 128#usize = .ok (Array.to_slice second) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (page3 lane first second) {«end» := 4#usize} =
      .ok (Array.to_slice aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_MAGIC) ∧
    Slice.index_usize (page3 lane first second) 4#usize = .ok (1#u8) ∧
    Slice.index_usize (page3 lane first second) 5#usize = .ok (8#u8) ∧
    Slice.index_usize (page3 lane first second) 6#usize = .ok (1#u8) ∧
    Slice.index_usize (page3 lane first second) 7#usize = .ok (0#u8) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      (page3 lane first second) {start := 128#usize} =
      .ok (Array.to_slice (zeroBytes3 8128#usize)) := by
  have ll := lane.length_eq
  have fl := first.length_eq
  have sl := second.length_eq
  repeat' apply And.intro
  all_goals simp [-List.reduceReplicate,rangeSlice2,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice,core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    page3,PageImage13,List.slice,Array.to_slice,Array.repeat,Slice.eq_iff,
    List.take_append,List.drop_append,ll,fl,sl,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_MAGIC,Slice.index_usize]
  simp [core.num.U16.to_le_bytes,BitVec.toLEBytes]
  decide

#print axioms page_parts3
end AspisRefine.PoolHash3
end

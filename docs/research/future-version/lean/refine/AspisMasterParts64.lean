import AspisMasterImage64

/-! Header slices of the symbolic master image. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix64
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix12 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash4
open aspis_statement.pool_v1.pair_forest_accounts

theorem master_parts64 (format : Array U8 32#usize) (identity : Array U8 144#usize)
    (policy : Array U8 104#usize) (bump : U8) (nx : U64) (has : Bool) (last : Array U64 8#usize) :
    let image := masterImage64 (masterHead64 format identity policy bump nx has)
      (master_head_length64 _ _ _ _ _ _) last
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (Array.to_slice image) {«end» := 4#usize} =
      .ok (Array.to_slice POOL_V1_PAIR_FOREST_MASTER_MAGIC) ∧
    Slice.index_usize (Array.to_slice image) (4#usize) = .ok (2#u8) ∧
    Slice.index_usize (Array.to_slice image) (5#usize) = .ok (8#u8) ∧
    Slice.index_usize (Array.to_slice image) (6#usize) = .ok (1#u8) ∧
    Slice.index_usize (Array.to_slice image) (7#usize) = .ok bump ∧
    rangeSlice2 (Array.to_slice image) (50#usize) (64#usize) =
      .ok (Array.to_slice (zeroBytes3 (14#usize))) ∧
    rangeSlice2 (Array.to_slice image) (312#usize) (320#usize) =
      .ok (Array.to_slice (zeroBytes3 (8#usize))) ∧
    rangeSlice2 (Array.to_slice image) (8#usize) (40#usize) = .ok (Array.to_slice format) ∧
    Slice.index_usize (Array.to_slice image) (49#usize) =
      .ok (core.convert.num.FromU8Bool.from has) ∧
    rangeSlice2 (Array.to_slice image) (64#usize) (208#usize) = .ok (Array.to_slice identity) ∧
    rangeSlice2 (Array.to_slice image) (208#usize) (312#usize) = .ok (Array.to_slice policy) ∧
    rangeSlice2 (Array.to_slice image) (40#usize) (48#usize) =
      .ok (Array.to_slice (core.num.U64.to_le_bytes nx)) ∧
    Slice.index_usize (Array.to_slice image) (48#usize) = .ok (255#u8) := by
  dsimp only
  repeat' apply And.intro
  all_goals simp [-List.reduceReplicate,rangeSlice2,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    masterImage64,masterPartial64,masterHead64,List.slice,Array.to_slice,Array.repeat,Slice.eq_iff,
    List.take_append,List.drop_append,POOL_V1_PAIR_FOREST_MASTER_MAGIC,Slice.index_usize,
    sequence_bytes_length4, List.getElem?_append]

#print axioms master_parts64
end AspisRefine.BorrowFix64
end

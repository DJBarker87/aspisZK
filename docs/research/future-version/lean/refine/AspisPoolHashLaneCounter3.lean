import AspisPoolHashLaneDecode3

/-! Counter bytes are read from the named tree-header projection. The
frontier image remains abstract. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12 AspisRefine.PoolHash2
attribute [local irreducible] treeImage3

 theorem counter_split3 (bytes : Array U8 768#usize)
    (counter : (bytes.val.drop 88).take 8 = 1#u8 :: List.replicate 7 (0#u8)) :
    ∃ (header : Array U8 88#usize) (tail : Array U8 672#usize),
      Array.to_slice bytes = AspisRefine.BorrowFix10.LaneCounter10 header tail := by
  let header : Array U8 88#usize := Array.make 88#usize (bytes.val.take 88) (by simp)
  let tail : Array U8 672#usize := Array.make 672#usize (bytes.val.drop 96) (by simp)
  refine ⟨header,tail,?_⟩
  apply Slice.ext
  simp only [AspisRefine.BorrowFix10.LaneCounter10,Array.to_slice,Slice.from_val,header,tail,Array.make_val]
  conv_lhs => rw [←List.take_append_drop 88 bytes.val]
  conv_lhs => arg 2; rw [←List.take_append_drop 8 (bytes.val.drop 88)]
  simp only [counter,List.drop_drop,List.append_assoc]

 theorem lane_counter_image3 (master : Array U8 32#usize) (laneId bump : U8) (tree : Tree12)
    (index : tree.next_leaf_index = 1#u64) :
    ∃ (header : Array U8 88#usize) (tail : Array U8 672#usize),
      Array.to_slice (laneBytes3 master laneId bump tree) = AspisRefine.BorrowFix10.LaneCounter10 header tail := by
  obtain ⟨_,_,_,_,_,word,_⟩ := tree_parts3 tree
  have raw : ((treeImage3 tree).val.drop 8).take 8 = (core.num.U64.to_le_bytes tree.next_leaf_index).val := by
    simpa only [rangeSlice2,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
      Array.to_slice,Slice.length,Slice.from_val,UScalar.le_equiv,UScalar.ofNatCore_val_eq,
      Array.length_eq,show (8:Nat) ≤ 16 from by decide,show (16:Nat) ≤ 688 from by decide,
      and_self,ite_true,List.slice,Result.ok.injEq,Slice.eq_iff] using word
  apply counter_split3
  have one : (core.num.U64.to_le_bytes (1#u64)).val = 1#u8 :: List.replicate 7 (0#u8) := by
    simp [core.num.U64.to_le_bytes,U64.to_le_bytes,UScalar.to_le_bytes]
  simp [-List.reduceReplicate,laneBytes3,List.drop_append,List.take_append,raw,index,one]

#print axioms counter_split3
#print axioms lane_counter_image3
end AspisRefine.PoolHash3
end

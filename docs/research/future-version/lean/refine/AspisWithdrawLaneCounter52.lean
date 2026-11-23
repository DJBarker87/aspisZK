import AspisPoolHashLaneCounter3
import AspisDepositImages10
import AspisSharedLaneConflict46

/-! Round 52, part 1c. The lane account image with counter 2. `LaneCounter52` / `lane_counter52` / `lane_counter_image52` are
`LaneCounter10` / `lane_counter10` (AspisDepositImages10.lean:62, 69) / `lane_counter_image3` (AspisPoolHashLaneCounter3.lean:25) for the
little-endian counter word 2 at bytes [88,96) of the lane account (the tree image written by the deposit's append at index 1). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix52
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.BorrowFix46
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix2 AspisRefine.Payment AspisRefine.Pool.VaultCons
attribute [local irreducible] treeImage3

def LaneCounter52 (header : Array U8 88#usize) (tail : Array U8 672#usize) : Slice U8 :=
  Slice.from (header.val ++ (2#u8 :: List.replicate 7 (0#u8)) ++ tail.val) (by
    have h := header.length_eq
    have t := tail.length_eq
    simp only [List.length_append,List.length_cons,List.length_replicate] at *
    scalar_tac)

theorem lane_counter52 (header : Array U8 88#usize) (tail : Array U8 672#usize) :
    (LaneCounter52 header tail).val.length = 768 ∧
    littleEndian1 (((LaneCounter52 header tail).val.drop 88).take 8) = 2 := by
  constructor
  · simp [LaneCounter52,header.length_eq,tail.length_eq]
  · have bytes : (((LaneCounter52 header tail).val.drop 88).take 8) =
        2#u8 :: List.replicate 7 (0#u8) := by
      simp [LaneCounter52,header.length_eq,List.drop_append,List.take_append]
    rw [bytes]
    simp [littleEndian1,le_zero46,little_endian_zero2]

theorem counter_split52 (bytes : Array U8 768#usize)
    (counter : (bytes.val.drop 88).take 8 = 2#u8 :: List.replicate 7 (0#u8)) :
    ∃ (header : Array U8 88#usize) (tail : Array U8 672#usize),
      Array.to_slice bytes = LaneCounter52 header tail := by
  let header : Array U8 88#usize := Array.make 88#usize (bytes.val.take 88) (by simp)
  let tail : Array U8 672#usize := Array.make 672#usize (bytes.val.drop 96) (by simp)
  refine ⟨header,tail,?_⟩
  apply Slice.ext
  simp only [LaneCounter52,Array.to_slice,Slice.from_val,header,tail,Array.make_val]
  conv_lhs => rw [←List.take_append_drop 88 bytes.val]
  conv_lhs => arg 2; rw [←List.take_append_drop 8 (bytes.val.drop 88)]
  simp only [counter,List.drop_drop,List.append_assoc]

theorem lane_counter_image52 (master : Array U8 32#usize) (laneId bump : U8) (tree : Tree12)
    (index : tree.next_leaf_index = 2#u64) :
    ∃ (header : Array U8 88#usize) (tail : Array U8 672#usize),
      Array.to_slice (laneBytes3 master laneId bump tree) = LaneCounter52 header tail := by
  obtain ⟨_,_,_,_,_,word,_⟩ := tree_parts3 tree
  have raw : ((treeImage3 tree).val.drop 8).take 8 = (core.num.U64.to_le_bytes tree.next_leaf_index).val := by
    simpa only [rangeSlice2,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
      Array.to_slice,Slice.length,Slice.from_val,UScalar.le_equiv,UScalar.ofNatCore_val_eq,
      Array.length_eq,show (8:Nat) ≤ 16 from by decide,show (16:Nat) ≤ 688 from by decide,
      and_self,ite_true,List.slice,Result.ok.injEq,Slice.eq_iff] using word
  apply counter_split52
  have two : (core.num.U64.to_le_bytes (2#u64)).val = 2#u8 :: List.replicate 7 (0#u8) := by
    simp [core.num.U64.to_le_bytes,BitVec.toLEBytes]
    decide
  simp [-List.reduceReplicate,laneBytes3,List.drop_append,List.take_append,raw,index,two]

#print axioms lane_counter52
#print axioms counter_split52
#print axioms lane_counter_image52
end AspisRefine.BorrowFix52
end

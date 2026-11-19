import AspisPoolHashMasterEncode3
import AspisPoolPaymentInverse

/-! Reading the zero checkpoint suffix uses one bounded read step and
induction. The eight-cell decoder is never evaluated as a concrete loop. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12 AspisRefine.PoolHash2 AspisRefine.Pool
open aspis_statement.pool_v1.pair_forest_accounts

 theorem master_sequence_range3 (format : Array U8 32#usize) (identity : Array U8 144#usize)
    (policy : Array U8 104#usize) (bump : U8) (i : Nat) (hi : i < 8)
    (start stop : Usize) (hs : start.val = 320+8*i) (he : stop.val = 328+8*i) :
    rangeSlice2 (Array.to_slice (masterBytes3 format identity policy bump)) start stop =
      .ok (Array.to_slice (zeroBytes3 (8#usize))) := by
  obtain ⟨head,width,shape⟩ := master_suffix3 format identity policy bump
  have le : 320+8*i ≤ 328+8*i := by omega
  have stopBound : 328+8*i ≤ 384 := by omega
  have dif : 328+8*i-(320+8*i) = 8 := by omega
  have rem : 8 ≤ 64-8*i := by omega
  have dropHead : head.drop (320+8*i) = [] := List.drop_eq_nil_of_le (by omega)
  simp [-List.reduceReplicate,rangeSlice2,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,Array.to_slice,
    List.slice,Array.repeat,Slice.eq_iff,List.drop_append,
    shape,width,hs,he,le,stopBound,dif,rem,dropHead]

 theorem zero_sequence_update3 (i : Usize) (hi : i.val < 8) :
    Array.update (Array.repeat (8#usize) (0#u64)) i (0#u64) =
      .ok (Array.repeat (8#usize) (0#u64)) := by
  simp [-List.reduceReplicate,Array.update,Array.set_val_eq,Array.repeat,Array.eq_iff,hi]

 theorem u64_zero_decode3 : core.num.U64.from_le_bytes (zeroBytes3 (8#usize)) = 0#u64 := by
  rw [← u64_zero_bytes3,u64_bytes_roundtrip]

 theorem master_sequence_body3 (format : Array U8 32#usize) (identity : Array U8 144#usize)
    (policy : Array U8 104#usize) (bump : U8) (i : Usize) (hi : i.val < 8) :
    lane_sequences_at_loop.body (Array.to_slice (masterBytes3 format identity policy bump)) (320#usize)
      (Array.repeat (8#usize) (0#u64)) i =
      .ok (.cont (Array.repeat (8#usize) (0#u64),Usize.wrapping_add i (1#usize))) := by
  obtain ⟨mul,start,stop,next⟩ := master_indices3 i hi
  have read := master_sequence_range3 format identity policy bump i.val hi _ _ start stop
  have hlt : i < 8#usize := by scalar_tac
  unfold lane_sequences_at_loop.body POOL_V1_PAIR_FOREST_LANE_COUNT
  simp only [hlt,ite_true,lift,bind_ok,read,AspisRefine.BorrowFix10.copy_array_slice10,
    core.result.Result.unwrap,u64_zero_decode3,zero_sequence_update3 i hi]

 theorem master_sequence_loop3 (format : Array U8 32#usize) (identity : Array U8 144#usize)
    (policy : Array U8 104#usize) (bump : U8) (i : Usize) (hi : i.val ≤ 8) :
    lane_sequences_at_loop (Array.to_slice (masterBytes3 format identity policy bump)) (320#usize)
      (Array.repeat (8#usize) (0#u64)) i = .ok (Array.repeat (8#usize) (0#u64)) := by
  by_cases small : i.val < 8
  · have next := (master_indices3 i small).2.2.2
    unfold lane_sequences_at_loop
    rw [loop.eq_1]
    dsimp only
    rw [master_sequence_body3 format identity policy bump i small,bind_ok]
    dsimp only
    change lane_sequences_at_loop (Array.to_slice (masterBytes3 format identity policy bump)) (320#usize)
      (Array.repeat (8#usize) (0#u64)) (Usize.wrapping_add i (1#usize)) = _
    apply master_sequence_loop3 format identity policy bump _ (by omega)
  · unfold lane_sequences_at_loop
    rw [loop.eq_1]
    dsimp only
    have hlt : ¬ i < 8#usize := by scalar_tac
    simp only [lane_sequences_at_loop.body,POOL_V1_PAIR_FOREST_LANE_COUNT,hlt,ite_false,bind_ok]
termination_by 8-i.val
decreasing_by
  have next := (master_indices3 i small).2.2.2
  omega

 theorem master_sequences3 (format : Array U8 32#usize) (identity : Array U8 144#usize)
    (policy : Array U8 104#usize) (bump : U8) :
    lane_sequences_at (Array.to_slice (masterBytes3 format identity policy bump)) (320#usize) =
      .ok (Array.repeat (8#usize) (0#u64)) :=
  master_sequence_loop3 format identity policy bump (0#usize) (by scalar_tac)

#print axioms master_sequence_range3
#print axioms zero_sequence_update3
#print axioms u64_zero_decode3
#print axioms master_sequence_body3
#print axioms master_sequence_loop3
#print axioms master_sequences3
end AspisRefine.PoolHash3
end

import AspisPoolHashMasterConstants3

/-! One bounded checkpoint-sequence write, with exact no-wrap facts. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12 AspisRefine.Pool
open aspis_statement.pool_v1.pair_forest_accounts

 def masterIter3 (i : Usize) : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U64) :=
  ⟨⟨Array.to_slice (Array.repeat (8#usize) (0#u64)),i.val⟩,i⟩

 def masterPut3 (bytes : Array U8 384#usize) (i : Nat) : Array U8 384#usize :=
  Array.from (bytes.val.setSlice! (320+8*i) (zeroBytes3 (8#usize)).val) (by simp)

 theorem master_indices3 (i : Usize) (hi : i.val < 8) :
    (Usize.wrapping_mul (8#usize) i).val = 8*i.val ∧
    (Usize.wrapping_add (320#usize) (Usize.wrapping_mul (8#usize) i)).val = 320+8*i.val ∧
    (Usize.wrapping_add (Usize.wrapping_add (320#usize) (Usize.wrapping_mul (8#usize) i)) (8#usize)).val =
      328+8*i.val ∧
    (Usize.wrapping_add i (1#usize)).val = i.val+1 := by
  have size : 384 < Usize.size := by simpa using (384#usize).hSize
  have sizeEq : UScalar.size .Usize = Usize.size := by simp [UScalar.size,Usize.size]
  have mul : (Usize.wrapping_mul (8#usize) i).val = 8*i.val := by
    rw [Usize.wrapping_mul_val_eq,sizeEq]
    simp only [UScalar.ofNatCore_val_eq]
    change (8*i.val)%Usize.size = 8*i.val
    exact Nat.mod_eq_of_lt (by omega)
  have start : (Usize.wrapping_add (320#usize) (Usize.wrapping_mul (8#usize) i)).val = 320+8*i.val := by
    rw [Usize.wrapping_add_val_eq,mul,sizeEq]
    simp only [UScalar.ofNatCore_val_eq]
    change (320+8*i.val)%Usize.size = 320+8*i.val
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨mul,start,?_,index_next3 i (8#usize) (by scalar_tac)⟩
  rw [Usize.wrapping_add_val_eq,start,sizeEq]
  simp only [UScalar.ofNatCore_val_eq]
  change (320+8*i.val+8)%Usize.size = 328+8*i.val
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

 theorem master_encode_step3 (bytes : Array U8 384#usize) (i : Usize) (hi : i.val < 8) :
    encode_pool_v1_pair_forest_master_v1_loop.body (masterIter3 i) bytes =
      .ok (.cont (masterIter3 (Usize.wrapping_add i (1#usize)),masterPut3 bytes i.val)) := by
  obtain ⟨mul,start,stop,next⟩ := master_indices3 i hi
  have add : (i+1#usize : Result Usize) = .ok (Usize.wrapping_add i (1#usize)) :=
    AspisRefine.Parser.usize_add_result _ _ _ (by simpa using next.symm)
  have size : 384 < Usize.size := by simpa using (384#usize).hSize
  have mmod : (8*i.val)%Usize.size = 8*i.val := Nat.mod_eq_of_lt (by omega)
  have smod : (320+8*i.val)%Usize.size = 320+8*i.val := Nat.mod_eq_of_lt (by omega)
  have emod : (320+8*i.val+8)%Usize.size = 320+8*i.val+8 := Nat.mod_eq_of_lt (by omega)
  have span : 320+8*i.val+8 ≤ 384 := by omega
  have rem : 8 ≤ 384-(320+8*i.val) := by omega
  simp [-List.reduceReplicate,encode_pool_v1_pair_forest_master_v1_loop.body,masterIter3,
    core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,
    core.iter.traits.iterator.IteratorSliceIter,add,next,mul,start,stop,hi,span,rem,mmod,smod,emod,
    bind_ok,lift,Array.to_slice,Array.repeat,Slice.len,Slice.length,u64_zero_bytes3,
    MASTER_LAST_SEQUENCES_OFFSET,
    core.array.Array.index_mut,core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut,core.slice.Slice.copy_from_slice,
    Array.from_slice,List.slice,masterPut3,Nat.min_eq_left span,Nat.min_eq_left rem]
  all_goals rfl

 theorem master_put_preserves3 (bytes : Array U8 384#usize) (head : List U8)
    (shape : bytes.val = head ++ List.replicate 64 (0#u8)) (width : head.length = 320)
    (i : Nat) (hi : i < 8) : masterPut3 bytes i = bytes := by
  apply Aeneas.Std.Array.ext
  simp only [masterPut3,Array.from_val,shape,Array.repeat,UScalar.ofNatCore_val_eq]
  have bound : 8*i+8 ≤ 64 := by omega
  simpa only [width] using zero_overwrite3 head (0#u8) 64 (8*i) 8 bound

#print axioms master_indices3
#print axioms master_encode_step3
#print axioms master_put_preserves3
end AspisRefine.PoolHash3
end

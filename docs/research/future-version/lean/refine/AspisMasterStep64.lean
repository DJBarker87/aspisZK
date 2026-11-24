import AspisPoolHashMasterStep3
import AspisMasterWord63

/-! One symbolic checkpoint sequence writer step. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix64
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12 AspisRefine.PoolHash3 AspisRefine.Pool
open aspis_statement.pool_v1.pair_forest_accounts

def masterIter64 (words : Array U64 8#usize) (i : Usize) :
    core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U64) :=
  ⟨⟨Array.to_slice words,i.val⟩,i⟩

def masterPut64 (bytes : Array U8 384#usize) (i : Nat) (word : U64) : Array U8 384#usize :=
  Array.from (bytes.val.setSlice! (320+8*i) (core.num.U64.to_le_bytes word).val) (by simp)

theorem master_encode_step64 (bytes : Array U8 384#usize) (words : Array U64 8#usize)
    (i : Usize) (hi : i.val < 8) :
    encode_pool_v1_pair_forest_master_v1_loop.body (masterIter64 words i) bytes =
      .ok (.cont (masterIter64 words (Usize.wrapping_add i (1#usize)),
        masterPut64 bytes i.val (words.val[i.val]'(by simpa using hi)))) := by
  obtain ⟨mul,start,stop,next⟩ := master_indices3 i hi
  have add : (i+1#usize : Result Usize) = .ok (Usize.wrapping_add i (1#usize)) :=
    AspisRefine.Parser.usize_add_result _ _ _ (by simpa using next.symm)
  have size : 384 < Usize.size := by simpa using (384#usize).hSize
  have mmod : (8*i.val)%Usize.size = 8*i.val := Nat.mod_eq_of_lt (by omega)
  have smod : (320+8*i.val)%Usize.size = 320+8*i.val := Nat.mod_eq_of_lt (by omega)
  have emod : (320+8*i.val+8)%Usize.size = 320+8*i.val+8 := Nat.mod_eq_of_lt (by omega)
  have span : 320+8*i.val+8 ≤ 384 := by omega
  have rem : 8 ≤ 384-(320+8*i.val) := by omega
  simp [-List.reduceReplicate,encode_pool_v1_pair_forest_master_v1_loop.body,masterIter64,
    core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,
    core.iter.traits.iterator.IteratorSliceIter,add,next,mul,start,stop,hi,span,rem,mmod,smod,emod,
    bind_ok,lift,Array.to_slice,Slice.len,Slice.length, MASTER_LAST_SEQUENCES_OFFSET,
    core.array.Array.index_mut,core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut,core.slice.Slice.copy_from_slice,
    Array.from_slice,List.slice,masterPut64,Nat.min_eq_left span,Nat.min_eq_left rem]
  all_goals rfl

#print axioms master_encode_step64
end AspisRefine.BorrowFix64
end

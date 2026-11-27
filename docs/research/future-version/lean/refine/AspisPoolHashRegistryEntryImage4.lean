import AspisPoolHashRegistryDecode4

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix21 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.verifier_registry

def registryEntryImage4 (master verifier profile release binding : Array U8 32#usize) (bump : U8) : Array U8 192#usize :=
  Array.make 192#usize ([65#u8,83#u8,82#u8,69#u8,2#u8,1#u8,1#u8,bump] ++ master.val ++ verifier.val ++ profile.val ++
    release.val ++ (core.num.U64.to_le_bytes 0#u64).val ++ (core.num.U64.to_le_bytes core.num.U64.MAX).val ++
    binding.val ++ List.replicate 8 0#u8) (by simp [-List.reduceReplicate])

theorem registry_entry_parts4 (master verifier profile release binding : Array U8 32#usize) (bump : U8) :
    let bytes := Array.to_slice (registryEntryImage4 master verifier profile release binding bump)
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes {«end» := 4#usize} =
      .ok (Array.to_slice POOL_V1_VERIFIER_ENTRY_MAGIC) ∧
    Slice.index_usize bytes 4#usize = .ok 2#u8 ∧
    Slice.index_usize bytes 5#usize = .ok 1#u8 ∧
    Slice.index_usize bytes 6#usize = .ok 1#u8 ∧
    Slice.index_usize bytes 7#usize = .ok bump ∧
    rangeSlice2 bytes 184#usize 192#usize = .ok (Array.to_slice (Array.repeat 8#usize 0#u8)) ∧
    rangeSlice2 bytes 8#usize 40#usize = .ok (Array.to_slice master) ∧
    rangeSlice2 bytes 40#usize 72#usize = .ok (Array.to_slice verifier) ∧
    rangeSlice2 bytes 72#usize 104#usize = .ok (Array.to_slice profile) ∧
    rangeSlice2 bytes 104#usize 136#usize = .ok (Array.to_slice release) ∧
    rangeSlice2 bytes 136#usize 144#usize = .ok (Array.to_slice (core.num.U64.to_le_bytes 0#u64)) ∧
    rangeSlice2 bytes 144#usize 152#usize = .ok (Array.to_slice (core.num.U64.to_le_bytes core.num.U64.MAX)) ∧
    rangeSlice2 bytes 152#usize 184#usize = .ok (Array.to_slice binding) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [-List.reduceReplicate,rangeSlice2,registryEntryImage4,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index,
    Slice.index_usize,List.slice,Array.to_slice,Array.repeat,Slice.eq_iff,
    List.take_append,List.drop_append,List.take_take,List.append_assoc,POOL_V1_VERIFIER_ENTRY_MAGIC,List.take_of_length_le]

#print axioms registry_entry_parts4
end AspisRefine.PoolHash4
end

import AspisPoolHashRegistryDomain4
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix18 AspisRefine.BorrowFix21
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.verifier_registry

def registryImage4 (master authority binding : Array U8 32#usize) (bump : U8) (delay : U64) : Array U8 128#usize :=
  Array.make 128#usize ([65#u8,83#u8,82#u8,71#u8,2#u8,0#u8,bump,0#u8] ++ master.val ++ authority.val ++
    binding.val ++ (core.num.U64.to_le_bytes 0#u64).val ++ (core.num.U64.to_le_bytes delay).val ++ List.replicate 8 0#u8)
    (by simp [-List.reduceReplicate])

theorem registry_parts4 (master authority binding : Array U8 32#usize) (bump : U8) (delay : U64) :
    let bytes := Array.to_slice (registryImage4 master authority binding bump delay)
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes {«end» := 4#usize} =
      .ok (Array.to_slice POOL_V1_VERIFIER_REGISTRY_MAGIC) ∧
    Slice.index_usize bytes 4#usize = .ok 2#u8 ∧
    Slice.index_usize bytes 5#usize = .ok 0#u8 ∧
    Slice.index_usize bytes 6#usize = .ok bump ∧
    Slice.index_usize bytes 7#usize = .ok 0#u8 ∧
    rangeSlice2 bytes 120#usize 128#usize = .ok (Array.to_slice (Array.repeat 8#usize 0#u8)) ∧
    rangeSlice2 bytes 8#usize 40#usize = .ok (Array.to_slice master) ∧
    rangeSlice2 bytes 40#usize 72#usize = .ok (Array.to_slice authority) ∧
    rangeSlice2 bytes 72#usize 104#usize = .ok (Array.to_slice binding) ∧
    rangeSlice2 bytes 104#usize 112#usize = .ok (Array.to_slice (core.num.U64.to_le_bytes 0#u64)) ∧
    rangeSlice2 bytes 112#usize 120#usize = .ok (Array.to_slice (core.num.U64.to_le_bytes delay)) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [-List.reduceReplicate,rangeSlice2,registryImage4,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index,
    Slice.index_usize,List.slice,Array.to_slice,Array.repeat,Slice.eq_iff,
    List.take_append,List.drop_append,List.take_take,List.append_assoc,
    POOL_V1_VERIFIER_REGISTRY_MAGIC,
    List.take_of_length_le (by simp : master.val.length ≤ 32),
    List.take_of_length_le (by simp : authority.val.length ≤ 32),
    List.take_of_length_le (by simp : binding.val.length ≤ 32),
    List.take_of_length_le (by simp : (core.num.U64.to_le_bytes 0#u64).val.length ≤ 8),
    List.take_of_length_le (by simp : (core.num.U64.to_le_bytes delay).val.length ≤ 8)]

#print axioms registry_parts4
end AspisRefine.PoolHash4
end

import AspisMasterRead64
import AspisPoolHashCheckpointWrite4

/-! The eight-word master suffix, built and read symbolically. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix64
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash4
open aspis_statement.pool_v1.pair_forest_accounts

def masterPartial64 (head : List U8) (hlen : head.length = 320)
    (words : Array U64 8#usize) (i : Nat) (hi : i ≤ 8) : Array U8 384#usize :=
  Array.make 384#usize (head ++ (sequenceBytes4 words).take (8*i) ++
    List.replicate (64-8*i) 0#u8)
    (by simp only [List.length_append,hlen,List.length_take,sequence_bytes_length4,
      List.length_replicate,UScalar.ofNatCore_val_eq]; omega)

def masterImage64 (head : List U8) (hlen : head.length = 320) (words : Array U64 8#usize) :=
  masterPartial64 head hlen words 8 (by omega)

theorem master_put_next64 (head : List U8) (hlen : head.length = 320)
    (words : Array U64 8#usize) (i : Fin 8) :
    masterPut64 (masterPartial64 head hlen words i.val (by omega)) i.val words[i.val]! =
      masterPartial64 head hlen words (i.val+1) (by omega) := by
  fin_cases i <;> apply Aeneas.Std.Array.ext <;>
    simp [-List.reduceReplicate,masterPut64,masterPartial64,Array.from_val,Array.make_val,
      sequenceBytes4,List.setSlice!,List.take_append,List.drop_append,List.take_take,List.append_assoc,
      hlen,List.take_of_length_le]

theorem master_write_loop64 (head : List U8) (hlen : head.length = 320)
    (words : Array U64 8#usize) (i : Usize) (hi : i.val ≤ 8) :
    encode_pool_v1_pair_forest_master_v1_loop (masterIter64 words i)
      (masterPartial64 head hlen words i.val hi) = .ok (masterImage64 head hlen words) := by
  by_cases small : i.val < 8
  · have next := (master_indices3 i small).2.2.2
    unfold encode_pool_v1_pair_forest_master_v1_loop
    rw [loop.eq_1]
    dsimp only
    rw [master_encode_step64 _ words i small,bind_ok]
    dsimp only
    have cell : words.val[i.val]'(by simpa using small) = words[i.val]! := by
      simp [Array.getElem!_Nat_eq,small]
    rw [cell,master_put_next64 head hlen words ⟨i.val,small⟩]
    change encode_pool_v1_pair_forest_master_v1_loop (masterIter64 words (Usize.wrapping_add i 1#usize))
      (masterPartial64 head hlen words (i.val+1) (by omega)) = _
    have rest := master_write_loop64 head hlen words (Usize.wrapping_add i 1#usize) (by omega)
    simpa only [next] using rest
  · have equal : i.val = 8 := by omega
    unfold encode_pool_v1_pair_forest_master_v1_loop
    rw [loop.eq_1]
    dsimp only
    simp [-List.reduceReplicate,encode_pool_v1_pair_forest_master_v1_loop.body,masterIter64,
      core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,
      core.iter.traits.iterator.IteratorSliceIter,Array.to_slice,Slice.len,Slice.length,small,equal,masterImage64]
termination_by 8-i.val
decreasing_by
  have := (master_indices3 i small).2.2.2
  omega

#print axioms master_put_next64
#print axioms master_write_loop64
end AspisRefine.BorrowFix64
end

import AspisPoolHashMasterStep3

/-! The checkpoint writer preserves an already-zero sequence suffix.
The finite suffix is not evaluated as eight concrete writes. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12
open aspis_statement.pool_v1.pair_forest_accounts

 theorem master_zero_loop3 (bytes : Array U8 384#usize) (head : List U8)
    (shape : bytes.val = head ++ List.replicate 64 (0#u8)) (width : head.length = 320)
    (i : Usize) (hi : i.val ≤ 8) :
    encode_pool_v1_pair_forest_master_v1_loop (masterIter3 i) bytes = .ok bytes := by
  by_cases small : i.val < 8
  · have next := (master_indices3 i small).2.2.2
    unfold encode_pool_v1_pair_forest_master_v1_loop
    rw [loop.eq_1]
    dsimp only
    rw [master_encode_step3 bytes i small,bind_ok]
    dsimp only
    rw [master_put_preserves3 bytes head shape width i.val small]
    change encode_pool_v1_pair_forest_master_v1_loop
      (masterIter3 (Usize.wrapping_add i (1#usize))) bytes = .ok bytes
    apply master_zero_loop3 bytes head shape width _ (by omega)
  · unfold encode_pool_v1_pair_forest_master_v1_loop
    rw [loop.eq_1]
    dsimp only
    simp [-List.reduceReplicate,encode_pool_v1_pair_forest_master_v1_loop.body,masterIter3,
      core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,
      core.iter.traits.iterator.IteratorSliceIter,Array.to_slice,Array.repeat,Slice.len,Slice.length,small]
termination_by 8-i.val
decreasing_by
  have next := (master_indices3 i small).2.2.2
  omega

 theorem master_suffix3 (format : Array U8 32#usize) (identity : Array U8 144#usize)
    (policy : Array U8 104#usize) (bump : U8) :
    ∃ head : List U8, head.length = 320 ∧
      (masterBytes3 format identity policy bump).val = head ++ List.replicate 64 (0#u8) := by
  let p : List U8 :=
    [65#u8,83#u8,77#u8,56#u8,2#u8,8#u8,1#u8,bump] ++ format.val ++
      List.replicate 8 (0#u8) ++ [255#u8,0#u8] ++ List.replicate 14 (0#u8) ++
      identity.val ++ policy.val
  refine ⟨p ++ List.replicate 8 (0#u8),?_,?_⟩
  · simp [p]
  · simp only [masterBytes3,Array.make_val]
    change p ++ List.replicate 72 (0#u8) =
      (p ++ List.replicate 8 (0#u8)) ++ List.replicate 64 (0#u8)
    calc
      p ++ List.replicate 72 (0#u8) = p ++ (List.replicate 8 (0#u8) ++ List.replicate 64 (0#u8)) := by
        rw [← List.replicate_add]
      _ = (p ++ List.replicate 8 (0#u8)) ++ List.replicate 64 (0#u8) :=
        (List.append_assoc _ _ _).symm

 theorem master_write_suffix3 (format : Array U8 32#usize) (identity : Array U8 144#usize)
    (policy : Array U8 104#usize) (bump : U8) :
    encode_pool_v1_pair_forest_master_v1_loop (masterIter3 (0#usize))
      (masterBytes3 format identity policy bump) = .ok (masterBytes3 format identity policy bump) := by
  obtain ⟨head,width,shape⟩ := master_suffix3 format identity policy bump
  exact master_zero_loop3 _ head shape width (0#usize) (by scalar_tac)

#print axioms master_zero_loop3
#print axioms master_suffix3
#print axioms master_write_suffix3
end AspisRefine.PoolHash3
end

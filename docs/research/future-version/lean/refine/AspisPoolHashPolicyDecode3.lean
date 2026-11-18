import AspisPoolHashZeroScans3

/-! The policy inverse under the adopted byte comparison predicate. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12 AspisRefine.PoolHash2
open aspis_statement.pool_v1.format

 theorem policy_parts3 (registry authority binding : Array U8 32#usize) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (Array.to_slice (policyBytes3 registry authority binding)) {«end» := 4#usize} =
      .ok (Array.to_slice POOL_V1_VERIFIER_POLICY_MAGIC) ∧
    rangeSlice2 (Array.to_slice (policyBytes3 registry authority binding)) 6#usize 8#usize =
      .ok (Array.to_slice (zeroBytes3 (2#usize))) ∧
    rangeSlice2 (Array.to_slice (policyBytes3 registry authority binding)) 8#usize 40#usize =
      .ok (Array.to_slice registry) ∧
    rangeSlice2 (Array.to_slice (policyBytes3 registry authority binding)) 40#usize 72#usize =
      .ok (Array.to_slice authority) ∧
    rangeSlice2 (Array.to_slice (policyBytes3 registry authority binding)) 72#usize 104#usize =
      .ok (Array.to_slice binding) ∧
    Slice.index_usize (Array.to_slice (policyBytes3 registry authority binding)) (4#usize) = .ok (1#u8) ∧
    Slice.index_usize (Array.to_slice (policyBytes3 registry authority binding)) (5#usize) = .ok (0#u8) := by
  repeat' apply And.intro
  all_goals simp [-List.reduceReplicate,rangeSlice2,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    policyBytes3,List.slice,Array.to_slice,Array.repeat,Slice.eq_iff,
    List.take_append,List.drop_append,POOL_V1_VERIFIER_POLICY_MAGIC,Slice.index_usize]
  rfl

 theorem policy_decode3 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (registry authority binding : Array U8 32#usize)
    (hr : registry.val ≠ List.replicate 32 (0#u8))
    (ha : authority.val ≠ List.replicate 32 (0#u8))
    (hb : binding.val ≠ List.replicate 32 (0#u8)) :
    decode_verifier_policy_v1 (Array.to_slice (policyBytes3 registry authority binding)) =
      .ok (.Ok (policy3 registry authority binding)) := by
  obtain ⟨magic,reserved,reg,auth,bind,version,flags⟩ := policy_parts3 registry authority binding
  have valid := policy_valid3 registry authority binding hr ha hb
  unfold policy3 at valid ⊢
  unfold decode_verifier_policy_v1
  simp only [array_len12,POOL_V1_VERIFIER_POLICY_BYTES,bne_self_eq_false,Bool.false_eq_true,ite_false]
  simp only [magic,compare_self3 row,bind_ok,Bool.false_eq_true,ite_false,
    version,POOL_V1_VERIFIER_POLICY_VERSION,bne_self_eq_false]
  simp only [reserved,compare_self3 row,bind_ok,Bool.false_eq_true,ite_false]
  simp only [flags,reg,auth,bind,AspisRefine.BorrowFix10.copy_array_slice10,
    core.result.Result.unwrap,bind_ok,valid,core.result.Result.Insts.CoreOpsTry.branch]

#print axioms policy_parts3
#print axioms policy_decode3
end AspisRefine.PoolHash3
end

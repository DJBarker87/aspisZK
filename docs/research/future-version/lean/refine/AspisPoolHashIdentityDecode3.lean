import AspisPoolHashIdentity3

/-! Field projections and inverse of the identity codec. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12 AspisRefine.PoolHash2 AspisRefine.Pool
open aspis_statement.pool_v1.format

 theorem identity_parts3 (id : PoolIdentityV1) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (Array.to_slice (identityBytes3 id)) {«end» := 4#usize} =
      .ok (Array.to_slice POOL_V1_IDENTITY_MAGIC) ∧
    rangeSlice2 (Array.to_slice (identityBytes3 id)) 5#usize 8#usize =
      .ok (Array.to_slice (zeroBytes3 (3#usize))) ∧
    rangeSlice2 (Array.to_slice (identityBytes3 id)) 108#usize 112#usize =
      .ok (Array.to_slice (zeroBytes3 (4#usize))) ∧
    rangeSlice2 (Array.to_slice (identityBytes3 id)) 104#usize 108#usize =
      .ok (Array.to_slice (core.num.U32.to_le_bytes id.asset_id)) ∧
    rangeSlice2 (Array.to_slice (identityBytes3 id)) 8#usize 40#usize = .ok (Array.to_slice id.pool) ∧
    rangeSlice2 (Array.to_slice (identityBytes3 id)) 40#usize 72#usize = .ok (Array.to_slice id.asset_mint) ∧
    rangeSlice2 (Array.to_slice (identityBytes3 id)) 72#usize 104#usize = .ok (Array.to_slice id.token_program) ∧
    rangeSlice2 (Array.to_slice (identityBytes3 id)) 112#usize 144#usize = .ok (Array.to_slice id.deployment_domain) ∧
    Slice.index_usize (Array.to_slice (identityBytes3 id)) (4#usize) = .ok (1#u8) := by
  repeat' apply And.intro
  all_goals simp [-List.reduceReplicate,rangeSlice2,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    identityBytes3,List.slice,Array.to_slice,Array.repeat,Slice.eq_iff,
    List.take_append,List.drop_append,POOL_V1_IDENTITY_MAGIC,Slice.index_usize]
  rfl

 theorem identity_decode3 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (id : PoolIdentityV1) (canonical : id.asset_id.val < 2147483647) :
    decode_pool_identity_v1 (Array.to_slice (identityBytes3 id)) = .ok (.Ok id) := by
  obtain ⟨magic,reserved,reserved2,asset,pool,mint,token,deployment,version⟩ := identity_parts3 id
  have assetSmall : ¬ id.asset_id ≥ aspis_core.field.P := by
    unfold aspis_core.field.P
    scalar_tac
  unfold decode_pool_identity_v1
  simp only [array_len12,POOL_V1_IDENTITY_BYTES,bne_self_eq_false,Bool.false_eq_true,ite_false]
  simp only [magic,compare_self3 row,bind_ok,Bool.false_eq_true,ite_false,
    version,POOL_V1_IDENTITY_VERSION,bne_self_eq_false]
  simp only [reserved,reserved2,compare_self3 row,bind_ok,Bool.false_eq_true,ite_false]
  simp only [asset,AspisRefine.BorrowFix10.copy_array_slice10,core.result.Result.unwrap,
    u32_bytes_roundtrip,lift,bind_ok,assetSmall,ite_false]
  simp only [pool,mint,token,deployment,AspisRefine.BorrowFix10.copy_array_slice10,
    core.result.Result.unwrap,bind_ok]

#print axioms identity_parts3
#print axioms identity_decode3
end AspisRefine.PoolHash3
end

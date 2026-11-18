import AspisPoolHashMasterSequences3

/-! The master decoder joins its header, identity, policy and sequence
results under exactly the adopted slice/array comparison predicate. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12 AspisRefine.PoolHash2
open aspis_statement.pool_v1.pair_forest_accounts

 theorem master_parts3 (format : Array U8 32#usize) (identity : Array U8 144#usize)
    (policy : Array U8 104#usize) (bump : U8) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (Array.to_slice (masterBytes3 format identity policy bump)) {«end» := 4#usize} =
      .ok (Array.to_slice POOL_V1_PAIR_FOREST_MASTER_MAGIC) ∧
    Slice.index_usize (Array.to_slice (masterBytes3 format identity policy bump)) (4#usize) = .ok (2#u8) ∧
    Slice.index_usize (Array.to_slice (masterBytes3 format identity policy bump)) (5#usize) = .ok (8#u8) ∧
    Slice.index_usize (Array.to_slice (masterBytes3 format identity policy bump)) (6#usize) = .ok (1#u8) ∧
    Slice.index_usize (Array.to_slice (masterBytes3 format identity policy bump)) (7#usize) = .ok bump ∧
    rangeSlice2 (Array.to_slice (masterBytes3 format identity policy bump)) (50#usize) (64#usize) =
      .ok (Array.to_slice (zeroBytes3 (14#usize))) ∧
    rangeSlice2 (Array.to_slice (masterBytes3 format identity policy bump)) (312#usize) (320#usize) =
      .ok (Array.to_slice (zeroBytes3 (8#usize))) ∧
    rangeSlice2 (Array.to_slice (masterBytes3 format identity policy bump)) (8#usize) (40#usize) =
      .ok (Array.to_slice format) ∧
    Slice.index_usize (Array.to_slice (masterBytes3 format identity policy bump)) (49#usize) = .ok (0#u8) ∧
    rangeSlice2 (Array.to_slice (masterBytes3 format identity policy bump)) (64#usize) (208#usize) =
      .ok (Array.to_slice identity) ∧
    rangeSlice2 (Array.to_slice (masterBytes3 format identity policy bump)) (208#usize) (312#usize) =
      .ok (Array.to_slice policy) ∧
    rangeSlice2 (Array.to_slice (masterBytes3 format identity policy bump)) (40#usize) (48#usize) =
      .ok (Array.to_slice (zeroBytes3 (8#usize))) ∧
    Slice.index_usize (Array.to_slice (masterBytes3 format identity policy bump)) (48#usize) = .ok (255#u8) := by
  repeat' apply And.intro
  all_goals simp [-List.reduceReplicate,rangeSlice2,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    masterBytes3,List.slice,Array.to_slice,Array.repeat,Slice.eq_iff,
    List.take_append,List.drop_append,POOL_V1_PAIR_FOREST_MASTER_MAGIC,Slice.index_usize]

 theorem master_decode3 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (bump : U8)
    (nonzero : ∀ bytes ∈ [id.pool,id.asset_mint,id.token_program,id.deployment_domain,
      registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (canonical : id.asset_id.val < 2147483647) :
    decode_pool_v1_pair_forest_master_v1 (Array.to_slice (masterBytes3 bindingBytes3
      (identityBytes3 id) (policyBytes3 registry authority binding) bump)) =
      .ok (.Ok (masterValue3 id registry authority binding bump)) := by
  obtain ⟨magic,version,count,encoding,bumpRead,reserved,reserved2,format,has,identity,policy,next,mask⟩ :=
    master_parts3 bindingBytes3 (identityBytes3 id) (policyBytes3 registry authority binding) bump
  have hr := nonzero registry (by simp)
  have ha := nonzero authority (by simp)
  have hb := nonzero binding (by simp)
  have idDecode := identity_decode3 row id canonical
  have policyDecode := policy_decode3 row registry authority binding hr ha hb
  have valid := master_valid3 id registry authority binding bump nonzero
  unfold masterValue3 at valid ⊢
  unfold decode_pool_v1_pair_forest_master_v1
  simp only [array_len12,POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,bne_self_eq_false,
    Bool.false_eq_true,ite_false]
  simp only [magic,compare_self3 row,bind_ok,Bool.false_eq_true,ite_false,
    version,POOL_V1_PAIR_FOREST_MASTER_VERSION,bne_self_eq_false]
  unfold POOL_V1_PAIR_FOREST_LANE_COUNT
  simp only [count,cast8_3,lift,bind_ok,bne_self_eq_false,Bool.false_eq_true,ite_false,
    encoding,aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION]
  simp only [reserved,zero_byte_scan3,bind_ok,Bool.false_eq_true,ite_false,
    reserved2,compare_self3 row]
  simp only [format,binding_success3,compare_self3 row,bind_ok,Bool.false_eq_true,ite_false]
  unfold MASTER_HAS_CHECKPOINT_OFFSET MASTER_IDENTITY_OFFSET MASTER_LAST_SEQUENCES_OFFSET
    MASTER_INITIALIZED_MASK_OFFSET MASTER_NEXT_CHECKPOINT_OFFSET
  simp only [has,bind_ok,policy_offset3,identity,idDecode,core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,policy,policyDecode,
    master_sequences3,bumpRead,mask,next,AspisRefine.BorrowFix10.copy_array_slice10,
    core.result.Result.unwrap,u64_zero_decode3,lift,valid]
  simp only [UScalar.ofNatCore]

 theorem master_codec3 : MasterCodecGoal12 := by
  intro row pool mint token deployment registry authority binding asset bump nonzero canonical
  let id : aspis_statement.pool_v1.format.PoolIdentityV1 := ⟨pool,mint,token,asset,deployment⟩
  refine ⟨masterBytes3 bindingBytes3 (identityBytes3 id) (policyBytes3 registry authority binding) bump,?_,?_⟩
  · exact master_encode3 id registry authority binding bump nonzero
  · exact master_decode3 row id registry authority binding bump nonzero canonical

#print axioms master_parts3
#print axioms master_decode3
#print axioms master_codec3
end AspisRefine.PoolHash3
end

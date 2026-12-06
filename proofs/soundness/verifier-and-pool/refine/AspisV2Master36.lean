import AspisV2Policy35
import AspisPoolHashMasterDecode3
import AspisPoolHashMasterEncode3

/-! Round 36, item 1. The pool master with the V2 verifier policy (flags 3, all-zero registry authority):
policy bytes, the emitted policy encoder and decoder on them, and the master encoder and decoder on the
master that carries them. Same argument as the round 3 master codec; only the policy component changes. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix36
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18 AspisRefine.BorrowFix21
open AspisRefine.BorrowFix35
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.format
open aspis_statement.pool_v1.pair_forest_accounts

def policyV2Bytes36 (registry binding : Array U8 32#usize) : Array U8 104#usize :=
  Array.make 104#usize
    ([65#u8,83#u8,80#u8,80#u8,1#u8,3#u8,0#u8,0#u8] ++ registry.val ++ ZeroKey35.val ++ binding.val)
    (by simp [ZeroKey35,Array.repeat])

theorem policy_v2_encode36 (registry binding : Array U8 32#usize)
    (hr : NonzeroBytes18 registry) (hb : NonzeroBytes18 binding) :
    encode_verifier_policy_v1 (PolicyV2_35 registry binding) =
      .ok (.Ok (policyV2Bytes36 registry binding)) := by
  have valid := policy_v2_valid35 registry binding hr hb
  have hs : encode_verifier_policy_v1 (PolicyV2_35 registry binding)
      ⦃ fun out => out = .Ok (policyV2Bytes36 registry binding) ⦄ := by
    unfold encode_verifier_policy_v1
    rw [valid]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    unfold PolicyV2_35
    step*
    all_goals try (simp_all only [Slice.length,Array.length_to_slice]; scalar_tac)
    all_goals congr 1
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [policyV2Bytes36,Array.set_val_eq]
    all_goals simp [-List.reduceReplicate,Array.make,Array.repeat,Array.to_slice,List.setSlice!,ZeroKey35,
      List.take_append,List.drop_append,List.take_take,List.append_assoc,
      POOL_V1_VERIFIER_POLICY_MAGIC,POOL_V1_VERIFIER_POLICY_VERSION,replicate_set_head3]
    all_goals simp only [List.take_of_length_le (by simp : registry.val.length ≤ 32),
      List.take_of_length_le (by simp : binding.val.length ≤ 32)]
    all_goals rfl
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he

theorem policy_v2_parts36 (registry binding : Array U8 32#usize) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (Array.to_slice (policyV2Bytes36 registry binding)) {«end» := 4#usize} =
      .ok (Array.to_slice POOL_V1_VERIFIER_POLICY_MAGIC) ∧
    rangeSlice2 (Array.to_slice (policyV2Bytes36 registry binding)) 6#usize 8#usize =
      .ok (Array.to_slice (zeroBytes3 (2#usize))) ∧
    rangeSlice2 (Array.to_slice (policyV2Bytes36 registry binding)) 8#usize 40#usize =
      .ok (Array.to_slice registry) ∧
    rangeSlice2 (Array.to_slice (policyV2Bytes36 registry binding)) 40#usize 72#usize =
      .ok (Array.to_slice ZeroKey35) ∧
    rangeSlice2 (Array.to_slice (policyV2Bytes36 registry binding)) 72#usize 104#usize =
      .ok (Array.to_slice binding) ∧
    Slice.index_usize (Array.to_slice (policyV2Bytes36 registry binding)) (4#usize) = .ok (1#u8) ∧
    Slice.index_usize (Array.to_slice (policyV2Bytes36 registry binding)) (5#usize) = .ok (3#u8) := by
  repeat' apply And.intro
  all_goals simp [-List.reduceReplicate,rangeSlice2,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    policyV2Bytes36,List.slice,Array.to_slice,Array.repeat,Slice.eq_iff,ZeroKey35,
    List.take_append,List.drop_append,POOL_V1_VERIFIER_POLICY_MAGIC,Slice.index_usize]
  rfl

theorem policy_v2_decode36 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (registry binding : Array U8 32#usize)
    (hr : NonzeroBytes18 registry) (hb : NonzeroBytes18 binding) :
    decode_verifier_policy_v1 (Array.to_slice (policyV2Bytes36 registry binding)) =
      .ok (.Ok (PolicyV2_35 registry binding)) := by
  obtain ⟨magic,reserved,reg,auth,bind,version,flags⟩ := policy_v2_parts36 registry binding
  have valid := policy_v2_valid35 registry binding hr hb
  unfold PolicyV2_35 at valid ⊢
  unfold decode_verifier_policy_v1
  simp only [array_len12,POOL_V1_VERIFIER_POLICY_BYTES,bne_self_eq_false,Bool.false_eq_true,ite_false]
  simp only [magic,compare_self3 row,bind_ok,Bool.false_eq_true,ite_false,
    version,POOL_V1_VERIFIER_POLICY_VERSION,bne_self_eq_false]
  simp only [reserved,compare_self3 row,bind_ok,Bool.false_eq_true,ite_false]
  simp only [flags,reg,auth,bind,AspisRefine.BorrowFix10.copy_array_slice10,
    core.result.Result.unwrap,bind_ok,valid,core.result.Result.Insts.CoreOpsTry.branch]

/-- The master with the V2 policy, all lanes initialised, no checkpoint. -/
def masterValueV2_36 (id : PoolIdentityV1) (registry binding : Array U8 32#usize) (bump : U8) :
    PoolV1PairForestMasterV1 :=
  { bump := bump, identity := id, verifier_policy := PolicyV2_35 registry binding
    initialized_lane_mask := 255#u8, has_checkpoint := false
    next_checkpoint_sequence := 0#u64
    last_checkpoint_lane_sequences := Array.repeat 8#usize (0#u64) }

/-- The value the withdrawal witness uses: the V2 analogue of `MasterValue12`. -/
def MasterValueV2_36 (pool mint token deployment registry binding : Array U8 32#usize)
    (asset : U32) (bump : U8) : PoolV1PairForestMasterV1 :=
  masterValueV2_36 ⟨pool,mint,token,asset,deployment⟩ registry binding bump

theorem master_v2_valid36 (id : PoolIdentityV1) (registry binding : Array U8 32#usize) (bump : U8)
    (nonzero : ∀ bytes ∈ [id.pool,id.asset_mint,id.token_program,id.deployment_domain,registry,binding],
      NonzeroBytes18 bytes) :
    validate_master (masterValueV2_36 id registry binding bump) = .ok (.Ok ()) := by
  have hp := nonzero id.pool (by simp)
  have hm := nonzero id.asset_mint (by simp)
  have ht := nonzero id.token_program (by simp)
  have hd := nonzero id.deployment_domain (by simp)
  have hr := nonzero registry (by simp)
  have hb := nonzero binding (by simp)
  have policy := policy_v2_valid35 registry binding hr hb
  unfold validate_master masterValueV2_36
  simp only [nonzero_compare3 _ hp,nonzero_compare3 _ hm,nonzero_compare3 _ ht,
    nonzero_compare3 _ hd,policy,bind_ok,Bool.false_eq_true,ite_false,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    sequences_zero3,bne_self_eq_false,word64_array_self3]

theorem master_v2_encode36 (id : PoolIdentityV1) (registry binding : Array U8 32#usize) (bump : U8)
    (nonzero : ∀ bytes ∈ [id.pool,id.asset_mint,id.token_program,id.deployment_domain,registry,binding],
      NonzeroBytes18 bytes) :
    encode_pool_v1_pair_forest_master_v1 (masterValueV2_36 id registry binding bump) =
      .ok (.Ok (masterBytes3 bindingBytes3 (identityBytes3 id) (policyV2Bytes36 registry binding) bump)) := by
  have valid := master_v2_valid36 id registry binding bump nonzero
  have hr := nonzero registry (by simp)
  have hb := nonzero binding (by simp)
  have policy := policy_v2_encode36 registry binding hr hb
  have hs : encode_pool_v1_pair_forest_master_v1 (masterValueV2_36 id registry binding bump)
      ⦃ fun out => out = .Ok (masterBytes3 bindingBytes3 (identityBytes3 id)
        (policyV2Bytes36 registry binding) bump) ⦄ := by
    unfold encode_pool_v1_pair_forest_master_v1
    rw [valid]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    unfold masterValueV2_36 POOL_V1_PAIR_FOREST_LANE_COUNT
    rw [binding_success3,policy_offset3,identity_encode3,policy,cast8_3,u64_zero_bytes3]
    simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    unfold MASTER_NEXT_CHECKPOINT_OFFSET MASTER_INITIALIZED_MASK_OFFSET
      MASTER_HAS_CHECKPOINT_OFFSET MASTER_IDENTITY_OFFSET
    simp only [lift,bind_ok,core.convert.num.FromU8Bool.from,
      core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    step*
    all_goals try (simp_all only [Slice.length,Array.length_to_slice]; scalar_tac)
    have header : index_mut_back4 s14 = masterBytes3 bindingBytes3 (identityBytes3 id)
        (policyV2Bytes36 registry binding) bump := by
      apply Aeneas.Std.Array.ext
      simp_all only [Array.set_val_eq]
      simp [-List.reduceReplicate,masterBytes3,Array.make,Array.repeat,Array.to_slice,List.setSlice!,
        List.take_append,List.drop_append,List.take_take,List.append_assoc,
        POOL_V1_PAIR_FOREST_MASTER_MAGIC,POOL_V1_PAIR_FOREST_MASTER_VERSION,
        aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
        core.convert.num.FromU8Bool.from,replicate_set_head3]
      simp only [List.take_of_length_le (by simp : bindingBytes3.val.length ≤ 32),
        List.take_of_length_le (by simp : (identityBytes3 id).val.length ≤ 144),
        List.take_of_length_le (by simp : (policyV2Bytes36 registry binding).val.length ≤ 104)]
      rfl
    have loopOk := master_write_suffix3 bindingBytes3 (identityBytes3 id)
      (policyV2Bytes36 registry binding) bump
    simp only [masterIter3,UScalar.ofNatCore_val_eq] at loopOk
    rw [header,loopOk]
    simp only [bind_ok,spec_ok]
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he

theorem master_v2_decode36 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (id : PoolIdentityV1) (registry binding : Array U8 32#usize) (bump : U8)
    (nonzero : ∀ bytes ∈ [id.pool,id.asset_mint,id.token_program,id.deployment_domain,registry,binding],
      NonzeroBytes18 bytes)
    (canonical : id.asset_id.val < 2147483647) :
    decode_pool_v1_pair_forest_master_v1 (Array.to_slice (masterBytes3 bindingBytes3
      (identityBytes3 id) (policyV2Bytes36 registry binding) bump)) =
      .ok (.Ok (masterValueV2_36 id registry binding bump)) := by
  obtain ⟨magic,version,count,encoding,bumpRead,reserved,reserved2,format,has,identity,policy,next,mask⟩ :=
    master_parts3 bindingBytes3 (identityBytes3 id) (policyV2Bytes36 registry binding) bump
  have hr := nonzero registry (by simp)
  have hb := nonzero binding (by simp)
  have idDecode := identity_decode3 row id canonical
  have policyDecode := policy_v2_decode36 row registry binding hr hb
  have valid := master_v2_valid36 id registry binding bump nonzero
  unfold masterValueV2_36 at valid ⊢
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
  simp [UScalar.ofNatCore]

/-- Master codec for the V2 policy: the emitted encoder produces an image that the emitted decoder maps back
to the same value. Statement shape as `MasterCodecGoal12`, with the V2 policy and no authority argument. -/
theorem master_codec_v2_36 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (pool mint token deployment registry binding : Array U8 32#usize) (asset : U32) (bump : U8)
    (nonzero : ∀ bytes ∈ [pool,mint,token,deployment,registry,binding], NonzeroBytes18 bytes)
    (canonical : asset.val < 2147483647) :
    ∃ bytes : Array U8 384#usize,
      encode_pool_v1_pair_forest_master_v1 (MasterValueV2_36 pool mint token deployment registry binding asset bump) =
        .ok (.Ok bytes) ∧
      decode_pool_v1_pair_forest_master_v1 (Array.to_slice bytes) =
        .ok (.Ok (MasterValueV2_36 pool mint token deployment registry binding asset bump)) := by
  refine ⟨masterBytes3 bindingBytes3 (identityBytes3 ⟨pool,mint,token,asset,deployment⟩)
    (policyV2Bytes36 registry binding) bump,?_,?_⟩
  · exact master_v2_encode36 ⟨pool,mint,token,asset,deployment⟩ registry binding bump nonzero
  · exact master_v2_decode36 row ⟨pool,mint,token,asset,deployment⟩ registry binding bump nonzero canonical

#print axioms policy_v2_encode36
#print axioms policy_v2_decode36
#print axioms master_v2_valid36
#print axioms master_v2_encode36
#print axioms master_v2_decode36
#print axioms master_codec_v2_36
end AspisRefine.BorrowFix36
end

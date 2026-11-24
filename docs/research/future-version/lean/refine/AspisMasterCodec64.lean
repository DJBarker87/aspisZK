import AspisMasterParts64
import AspisPoolHashMasterDecode3

/-! Checkpointed master codec. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix64
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix12 AspisRefine.BorrowFix60 AspisRefine.BorrowFix61
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash4
open aspis_statement.pool_v1.pair_forest_accounts

theorem master_decode64 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (pool mint token deployment registry authority binding : Array U8 32#usize)
    (asset : U32) (bump : U8) (nx : U64) (last : Array U64 8#usize)
    (nonzero : ∀ bytes ∈ [pool,mint,token,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8))
    (canonical : asset.val < 2147483647)
    (nxNZ : nx ≠ 0#u64) (bounded : ∀ n ∈ last.val, n.val ≤ 1048576) :
    decode_pool_v1_pair_forest_master_v1 (Array.to_slice (masterImage64
      (masterHead64 bindingBytes3 (identityBytes3 ⟨pool,mint,token,asset,deployment⟩)
        (policyBytes3 registry authority binding) bump nx true)
      (master_head_length64 _ _ _ _ _ _) last)) =
      .ok (.Ok (MasterValue60 pool mint token deployment registry authority binding asset bump nx last)) := by
  obtain ⟨magic,version,count,encoding,bumpRead,reserved,reserved2,format,has,identity,policy,next,mask⟩ :=
    master_parts64 bindingBytes3 (identityBytes3 ⟨pool,mint,token,asset,deployment⟩)
      (policyBytes3 registry authority binding) bump nx true last
  have hr := nonzero registry (by simp)
  have ha := nonzero authority (by simp)
  have hb := nonzero binding (by simp)
  have idDecode := identity_decode3 row ⟨pool,mint,token,asset,deployment⟩ canonical
  have policyDecode := policy_decode3 row registry authority binding hr ha hb
  unfold policy3 at policyDecode
  have valid := checkpoint_master_valid61 pool mint token deployment registry authority binding asset bump nx last nonzero nxNZ bounded
  have sequences := master_array_read64 (masterHead64 bindingBytes3
    (identityBytes3 ⟨pool,mint,token,asset,deployment⟩) (policyBytes3 registry authority binding) bump nx true)
    (master_head_length64 _ _ _ _ _ _) last
  unfold MasterValue60 at valid ⊢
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
  simp only [has,core.convert.num.FromU8Bool.from,bind_ok,policy_offset3,identity,idDecode,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,policy,policyDecode,
    sequences,bumpRead,mask,next,copy_array_slice10,core.result.Result.unwrap,
    u64_bytes_roundtrip,lift,valid]
  simp [UScalar.ofNatCore]

theorem master_codec64 : MasterCodecGoal60 := by
  intro row pool mint token deployment registry authority binding asset bump nx last nonzero canonical nxNZ bounded
  refine ⟨_, master_encode64 pool mint token deployment registry authority binding asset bump nx last nonzero nxNZ bounded, ?_⟩
  exact master_decode64 row pool mint token deployment registry authority binding asset bump nx last nonzero canonical nxNZ bounded

#print axioms master_decode64
#print axioms master_codec64
end AspisRefine.BorrowFix64
end

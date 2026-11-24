import AspisMasterArrayRead64
import AspisCheckpointMasterValid61

/-! Symbolic master header and checkpoint suffix. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix64
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix12 AspisRefine.BorrowFix60 AspisRefine.BorrowFix61
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash4
open aspis_statement.pool_v1.pair_forest_accounts

def masterHead64 (format : Array U8 32#usize) (identity : Array U8 144#usize)
    (policy : Array U8 104#usize) (bump : U8) (nx : U64) (has : Bool) : List U8 :=
  [65#u8,83#u8,77#u8,56#u8,2#u8,8#u8,1#u8,bump] ++ format.val ++
  (core.num.U64.to_le_bytes nx).val ++ [255#u8,core.convert.num.FromU8Bool.from has] ++
  List.replicate 14 0#u8 ++ identity.val ++ policy.val ++ List.replicate 8 0#u8

theorem master_head_length64 (format : Array U8 32#usize) (identity : Array U8 144#usize)
    (policy : Array U8 104#usize) (bump : U8) (nx : U64) (has : Bool) :
    (masterHead64 format identity policy bump nx has).length = 320 := by
  simp [masterHead64]

theorem master_encode64
    (pool mint token deployment registry authority binding : Array U8 32#usize)
    (asset : U32) (bump : U8) (nx : U64) (last : Array U64 8#usize)
    (nonzero : ∀ bytes ∈ [pool,mint,token,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8))
    (nxNZ : nx ≠ 0#u64) (bounded : ∀ n ∈ last.val, n.val ≤ 1048576) :
    encode_pool_v1_pair_forest_master_v1 (MasterValue60 pool mint token deployment registry authority binding asset bump nx last) =
      .ok (.Ok (masterImage64 (masterHead64 bindingBytes3
        (identityBytes3 ⟨pool,mint,token,asset,deployment⟩) (policyBytes3 registry authority binding) bump nx true)
        (master_head_length64 _ _ _ _ _ _) last)) := by
  have valid := checkpoint_master_valid61 pool mint token deployment registry authority binding asset bump nx last nonzero nxNZ bounded
  have hr := nonzero registry (by simp)
  have ha := nonzero authority (by simp)
  have hb := nonzero binding (by simp)
  have policy := policy_encode3 registry authority binding hr ha hb
  unfold policy3 at policy
  have hs : encode_pool_v1_pair_forest_master_v1 (MasterValue60 pool mint token deployment registry authority binding asset bump nx last)
      ⦃ fun out => out = .Ok (masterImage64 (masterHead64 bindingBytes3
        (identityBytes3 ⟨pool,mint,token,asset,deployment⟩) (policyBytes3 registry authority binding) bump nx true)
        (master_head_length64 _ _ _ _ _ _) last) ⦄ := by
    unfold encode_pool_v1_pair_forest_master_v1
    rw [valid]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    unfold MasterValue60 POOL_V1_PAIR_FOREST_LANE_COUNT
    rw [binding_success3,policy_offset3,identity_encode3,policy,cast8_3]
    simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    unfold MASTER_NEXT_CHECKPOINT_OFFSET MASTER_INITIALIZED_MASK_OFFSET
      MASTER_HAS_CHECKPOINT_OFFSET MASTER_IDENTITY_OFFSET
    simp only [lift,bind_ok,core.convert.num.FromU8Bool.from,
      core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    step*
    all_goals try (simp_all only [Slice.length,Array.length_to_slice]; scalar_tac)
    have header : index_mut_back4 s14 = masterPartial64 (masterHead64 bindingBytes3
        (identityBytes3 ⟨pool,mint,token,asset,deployment⟩) (policyBytes3 registry authority binding) bump nx true)
        (master_head_length64 _ _ _ _ _ _) last 0 (by omega) := by
      apply Aeneas.Std.Array.ext
      simp_all only [Array.set_val_eq]
      simp [-List.reduceReplicate,masterPartial64,masterHead64,Array.make,Array.repeat,Array.to_slice,List.setSlice!,
        List.take_append,List.drop_append,List.take_take,List.append_assoc,
        POOL_V1_PAIR_FOREST_MASTER_MAGIC,POOL_V1_PAIR_FOREST_MASTER_VERSION,
        aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
        core.convert.num.FromU8Bool.from,replicate_set_head3]
      simp only [List.take_of_length_le (by simp : (core.num.U64.to_le_bytes nx).val.length ≤ 8),
        List.take_of_length_le (by simp : bindingBytes3.val.length ≤ 32),
        List.take_of_length_le (by simp : (identityBytes3 ⟨pool,mint,token,asset,deployment⟩).val.length ≤ 144),
        List.take_of_length_le (by simp : (policyBytes3 registry authority binding).val.length ≤ 104)]
    have loopOk := master_write_loop64 (masterHead64 bindingBytes3
      (identityBytes3 ⟨pool,mint,token,asset,deployment⟩) (policyBytes3 registry authority binding) bump nx true)
      (master_head_length64 _ _ _ _ _ _) last (0#usize) (by scalar_tac)
    simp only [masterIter64,UScalar.ofNatCore_val_eq] at loopOk
    rw [header,loopOk]
    simp only [bind_ok,spec_ok]
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he

#print axioms master_head_length64
#print axioms master_encode64
end AspisRefine.BorrowFix64
end

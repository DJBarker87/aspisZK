import AspisPoolHashMasterLoop3

/-! The master encoder joins its named component codecs to the symbolic
checkpoint writer. No complete codec is unfolded by simplification. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.pair_forest_accounts

 theorem master_encode3 (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (bump : U8)
    (nonzero : ∀ bytes ∈ [id.pool,id.asset_mint,id.token_program,id.deployment_domain,
      registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8)) :
    encode_pool_v1_pair_forest_master_v1 (masterValue3 id registry authority binding bump) =
      .ok (.Ok (masterBytes3 bindingBytes3 (identityBytes3 id)
        (policyBytes3 registry authority binding) bump)) := by
  have valid := master_valid3 id registry authority binding bump nonzero
  have hr := nonzero registry (by simp)
  have ha := nonzero authority (by simp)
  have hb := nonzero binding (by simp)
  have policy := policy_encode3 registry authority binding hr ha hb
  have hs : encode_pool_v1_pair_forest_master_v1 (masterValue3 id registry authority binding bump)
      ⦃ fun out => out = .Ok (masterBytes3 bindingBytes3 (identityBytes3 id)
        (policyBytes3 registry authority binding) bump) ⦄ := by
    unfold encode_pool_v1_pair_forest_master_v1
    rw [valid]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    unfold masterValue3 POOL_V1_PAIR_FOREST_LANE_COUNT
    rw [binding_success3,policy_offset3,identity_encode3,policy,cast8_3,u64_zero_bytes3]
    simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    unfold MASTER_NEXT_CHECKPOINT_OFFSET MASTER_INITIALIZED_MASK_OFFSET
      MASTER_HAS_CHECKPOINT_OFFSET MASTER_IDENTITY_OFFSET
    simp only [lift,bind_ok,core.convert.num.FromU8Bool.from,
      core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    step*
    all_goals try (simp_all only [Slice.length,Array.length_to_slice]; scalar_tac)
    trace_state
    have header : index_mut_back4 s14 = masterBytes3 bindingBytes3 (identityBytes3 id)
        (policyBytes3 registry authority binding) bump := by
      apply Aeneas.Std.Array.ext
      simp_all only [Array.set_val_eq]
      simp [-List.reduceReplicate,masterBytes3,Array.make,Array.repeat,Array.to_slice,List.setSlice!,
        List.take_append,List.drop_append,List.take_take,List.append_assoc,
        POOL_V1_PAIR_FOREST_MASTER_MAGIC,POOL_V1_PAIR_FOREST_MASTER_VERSION,
        aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
        core.convert.num.FromU8Bool.from,replicate_set_head3]
      simp only [List.take_of_length_le (by simp : bindingBytes3.val.length ≤ 32),
        List.take_of_length_le (by simp : (identityBytes3 id).val.length ≤ 144),
        List.take_of_length_le (by simp : (policyBytes3 registry authority binding).val.length ≤ 104)]
      rfl
    have loopOk := master_write_suffix3 bindingBytes3 (identityBytes3 id)
      (policyBytes3 registry authority binding) bump
    simp only [masterIter3,UScalar.ofNatCore_val_eq] at loopOk
    rw [header,loopOk]
    simp only [bind_ok,spec_ok]
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he

#print axioms master_encode3
end AspisRefine.PoolHash3
end

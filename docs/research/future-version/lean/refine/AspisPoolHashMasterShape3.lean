import AspisPoolHashPolicyDecode3

/-! Master-image shape and overwrite algebra; no whole codec is reduced. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.pair_forest_accounts

 def masterBytes3 (format : Array U8 32#usize) (identity : Array U8 144#usize)
    (policy : Array U8 104#usize) (bump : U8) : Array U8 384#usize :=
  Array.make 384#usize
    ([65#u8,83#u8,70#u8,77#u8,1#u8,8#u8,1#u8,bump] ++ format.val ++
      List.replicate 8 (0#u8) ++ [255#u8,0#u8] ++ List.replicate 14 (0#u8) ++
      identity.val ++ policy.val ++ List.replicate 72 (0#u8)) (by simp)

 theorem zero_overwrite3 {α : Type} (prefix : List α) (zero : α) (n i k : Nat)
    (bound : i+k ≤ n) :
    (prefix ++ List.replicate n zero).setSlice! (prefix.length+i) (List.replicate k zero) =
      prefix ++ List.replicate n zero := by
  have hi : i ≤ n := by omega
  have ht : k ≤ n-i := by omega
  simp [-List.reduceReplicate,List.setSlice!,List.take_append,List.drop_append,
    List.length_append,List.length_replicate,hi,ht,List.append_assoc]
  simp only [← List.replicate_add]
  congr 2
  omega

 theorem word64_array_self3 {N : Usize} (a : Array U64 N) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU64 a a = .ok false := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64
    (Array.to_slice a) (Array.to_slice a) (by intro x y; simp)
  have spec : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a a
      ⦃ fun b => b = true ⦄ := by
    simpa [core.array.equality.PartialEqArray.eq,core.slice.cmp.PartialEqSlice.eq] using hs
  obtain ⟨_,he,rfl⟩ := spec_result spec
  simp only [core.array.equality.PartialEqArray.ne,he,bind_ok,Bool.not_true]

 def masterValue3 (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (bump : U8) :
    PoolV1PairForestMasterV1 :=
  { bump := bump, identity := id, verifier_policy := policy3 registry authority binding
    initialized_lane_mask := 255#u8, has_checkpoint := false
    next_checkpoint_sequence := 0#u64
    last_checkpoint_lane_sequences := Array.repeat 8#usize (0#u64) }

 theorem master_valid3 (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (bump : U8)
    (nonzero : ∀ bytes ∈ [id.pool,id.asset_mint,id.token_program,id.deployment_domain,
      registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8)) :
    validate_master (masterValue3 id registry authority binding bump) = .ok (.Ok ()) := by
  have hp := nonzero id.pool (by simp)
  have hm := nonzero id.asset_mint (by simp)
  have ht := nonzero id.token_program (by simp)
  have hd := nonzero id.deployment_domain (by simp)
  have hr := nonzero registry (by simp)
  have ha := nonzero authority (by simp)
  have hb := nonzero binding (by simp)
  have policy := policy_valid3 registry authority binding hr ha hb
  unfold validate_master masterValue3
  simp only [nonzero_compare3 _ hp,nonzero_compare3 _ hm,nonzero_compare3 _ ht,
    nonzero_compare3 _ hd,policy,bind_ok,Bool.false_eq_true,ite_false,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    sequences_zero3,bne_self_eq_false,word64_array_self3]

#print axioms zero_overwrite3
#print axioms word64_array_self3
#print axioms master_valid3
end AspisRefine.PoolHash3
end

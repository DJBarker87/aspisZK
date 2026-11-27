import AspisPoolHashIdentityDecode3

/-! Mutable-registry policy validation and its symbolic encoder. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.format

 def policy3 (registry authority binding : Array U8 32#usize) : VerifierPolicyV1 :=
  ⟨0#u8,registry,authority,binding⟩

 def policyBytes3 (registry authority binding : Array U8 32#usize) : Array U8 104#usize :=
  Array.make 104#usize
    ([65#u8,83#u8,80#u8,80#u8,1#u8,0#u8,0#u8,0#u8] ++
      registry.val ++ authority.val ++ binding.val) (by simp)

 theorem policy_mask3 : POOL_V1_VERIFIER_POLICY_FLAGS_MASK = .ok (3#u8) := by
  have hs : POOL_V1_VERIFIER_POLICY_FLAGS_MASK ⦃ fun x => x = 3#u8 ⦄ := by
    unfold POOL_V1_VERIFIER_POLICY_FLAGS_MASK
      POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
      POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT
    step*
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he

 theorem policy_registry_flag3 : POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY = .ok (1#u8) := by
  have hs : POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY ⦃ fun x => x = 1#u8 ⦄ := by
    unfold POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
    step*
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he

 theorem policy_deployment_flag3 : POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT = .ok (2#u8) := by
  have hs : POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT ⦃ fun x => x = 2#u8 ⦄ := by
    unfold POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT
    step*
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he

 theorem nonzero_compare3 (bytes : Array U8 32#usize)
    (nonzero : bytes.val ≠ List.replicate 32 (0#u8)) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 bytes (zeroBytes3 (32#usize)) = .ok false := by
  rw [byte_array_eq3]
  simp [-List.reduceReplicate,Array.repeat,nonzero]

 theorem policy_valid3 (registry authority binding : Array U8 32#usize)
    (hr : registry.val ≠ List.replicate 32 (0#u8))
    (ha : authority.val ≠ List.replicate 32 (0#u8))
    (hb : binding.val ≠ List.replicate 32 (0#u8)) :
    validate_verifier_policy_v1 (policy3 registry authority binding) = .ok (.Ok ()) := by
  have and0 (x : U8) : (0#u8 &&& x) = 0#u8 := by
    apply UScalar.eq_of_val_eq
    simp
  unfold validate_verifier_policy_v1 policy3
  simp only [policy_mask3,lift,bind_ok,and0,bne_self_eq_false,Bool.false_eq_true,
    ite_false,nonzero_compare3 _ hr,nonzero_compare3 _ hb,
    policy_registry_flag3,policy_deployment_flag3,nonzero_compare3 _ ha]

 theorem policy_encode3 (registry authority binding : Array U8 32#usize)
    (hr : registry.val ≠ List.replicate 32 (0#u8))
    (ha : authority.val ≠ List.replicate 32 (0#u8))
    (hb : binding.val ≠ List.replicate 32 (0#u8)) :
    encode_verifier_policy_v1 (policy3 registry authority binding) =
      .ok (.Ok (policyBytes3 registry authority binding)) := by
  have valid := policy_valid3 registry authority binding hr ha hb
  have hs : encode_verifier_policy_v1 (policy3 registry authority binding)
      ⦃ fun out => out = .Ok (policyBytes3 registry authority binding) ⦄ := by
    unfold encode_verifier_policy_v1
    rw [valid]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    unfold policy3
    step*
    all_goals try (simp_all only [Slice.length,Array.length_to_slice]; scalar_tac)
    all_goals congr 1
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [policyBytes3,Array.set_val_eq]
    all_goals simp [-List.reduceReplicate,Array.make,Array.repeat,Array.to_slice,List.setSlice!,
      List.take_append,List.drop_append,List.take_take,List.append_assoc,
      POOL_V1_VERIFIER_POLICY_MAGIC,POOL_V1_VERIFIER_POLICY_VERSION,replicate_set_head3]
    all_goals simp only [List.take_of_length_le (by simp : registry.val.length ≤ 32),
      List.take_of_length_le (by simp : authority.val.length ≤ 32),
      List.take_of_length_le (by simp : binding.val.length ≤ 32)]
    all_goals rfl
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he

#print axioms policy_mask3
#print axioms policy_registry_flag3
#print axioms policy_deployment_flag3
#print axioms nonzero_compare3
#print axioms policy_valid3
#print axioms policy_encode3
end AspisRefine.PoolHash3
end

import AspisPoolHashRegistryImage4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18 AspisRefine.BorrowFix21
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.verifier_registry

theorem registry_delay_decode4 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (master authority binding : Array U8 32#usize) (bump : U8) (delay : U64)
    (hm : NonzeroBytes18 master) (ha : NonzeroBytes18 authority) (hb : NonzeroBytes18 binding) :
    decode_verifier_registry_v1 (Array.to_slice (registryImage4 master authority binding bump delay)) =
      .ok (if delay = 0#u64 then .Err PoolV1VerifierRegistryFormatError.InvalidActivationDelay
        else .Ok (RegistryDelay4 master authority binding bump delay)) := by
  obtain ⟨magic,version,flags,bumpRead,reserved,tail,masterRead,authorityRead,bindingRead,generationRead,delayRead⟩ :=
    registry_parts4 master authority binding bump delay
  have valid := registry_delay_result4 master authority binding bump delay hm ha hb
  unfold decode_verifier_registry_v1
  simp only [array_len12,POOL_V1_VERIFIER_REGISTRY_BYTES,bind_ok,bne_self_eq_false,Bool.false_eq_true,ite_false,
    magic,compare_self3 row,version,POOL_V1_VERIFIER_REGISTRY_VERSION,reserved,tail,
    flags,bumpRead,masterRead,authorityRead,bindingRead,generationRead,delayRead,
    copy_array_slice10,core.result.Result.unwrap,u64_bytes_roundtrip,lift,bind_ok]
  simp only [RegistryDelay4] at valid
  rw [valid]
  split <;> simp_all [RegistryDelay4,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_tc_eq]

theorem registry_decodable_largest_domain4 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (master authority binding : Array U8 32#usize) (bump : U8) (delay : U64)
    (hm : NonzeroBytes18 master) (ha : NonzeroBytes18 authority) (hb : NonzeroBytes18 binding) :
    (∃ image : Array U8 128#usize, decode_verifier_registry_v1 (Array.to_slice image) =
      .ok (.Ok (RegistryDelay4 master authority binding bump delay))) ↔ delay ≠ 0#u64 := by
  constructor
  · rintro ⟨image,decoded⟩
    exact (registry_largest_domain4 _ _ _ _ _ hm ha hb).mp (registry_decode_valid4 _ _ decoded)
  · intro nonzero
    exact ⟨_,by simpa only [if_neg nonzero] using registry_delay_decode4 row master authority binding bump delay hm ha hb⟩

#print axioms registry_delay_decode4
#print axioms registry_decodable_largest_domain4
end AspisRefine.PoolHash4
end

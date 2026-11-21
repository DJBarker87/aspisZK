import AspisWithdrawRegistry21

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix21 AspisRefine.PoolHash3
open aspis_statement.pool_v1.verifier_registry

theorem registry_decode_valid4 (bytes : Slice U8) (registry : RegistryValue21)
    (h : decode_verifier_registry_v1 bytes = .ok (.Ok registry)) :
    validate_verifier_registry_v1 registry = .ok (.Ok ()) := by
  unfold decode_verifier_registry_v1 at h
  dsimp only at h
  split at h
  · simp at h
  · pool_take
    pool_reject_true
    pool_take
    split at h
    · simp at h
    · pool_take
      split at h
      · simp at h
      · pool_take
        pool_reject_true
        iterate 19 pool_take
        obtain ⟨res,hvalid,h⟩ := bind_ok_inv _ _ _ h
        cases res with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        | Ok u =>
          cases u
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
          cases core.result.Result.Ok.inj (Result.ok_injective h)
          exact hvalid

theorem registry_zero_delay_rejects4 (master authority binding : Array U8 32#usize) (bump : U8)
    (hm : NonzeroBytes18 master) (ha : NonzeroBytes18 authority) (hb : NonzeroBytes18 binding) :
    validate_verifier_registry_v1 (Registry21 master authority binding bump) =
      .ok (.Err PoolV1VerifierRegistryFormatError.InvalidActivationDelay) := by
  have and0 (x : U8) : (0#u8 &&& x) = 0#u8 := by apply UScalar.eq_of_val_eq; simp
  have paused : POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED = .ok 1#u8 := by
    unfold POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED
    rfl
  have immutable : POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE = .ok 2#u8 := by
    unfold POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE
    rfl
  unfold validate_verifier_registry_v1
  simp [Registry21,required_binding_is_zero,nonzero_compare3 _ hm,nonzero_compare3 _ ha,
    nonzero_compare3 _ hb,VerifierRegistryV1.is_immutable,and0,
    POOL_V1_VERIFIER_REGISTRY_FLAGS_MASK,paused,immutable,
    lift,bind_ok,bind_tc_eq]

theorem registry_images_false4 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) :
    ¬ RegistryImagesGoal21 := by
  intro target
  have nz : NonzeroBytes18 OneBytes18 := by simp [NonzeroBytes18,OneBytes18,Array.make_val]
  obtain ⟨ri,ei,decoded,_⟩ := target row OneBytes18 OneBytes18 OneBytes18 OneBytes18 OneBytes18 OneBytes18
    0#u8 0#u8 (by
      intro b hb
      have eq : b = OneBytes18 := by
        simpa only [List.mem_cons,List.not_mem_nil,or_false,or_self] using hb
      rw [eq]
      exact nz)
  have valid := registry_decode_valid4 _ _ decoded
  rw [registry_zero_delay_rejects4 _ _ _ _ nz nz nz] at valid
  cases Result.ok_injective valid

#print axioms registry_decode_valid4
#print axioms registry_zero_delay_rejects4
#print axioms registry_images_false4
end AspisRefine.PoolHash4
end

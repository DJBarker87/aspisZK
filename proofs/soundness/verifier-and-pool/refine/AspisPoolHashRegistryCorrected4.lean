import AspisPoolHashRegistryEntryImage4

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18 AspisRefine.BorrowFix21
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.verifier_registry

theorem registry_entry_valid4 (master verifier profile release binding : Array U8 32#usize) (bump : U8)
    (nonzero : ∀ b ∈ [master,verifier,profile,release,binding], NonzeroBytes18 b) :
    validate_verifier_registry_entry_v1 (RegistryEntry21 master verifier profile release binding bump) = .ok (.Ok ()) := by
  have hm := nonzero master (by simp)
  have hv := nonzero verifier (by simp)
  have hp := nonzero profile (by simp)
  have hr := nonzero release (by simp)
  have hb := nonzero binding (by simp)
  unfold validate_verifier_registry_entry_v1
  simp [RegistryEntry21,required_binding_is_zero,nonzero_compare3 _ hm,nonzero_compare3 _ hv,
    nonzero_compare3 _ hp,nonzero_compare3 _ hr,nonzero_compare3 _ hb,
    VerifierRegistryEntryV1.has_no_retirement_slot,POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,lift,bind_ok]

theorem registry_entry_decode4 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (master verifier profile release binding : Array U8 32#usize) (bump : U8)
    (nonzero : ∀ b ∈ [master,verifier,profile,release,binding], NonzeroBytes18 b) :
    decode_verifier_registry_entry_v1 (Array.to_slice (registryEntryImage4 master verifier profile release binding bump)) =
      .ok (.Ok (RegistryEntry21 master verifier profile release binding bump)) := by
  obtain ⟨magic,version,status,statement,bumpRead,reserved,masterRead,verifierRead,profileRead,releaseRead,activationRead,retirementRead,bindingRead⟩ :=
    registry_entry_parts4 master verifier profile release binding bump
  have valid := registry_entry_valid4 master verifier profile release binding bump nonzero
  have active : VerifierEntryStatusV1.Insts.CoreConvertTryFromU8PoolV1VerifierRegistryFormatError.try_from 1#u8 = .ok (.Ok .Active) := by
    unfold VerifierEntryStatusV1.Insts.CoreConvertTryFromU8PoolV1VerifierRegistryFormatError.try_from
    rfl
  unfold decode_verifier_registry_entry_v1
  simp only [array_len12,POOL_V1_VERIFIER_ENTRY_BYTES,bind_ok,bne_self_eq_false,Bool.false_eq_true,ite_false,
    magic,compare_self3 row,version,POOL_V1_VERIFIER_ENTRY_VERSION,status,active,
    statement,bumpRead,reserved,masterRead,verifierRead,profileRead,releaseRead,
    activationRead,retirementRead,bindingRead,copy_array_slice10,core.result.Result.unwrap,
    u64_bytes_roundtrip,lift,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  simp only [RegistryEntry21] at valid
  rw [valid]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,RegistryEntry21]

/-- The corrected two-image target has exactly the nonzero-delay domain. -/
theorem registry_images_largest_domain4 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (master verifier authority binding profile release : Array U8 32#usize) (rb eb : U8) (delay : U64)
    (nonzero : ∀ b ∈ [master,verifier,authority,binding,profile,release], NonzeroBytes18 b) :
    (∃ (ri : Array U8 128#usize) (ei : Array U8 192#usize),
      decode_verifier_registry_v1 (Array.to_slice ri) = .ok (.Ok (RegistryDelay4 master authority binding rb delay)) ∧
      decode_verifier_registry_entry_v1 (Array.to_slice ei) = .ok (.Ok (RegistryEntry21 master verifier profile release binding eb))) ↔
      delay ≠ 0#u64 := by
  have hm := nonzero master (by simp)
  have ha := nonzero authority (by simp)
  have hb := nonzero binding (by simp)
  constructor
  · rintro ⟨ri,ei,decoded,_⟩
    exact (registry_decodable_largest_domain4 row master authority binding rb delay hm ha hb).mp ⟨ri,decoded⟩
  · intro positive
    obtain ⟨ri,decoded⟩ := (registry_decodable_largest_domain4 row master authority binding rb delay hm ha hb).mpr positive
    exact ⟨ri,_,decoded,registry_entry_decode4 row master verifier profile release binding eb (by
      intro b member
      apply nonzero
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
      tauto)⟩

#print axioms registry_entry_valid4
#print axioms registry_entry_decode4
#print axioms registry_images_largest_domain4
end AspisRefine.PoolHash4
end

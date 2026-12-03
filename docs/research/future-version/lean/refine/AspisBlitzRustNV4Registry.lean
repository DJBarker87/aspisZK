import AspisBlitzRustNV4Acct1

/-! Part 3 (JOB nv4a): `r1_pool_adapter.owned.authenticate_release_registry_v1` on abstract
`d : HonestSpend.Data`, with `minimum_activation_delay_slots := 1#u64` and both registry
decoders (`decode_verifier_registry_v1`, `decode_verifier_registry_entry_v1`) discharged via
`AspisBlitzRustNV3Codec2Reg`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.verifier_registry
open aspis_statement.pool_v1.format
attribute [local instance] Classical.propDecidable

private theorem byte_array_ne_self_reg {n : Usize} (a : Array U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a a = .ok false := by
  simp [core.array.equality.PartialEqArray.ne, byte_array_eq_nv, bind_tc_eq]

private theorem nv_registry_paused_flag :
    POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED = .ok 1#u8 := by
  unfold POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED; rfl

private theorem nv_registry_immutable_flag :
    POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE = .ok 2#u8 := by
  unfold POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE; rfl

theorem nv_verifier_program_bytes_nonzero :
    nvVerifierProgramBytes.val ≠ List.replicate 32 0#u8 := by
  intro h
  have h0 := congrArg (fun l => l[0]?) h
  simp [nvVerifierProgramBytes, bytes32Of, u8Of] at h0

theorem nv_profile_binding_nonzero :
    r1_pool_adapter.PROFILE_BINDING.val ≠ List.replicate 32 0#u8 := by
  intro h
  have h0 := congrArg (fun l => l[0]?) h
  simp [r1_pool_adapter.PROFILE_BINDING] at h0

theorem nv_release_binding_nonzero :
    r1_pool_adapter.RELEASE_BINDING.val ≠ List.replicate 32 0#u8 := by
  intro h
  have h0 := congrArg (fun l => l[0]?) h
  simp [r1_pool_adapter.RELEASE_BINDING] at h0

theorem nv_authenticate_registry_v1_of_dec
    (d : HonestSpend.Data)
    (ckpt lane : Array U8 32#usize)
    (verifier_program pool_program registry_program asset_mint : solana_pubkey.Pubkey)
    (poolId regId : Array U8 32#usize)
    (keys : Fin 7 → solana_pubkey.Pubkey)
    (bMaster bReg bEntry : U8)
    (masterVec regVec entryVec : alloc.vec.Vec U8)
    (hEq : PubkeyEqPositive verifier_program pool_program registry_program keys)
    (hBytes : PubkeyBytesPositiveOf d ckpt lane verifier_program pool_program registry_program
      asset_mint poolId regId keys)
    (hPdaReg : solana_pubkey.Pubkey.create_program_address
      (Array.to_slice (Array.make 3#usize [r1_pool_adapter.VERIFIER_REGISTRY_SEED,
        Array.to_slice (bytes32Of d.pool), Array.to_slice (Array.make 1#usize [bReg])]))
      registry_program = .ok (.Ok (keys 4)))
    (hPdaEntry : solana_pubkey.Pubkey.create_program_address
      (Array.to_slice (Array.make 5#usize [r1_pool_adapter.VERIFIER_ENTRY_SEED,
        Array.to_slice (bytes32Of d.pool), Array.to_slice r1_pool_adapter.PROFILE_BINDING,
        Array.to_slice r1_pool_adapter.RELEASE_BINDING, Array.to_slice (Array.make 1#usize [bEntry])]))
      registry_program = .ok (.Ok (keys 5)))
    (hDecReg : decode_verifier_registry_v1 (alloc.vec.Vec.deref regVec) =
      .ok (.Ok (nvRegistryOf d bReg)))
    (hDecEntry : decode_verifier_registry_entry_v1 (alloc.vec.Vec.deref entryVec) =
      .ok (.Ok (nvRegistryEntryOf d bEntry))) :
    r1_pool_adapter.owned.authenticate_release_registry_v1 verifier_program
      (nvOwnedAccount (keys 1) pool_program (alloc.vec.Vec.len masterVec) masterVec)
      (nvMasterOf d regId bMaster)
      (nvOwnedAccount (keys 4) registry_program (alloc.vec.Vec.len regVec) regVec)
      (nvOwnedAccount (keys 5) registry_program (alloc.vec.Vec.len entryVec) entryVec)
      0#u64 registry_program = .ok (.Ok ()) := by
  have hk4 := hEq.1 4 4; simp only [decide_true] at hk4
  have hk5 := hEq.1 5 5; simp only [decide_true] at hk5
  have hk4ne := pubkey_ne_of_eq_true _ _ hk4
  have hk4ne' : solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.ne (keys 4) (keys 4) = .ok false :=
    pubkey_ne_trait_of_eq_true _ _ hk4
  have hk4ne'' := pubkey_ne_trait_of_eq_true _ _ hk4
  have hk5ne := pubkey_ne_of_eq_true _ _ hk5
  have hk5ne' : solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.ne (keys 5) (keys 5) = .ok false :=
    pubkey_ne_trait_of_eq_true _ _ hk5
  have hk5ne'' := pubkey_ne_trait_of_eq_true _ _ hk5
  have hro5 := nv_require_readonly_account (keys 5) registry_program
    (alloc.vec.Vec.len entryVec) entryVec hEq.2.2.2
  have himm : VerifierRegistryV1.is_immutable (nvRegistryOf d bReg) = .ok true := by
    unfold VerifierRegistryV1.is_immutable nvRegistryOf
    rw [nv_registry_immutable_flag]
    simp only [bind_ok, lift]
    rfl
  have hpaused : VerifierRegistryV1.is_paused (nvRegistryOf d bReg) = .ok false := by
    unfold VerifierRegistryV1.is_paused nvRegistryOf
    rw [nv_registry_paused_flag]
    simp only [bind_ok, lift]
    rfl
  have hact : VerifierRegistryEntryV1.is_active_at (nvRegistryEntryOf d bEntry) 0#u64 =
      .ok true := by
    unfold VerifierRegistryEntryV1.is_active_at VerifierRegistryEntryV1.has_no_retirement_slot
      nvRegistryEntryOf
    simp only [VerifierEntryStatusV1.Insts.CoreCmpPartialEqVerifierEntryStatusV1.eq,
      VerifierEntryStatusV1.read_discriminant, POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
      bind_tc_eq, bind_ok, lift, beq_self_eq_true, decide_true, le_refl, ↓reduceIte]
  unfold r1_pool_adapter.owned.authenticate_release_registry_v1
  rw [hro5]
  simp! only [r1_pool_adapter.owned.OwnedAccount.data, r1_pool_adapter.owned.OwnedAccount.impl.key,
    nvOwnedAccount, hDecReg, hDecEntry, himm, hpaused, hact,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, lift,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  simp! only [nvMasterOf, nvMasterIdentityOf, nvRegistryOf, nvRegistryEntryOf,
    hPdaReg, hPdaEntry,
    hBytes.2.2.2.1, hBytes.2.2.2.2.2.1, hBytes.2.2.2.2.2.2.2.2.1,
    hk4ne, hk4ne', hk4ne'', hk5ne, hk5ne', hk5ne'', byte_array_ne_self_reg,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, lift,
    bne_self_eq_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
    ite_false, ite_true, eq_self_iff_true, ↓reduceIte]

theorem nv_authenticate_registry_v1
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (d : HonestSpend.Data)
    (ckpt lane : Array U8 32#usize)
    (hpool : (bytes32Of d.pool).val ≠ List.replicate 32 0#u8)
    (verifier_program pool_program registry_program asset_mint : solana_pubkey.Pubkey)
    (poolId regId : Array U8 32#usize)
    (keys : Fin 7 → solana_pubkey.Pubkey)
    (bMaster bReg bEntry : U8)
    (masterVec : alloc.vec.Vec U8)
    (hEq : PubkeyEqPositive verifier_program pool_program registry_program keys)
    (hBytes : PubkeyBytesPositiveOf d ckpt lane verifier_program pool_program registry_program
      asset_mint poolId regId keys)
    (hPdaReg : solana_pubkey.Pubkey.create_program_address
      (Array.to_slice (Array.make 3#usize [r1_pool_adapter.VERIFIER_REGISTRY_SEED,
        Array.to_slice (bytes32Of d.pool), Array.to_slice (Array.make 1#usize [bReg])]))
      registry_program = .ok (.Ok (keys 4)))
    (hPdaEntry : solana_pubkey.Pubkey.create_program_address
      (Array.to_slice (Array.make 5#usize [r1_pool_adapter.VERIFIER_ENTRY_SEED,
        Array.to_slice (bytes32Of d.pool), Array.to_slice r1_pool_adapter.PROFILE_BINDING,
        Array.to_slice r1_pool_adapter.RELEASE_BINDING, Array.to_slice (Array.make 1#usize [bEntry])]))
      registry_program = .ok (.Ok (keys 5))) :
    r1_pool_adapter.owned.authenticate_release_registry_v1 verifier_program
      (nvOwnedAccount (keys 1) pool_program (alloc.vec.Vec.len masterVec) masterVec)
      (nvMasterOf d regId bMaster)
      (nvOwnedAccount (keys 4) registry_program
        (alloc.vec.Vec.len (nvRegistryVec (bytes32Of d.pool) r1_pool_adapter.AUDIT_POLICY_BINDING bReg))
        (nvRegistryVec (bytes32Of d.pool) r1_pool_adapter.AUDIT_POLICY_BINDING bReg))
      (nvOwnedAccount (keys 5) registry_program
        (alloc.vec.Vec.len (nvRegistryEntryVec (bytes32Of d.pool) nvVerifierProgramBytes
          r1_pool_adapter.PROFILE_BINDING r1_pool_adapter.RELEASE_BINDING
          r1_pool_adapter.AUDIT_POLICY_BINDING bEntry))
        (nvRegistryEntryVec (bytes32Of d.pool) nvVerifierProgramBytes
          r1_pool_adapter.PROFILE_BINDING r1_pool_adapter.RELEASE_BINDING
          r1_pool_adapter.AUDIT_POLICY_BINDING bEntry))
      0#u64 registry_program = .ok (.Ok ()) :=
  nv_authenticate_registry_v1_of_dec d ckpt lane verifier_program pool_program registry_program asset_mint
    poolId regId keys bMaster bReg bEntry masterVec
    (nvRegistryVec (bytes32Of d.pool) r1_pool_adapter.AUDIT_POLICY_BINDING bReg)
    (nvRegistryEntryVec (bytes32Of d.pool) nvVerifierProgramBytes
      r1_pool_adapter.PROFILE_BINDING r1_pool_adapter.RELEASE_BINDING
      r1_pool_adapter.AUDIT_POLICY_BINDING bEntry)
    hEq hBytes hPdaReg hPdaEntry
    (nv_decode_verifier_registry_v1 ContractNe (bytes32Of d.pool)
      r1_pool_adapter.AUDIT_POLICY_BINDING bReg hpool nv_audit_policy_binding_nonzero)
    (nv_decode_verifier_registry_entry_v1 ContractNe (bytes32Of d.pool) nvVerifierProgramBytes
      r1_pool_adapter.PROFILE_BINDING r1_pool_adapter.RELEASE_BINDING
      r1_pool_adapter.AUDIT_POLICY_BINDING bEntry
      hpool nv_verifier_program_bytes_nonzero nv_profile_binding_nonzero
      nv_release_binding_nonzero nv_audit_policy_binding_nonzero)

#check @nv_authenticate_registry_v1_of_dec
#check @nv_authenticate_registry_v1
#print axioms nv_authenticate_registry_v1_of_dec
#print axioms nv_authenticate_registry_v1
end AspisBlitzRustNV
end

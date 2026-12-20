import E2EPortHL5SatPrim

/-! The zero-byte native vault branch of the staged initializer. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5.Sat
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Faithful31
open AspisE2E.PortH.G3 AspisE2E.PortH.M1 AspisE2E.F16Audit

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def vaultSeeds (masterBytes : Slice U8) (bump : U8) : Signer :=
  (Array.make 3#usize [vault.POOL_V1_NATIVE_VAULT_SEED, masterBytes,
    (Array.make 1#usize [bump]).to_slice]).to_slice

def vaultCopy (pool : PK) (funding : U64) : account_write.AccountCopyV1 :=
  ⟨pool, funding, emptyVecU8⟩

/-- Select the fresh vault from the actual planner for a writable, unsigned,
non-executable canonical address backed by empty System data. -/
theorem fresh_vault_plan {sys pool master : PK} {pa va sy : AI} {rent : solana_rent.Rent} {bump : U8}
    (p : Payer sys pa sy)
    (addr : vault.pool_v1_native_vault_address pool master = .ok (va.key, bump))
    (wr : va.is_writable = true) (sig : va.is_signer = false) (ex : va.executable = false)
    (own : va.owner = sys) (emptyData : solana_account_info.AccountInfo.data_is_empty va = .ok true) :
    processor.plan_native_vault_initialization pool master va rent = .ok (.Ok .CreateAndInitialize) := by
  have eq := p.eqRow
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eq
  simp [processor.plan_native_vault_initialization, addr, wr, sig, ex, own, emptyData, p.id, eq,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, Aeneas.Std.uncurry, bind_ok]

theorem vault_funding (minimum : U64) :
    let funding := core.cmp.impls.OrdU64.max minimum 1#u64
    1 ≤ funding.val ∧ minimum.val ≤ funding.val := by
  unfold core.cmp.impls.OrdU64.max
  split <;> scalar_tac

private theorem emptyVec_check : alloc.vec.Vec.is_empty emptyVecU8 = .ok true := by
  simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, emptyVecU8, alloc.vec.Vec.from_val]

/-- Follow the native vault source branch from the fresh account planner
result through the signed create and the full copy check. The amount is
the rent floor with a minimum of one, even though the data size is zero. -/
theorem fresh_vault_call {sys pool master : PK} {pa va sy : AI}
    {rent : solana_rent.Rent} {bump : U8} {masterBytes : Slice U8} {minimum : U64}
    {ix : solana_instruction.Instruction}
    (p : Payer sys pa sy)
    (addr : vault.pool_v1_native_vault_address pool master = .ok (va.key, bump))
    (wr : va.is_writable = true) (sig : va.is_signer = false) (ex : va.executable = false)
    (own : va.owner = sys) (emptyData : solana_account_info.AccountInfo.data_is_empty va = .ok true)
    (zero : solana_account_info.AccountInfo.impl.lamports va = .ok 0#u64)
    (href : solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master = .ok masterBytes)
    (hRent : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
    (hmin : solana_rent.Rent.minimum_balance rent 0#usize = .ok minimum)
    (hpa : Clones pa) (hva : Clones va) (hsy : Clones sy)
    (build : solana_system_interface.instruction.create_account pa.key va.key
      (core.cmp.impls.OrdU64.max minimum 1#u64) 0#u64 pool = .ok ix)
    (readback : account_write.invoke_signed_copy_owner_and_account_v1 ix (accountArgs pa va sy)
      (seedArgs (vaultSeeds masterBytes bump)) 0#usize 1#usize =
        .ok (.Ok (sys, vaultCopy pool (core.cmp.impls.OrdU64.max minimum 1#u64))))
    (L : List (CallRecord RS)) :
    processor.initialize_native_vault_account (logged solana) ((), L) pool master va pa sys sy
      .CreateAndInitialize rent =
        .ok (.Ok (), ((), L ++ [.invoke_signed_copy_owner_and_account_v1 () () ix
          (accountArgs pa va sy) (seedArgs (vaultSeeds masterBytes bump)) 0#usize 1#usize
          (.Ok (sys, vaultCopy pool (core.cmp.impls.OrdU64.max minimum 1#u64)))])) := by
  have ham := fresh_amount p ⟨minimum, hmin, rfl⟩ own emptyData zero
  obtain ⟨bp, hpa⟩ := hpa
  obtain ⟨bv, hva⟩ := hva
  obtain ⟨bs, hsy⟩ := hsy
  have hcall := invoke_copy readback L
  have cast0 : UScalar.cast UScalarTy.U64 0#usize = 0#u64 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    rfl
  have hcreate :
      processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana)
        ((), L) pa sys va sy 0#usize pool (vaultSeeds masterBytes bump) =
        .ok (.Ok (sys, vaultCopy pool (core.cmp.impls.OrdU64.max minimum 1#u64)),
          ((), L ++ [.invoke_signed_copy_owner_and_account_v1 () () ix
            (accountArgs pa va sy) (seedArgs (vaultSeeds masterBytes bump)) 0#usize 1#usize
            (.Ok (sys, vaultCopy pool (core.cmp.impls.OrdU64.max minimum 1#u64)))])) := by
    unfold processor.create_or_allocate_pda_copy_owner_and_account_v1
    simp only [hRent, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, ham, hpa, hva, hsy,
      Aeneas.Std.uncurry, ↓reduceIte, lift, cast0, build]
    exact hcall
  have eq := p.eqRow
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eq
  have hprep : processor.VaultPreparationV1.Insts.CoreCmpPartialEqVaultPreparationV1.eq
      .CreateAndInitialize .InitializedEmpty = .ok false := by
    simp [processor.VaultPreparationV1.Insts.CoreCmpPartialEqVaultPreparationV1.eq,
      processor.VaultPreparationV1.read_discriminant]
  unfold vaultSeeds at hcreate ⊢
  unfold processor.initialize_native_vault_account
  simp only [hprep, bind_ok, addr, Aeneas.Std.uncurry, href, lift,
    hcreate, core.result.Result.Insts.CoreOpsTry.branch]
  simp [processor.require_initialized_native_vault_copy_v1, addr, eq, wr, sig, ex, hmin,
    vaultCopy, emptyVec_check, core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, Aeneas.Std.uncurry, bind_ok]

#print axioms fresh_vault_plan
#print axioms vault_funding
#print axioms fresh_vault_call
end AspisE2E.PortH.L5.Sat

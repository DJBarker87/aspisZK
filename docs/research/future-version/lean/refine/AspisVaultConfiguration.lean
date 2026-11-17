import AspisPoolWithdrawalDelta

namespace AspisRefine.Pool.VaultConfig
open Aeneas Aeneas.Std AspisX2

/-- Configuration decoded by the pinned legacy-token parser. -/
def Clean (t : vault.LegacyTokenAccountV1) : Prop :=
  t.has_delegate = false ∧ t.delegated_amount = 0#u64 ∧
  t.has_close_authority = false ∧ t.is_native = false

private theorem bool_false (b : Bool) (h : ¬ b = true) : b = false := by
  cases b <;> simp_all

private theorem u64_zero (x : U64) (h : ¬ (x != 0#u64) = true) : x = 0#u64 := by
  simpa only [bne_iff_ne, not_not] using h

/-- The copied post-CPI check establishes the configuration; no Token-program
initialization semantics are presumed to obtain this returned-copy fact. -/
theorem checked_copy
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program pool mint : solana_pubkey.Pubkey)
    (account : solana_account_info.AccountInfo) (copy : account_write.AccountCopyV1)
    (h : processor.require_initialized_empty_vault_copy_v1 program pool mint account copy = .ok (.Ok ())) :
    ∃ token canonical tokenProgram authority vaultBump authorityBump,
      vault.parse_legacy_token_account_v1 copy.copied_data.deref = .ok (.Ok token) ∧
      vault.pool_v1_vault_token_account_address program pool = .ok (canonical,vaultBump) ∧
      vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok tokenProgram ∧
      vault.pool_v1_vault_authority_address program pool = .ok (authority,authorityBump) ∧
      account.key = canonical ∧ copy.copied_owner = tokenProgram ∧
      token.mint = mint ∧ token.authority = authority ∧ token.amount = 0#u64 ∧ Clean token := by
  unfold processor.require_initialized_empty_vault_copy_v1 at h
  accepted_steps h
  all_goals
    refine ⟨_,_,_,_,_,_,by assumption,by assumption,by assumption,by assumption,
      key_eq_of_ne_false eqContract _ _ (by assumption),
      key_eq_of_ne_false eqContract _ _ (by assumption),
      key_eq_of_ne_false eqContract _ _ (by assumption),
      key_eq_of_ne_false eqContract _ _ (by assumption),?_,?_,?_,?_,?_⟩
    all_goals first | exact bool_false _ (by assumption) | exact u64_zero _ (by assumption)

/-- The existing-account route establishes the same fields on the borrowed
image. The borrow-to-physical-state correspondence remains a runtime boundary. -/
theorem checked_existing
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program pool mint : solana_pubkey.Pubkey)
    (account : solana_account_info.AccountInfo)
    (h : processor.require_initialized_empty_vault program pool mint account = .ok (.Ok ())) :
    ∃ bytes token canonical tokenProgram authority vaultBump authorityBump,
      vault.parse_legacy_token_account_v1 bytes = .ok (.Ok token) ∧
      vault.pool_v1_vault_token_account_address program pool = .ok (canonical,vaultBump) ∧
      vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok tokenProgram ∧
      vault.pool_v1_vault_authority_address program pool = .ok (authority,authorityBump) ∧
      account.key = canonical ∧ account.owner = tokenProgram ∧
      token.mint = mint ∧ token.authority = authority ∧ token.amount = 0#u64 ∧ Clean token := by
  unfold processor.require_initialized_empty_vault at h
  accepted_steps h
  all_goals
    refine ⟨_,_,_,_,_,_,_,by assumption,by assumption,by assumption,by assumption,
      key_eq_of_ne_false eqContract _ _ (by assumption),
      key_eq_of_ne_false eqContract _ _ (by assumption),
      key_eq_of_ne_false eqContract _ _ (by assumption),
      key_eq_of_ne_false eqContract _ _ (by assumption),?_,?_,?_,?_,?_⟩
    all_goals first | exact bool_false _ (by assumption) | exact u64_zero _ (by assumption)

private theorem create_preparation_eq :
    processor.VaultPreparationV1.Insts.CoreCmpPartialEqVaultPreparationV1.eq
      .CreateAndInitialize .InitializedEmpty = .ok false := by
  unfold processor.VaultPreparationV1.Insts.CoreCmpPartialEqVaultPreparationV1.eq
    processor.VaultPreparationV1.read_discriminant
  apply congrArg Result.ok
  apply decide_eq_false_iff_not.mpr
  scalar_tac

/-- The newly created route must pass the copied post-CPI validator. -/
theorem new_initialization_checked {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r out : R) (program pool : solana_pubkey.Pubkey)
    (mint account token payer system : solana_account_info.AccountInfo)
    (payerOwner : solana_pubkey.Pubkey)
    (h : processor.initialize_vault_account inst r program pool mint account token payer payerOwner system
      .CreateAndInitialize = .ok (.Ok (),out)) :
    ∃ copy, processor.require_initialized_empty_vault_copy_v1 program pool mint.key account copy =
      .ok (.Ok ()) := by
  unfold processor.initialize_vault_account at h
  rw [create_preparation_eq] at h
  simp only [bind_ok, Bool.false_eq_true, ite_false, core.convert.FromSame.from, Aeneas.Std.lift] at h
  accepted_steps h
  all_goals
    have he := Result.ok_injective h
    cases he
    first
    | exact ⟨_,by assumption⟩
    | (simp only [bind_tc_eq,bind_ok] at *
       have bad : ∃ e, (core.result.Result.Err e : core.result.Result Unit solana_program_error.ProgramError) = .Ok () :=
         ⟨_,Result.ok_injective (by assumption)⟩
       obtain ⟨e,bad⟩ := bad
       cases bad)

/-- Existing canonical accounts are validated, rather than recreated. -/
theorem existing_plan_checked (program pool mint : solana_pubkey.Pubkey)
    (account : solana_account_info.AccountInfo)
    (h : processor.plan_vault_initialization program pool mint account =
      .ok (.Ok .InitializedEmpty)) :
    processor.require_initialized_empty_vault program pool mint account = .ok (.Ok ()) := by
  unfold processor.plan_vault_initialization at h
  accepted_steps h
  all_goals assumption

/-- This is a genuine no-CPI branch for every runtime, including logging runtimes. -/
theorem existing_initialization_no_calls {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r : R) (program pool : solana_pubkey.Pubkey)
    (mint account token payer system : solana_account_info.AccountInfo)
    (payerOwner : solana_pubkey.Pubkey) :
    processor.initialize_vault_account inst r program pool mint account token payer payerOwner system
      .InitializedEmpty = .ok (.Ok (),r) := by
  unfold processor.initialize_vault_account
    processor.VaultPreparationV1.Insts.CoreCmpPartialEqVaultPreparationV1.eq
  simp [processor.VaultPreparationV1.read_discriminant]

#check @checked_existing
#print axioms checked_existing
#check @new_initialization_checked
#print axioms new_initialization_checked
#check @checked_copy
#print axioms checked_copy
#check @existing_plan_checked
#print axioms existing_plan_checked
#check @existing_initialization_no_calls
#print axioms existing_initialization_no_calls
end AspisRefine.Pool.VaultConfig

import AspisStateRawCpiHelpers8
noncomputable section
namespace AspisRefine.State.RawCpi8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28 Combined30 Faithful31
open AspisRefine.Pool.VaultConfig
theorem safe_processor_initialize_vault_account {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (program_id : solana_pubkey.Pubkey) (pool : solana_pubkey.Pubkey) (mint : solana_account_info.AccountInfo) (vault_account : solana_account_info.AccountInfo) (token_program : solana_account_info.AccountInfo) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (system_program_account : solana_account_info.AccountInfo) (preparation : processor.VaultPreparationV1) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.initialize_vault_account (logged inst) runtime program_id pool mint vault_account token_program payer payer_owner system_program_account preparation = .ok (answer,final))
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (apart : vault_account.key ≠ key) (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold processor.initialize_vault_account at h
  simp only [metas.1,metas.2,Aeneas.Std.lift,bind_ok] at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8
       all_goals
         apply Or.inr
         intro hw
         apply apart
         simpa [instructionWritable,alloc.slice.Slice.into_vec,Array.to_slice,Array.make] using hw)
    | (handler_good8
       all_goals
         apply Or.inr
         intro hw
         apply apart
         simpa [instructionWritable,alloc.slice.Slice.into_vec,Array.to_slice,Array.make] using hw)

#check @safe_processor_initialize_vault_account
#print axioms safe_processor_initialize_vault_account

theorem safe_pair_forest_create_initialize_accounts_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1) (runtime : R × List (CallRecord R)) (answer : core.result.Result pair_forest.InitializeCreatedV1
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_initialize_accounts_v1 (logged inst) program_id accounts plan runtime = .ok (answer,final))
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (apart : ∀ account, Slice.index_usize accounts 10#usize = .ok account → account.key ≠ key)
    (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold pair_forest.create_initialize_accounts_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he
       repeat' first | assumption | source_chain8 | system_good8 | exact metas | (apply apart; simpa only [pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX] using (by assumption : Slice.index_usize accounts pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX = .ok _)))
    | (repeat' first | assumption | source_chain8 | system_good8 | exact metas | (apply apart; simpa only [pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX] using (by assumption : Slice.index_usize accounts pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX = .ok _)))

#check @safe_pair_forest_create_initialize_accounts_v1
#print axioms safe_pair_forest_create_initialize_accounts_v1


end AspisRefine.State.RawCpi8
end

import AspisVaultSystemCalls
import AspisVaultTransferPlans

namespace AspisRefine.Pool.VaultConfig
open Aeneas Aeneas.Std AspisX2 Logged28

macro "token_good" : tactic => `(tactic|
  first
  | (apply init_bytes_safe <;> first
      | assumption
      | exact Or.inr (by unfold processor.SPL_TOKEN_INITIALIZE_ACCOUNT3_DISCRIMINANT; rfl))
  | solve_by_elim (maxDepth := 2) [deposit_plan_safe,withdrawal_identity_safe,checked_transfer_safe]
  | (apply_assumption <;> rfl))

macro "vault_handler_good" : tactic => `(tactic|
  (repeat' first | assumption | source_chain | system_good | token_good))

theorem safe_processor_initialize_vault_account {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (program_id : solana_pubkey.Pubkey) (pool : solana_pubkey.Pubkey) (mint : solana_account_info.AccountInfo) (vault_account : solana_account_info.AccountInfo) (token_program : solana_account_info.AccountInfo) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (system_program_account : solana_account_info.AccountInfo) (preparation : processor.VaultPreparationV1) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.initialize_vault_account (logged inst) runtime program_id pool mint vault_account token_program payer payer_owner system_program_account preparation = .ok (answer,final))
    (hi : GoodLog runtime)  : GoodLog final := by
  unfold processor.initialize_vault_account at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; vault_handler_good)
    | vault_handler_good

#check @safe_processor_initialize_vault_account
#print axioms safe_processor_initialize_vault_account

theorem safe_pair_forest_create_initialize_lane_if_needed_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1) (lane : Std.Usize) (payer_owner_after_creation : Option solana_pubkey.Pubkey) (runtime : R × List (CallRecord R)) (answer : core.result.Result ((Option solana_pubkey.Pubkey) × (Option
    account_write.AccountCopyV1)) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan lane payer_owner_after_creation runtime = .ok (answer,final))
    (hi : GoodLog runtime)  : GoodLog final := by
  unfold pair_forest.create_initialize_lane_if_needed_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; vault_handler_good)
    | vault_handler_good

#check @safe_pair_forest_create_initialize_lane_if_needed_v1
#print axioms safe_pair_forest_create_initialize_lane_if_needed_v1

end AspisRefine.Pool.VaultConfig

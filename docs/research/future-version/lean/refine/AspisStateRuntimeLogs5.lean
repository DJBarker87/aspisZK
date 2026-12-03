import AspisCombinedLog30

/-! Status: target not yet established. Computed source logs, not a physical endpoint assertion. -/
namespace AspisRefine.State.Log5
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
noncomputable section

theorem processor_create_or_allocate_pda_copy_owner_and_account_v1_simulation
  {R : Type _}
  (PoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (runtime : R)
  (payer : solana_account_info.AccountInfo)
  (payer_owner : solana_pubkey.Pubkey)
  (account : solana_account_info.AccountInfo)
  (system_program_account : solana_account_info.AccountInfo)
  (exact_bytes : Std.Usize)
  (owner : solana_pubkey.Pubkey)
  (signer_seeds : Slice (Slice Std.U8)) (log : List (CallRecord R)) :
  Projects eraseState
    (processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged PoolCpiRuntimeV1Inst) (runtime,log) payer payer_owner account system_program_account exact_bytes owner signer_seeds)
    (processor.create_or_allocate_pda_copy_owner_and_account_v1 PoolCpiRuntimeV1Inst runtime payer payer_owner account system_program_account exact_bytes owner signer_seeds) := by
  unfold processor.create_or_allocate_pda_copy_owner_and_account_v1
  project_eval

#check @processor_create_or_allocate_pda_copy_owner_and_account_v1_simulation
#print axioms processor_create_or_allocate_pda_copy_owner_and_account_v1_simulation

theorem pair_forest_create_initialize_lane_if_needed_v1_simulation
  {R : Type _}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (plan : pair_forest.InitializePlanV1)
  (lane : Std.Usize)
  (payer_owner_after_creation : Option solana_pubkey.Pubkey)
  (runtime : R) (log : List (CallRecord R)) :
  Projects eraseState
    (pair_forest.create_initialize_lane_if_needed_v1 (logged processorPoolCpiRuntimeV1Inst) program_id accounts plan lane payer_owner_after_creation (runtime,log))
    (pair_forest.create_initialize_lane_if_needed_v1 processorPoolCpiRuntimeV1Inst program_id accounts plan lane payer_owner_after_creation runtime) := by
  unfold pair_forest.create_initialize_lane_if_needed_v1
  project_eval
  all_goals first
  | exact processor_create_or_allocate_pda_copy_owner_and_account_v1_simulation _ _ _ _ _ _ _ _ _ _

#check @pair_forest_create_initialize_lane_if_needed_v1_simulation
#print axioms pair_forest_create_initialize_lane_if_needed_v1_simulation

theorem processor_create_or_allocate_pda_v1_simulation
  {R : Type _}
  (PoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (runtime : R)
  (payer : solana_account_info.AccountInfo)
  (payer_owner : solana_pubkey.Pubkey)
  (account : solana_account_info.AccountInfo)
  (system_program_account : solana_account_info.AccountInfo)
  (exact_bytes : Std.Usize)
  (owner : solana_pubkey.Pubkey)
  (signer_seeds : Slice (Slice Std.U8)) (log : List (CallRecord R)) :
  Projects eraseState
    (processor.create_or_allocate_pda_v1 (logged PoolCpiRuntimeV1Inst) (runtime,log) payer payer_owner account system_program_account exact_bytes owner signer_seeds)
    (processor.create_or_allocate_pda_v1 PoolCpiRuntimeV1Inst runtime payer payer_owner account system_program_account exact_bytes owner signer_seeds) := by
  unfold processor.create_or_allocate_pda_v1
  project_eval

#check @processor_create_or_allocate_pda_v1_simulation
#print axioms processor_create_or_allocate_pda_v1_simulation

theorem processor_initialize_vault_account_simulation
  {R : Type _}
  (PoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (runtime : R)
  (program_id : solana_pubkey.Pubkey)
  (pool : solana_pubkey.Pubkey)
  (mint : solana_account_info.AccountInfo)
  (vault_account : solana_account_info.AccountInfo)
  (token_program : solana_account_info.AccountInfo)
  (payer : solana_account_info.AccountInfo)
  (payer_owner : solana_pubkey.Pubkey)
  (system_program_account : solana_account_info.AccountInfo)
  (preparation : processor.VaultPreparationV1) (log : List (CallRecord R)) :
  Projects eraseState
    (processor.initialize_vault_account (logged PoolCpiRuntimeV1Inst) (runtime,log) program_id pool mint vault_account token_program payer payer_owner system_program_account preparation)
    (processor.initialize_vault_account PoolCpiRuntimeV1Inst runtime program_id pool mint vault_account token_program payer payer_owner system_program_account preparation) := by
  unfold processor.initialize_vault_account
  project_eval
  all_goals first
  | exact processor_create_or_allocate_pda_copy_owner_and_account_v1_simulation _ _ _ _ _ _ _ _ _ _
  | exact processor_create_or_allocate_pda_v1_simulation _ _ _ _ _ _ _ _ _ _

#check @processor_initialize_vault_account_simulation
#print axioms processor_initialize_vault_account_simulation

theorem pair_forest_create_initialize_accounts_v1_simulation
  {R : Type _}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (plan : pair_forest.InitializePlanV1)
  (runtime : R) (log : List (CallRecord R)) :
  Projects eraseState
    (pair_forest.create_initialize_accounts_v1 (logged processorPoolCpiRuntimeV1Inst) program_id accounts plan (runtime,log))
    (pair_forest.create_initialize_accounts_v1 processorPoolCpiRuntimeV1Inst program_id accounts plan runtime) := by
  unfold pair_forest.create_initialize_accounts_v1
  project_eval
  all_goals first
  | exact processor_create_or_allocate_pda_copy_owner_and_account_v1_simulation _ _ _ _ _ _ _ _ _ _
  | exact pair_forest_create_initialize_lane_if_needed_v1_simulation _ _ _ _ _ _ _ _
  | exact processor_initialize_vault_account_simulation _ _ _ _ _ _ _ _ _ _ _ _

#check @pair_forest_create_initialize_accounts_v1_simulation
#print axioms pair_forest_create_initialize_accounts_v1_simulation

theorem processor_create_or_allocate_pda_copy_v1_simulation
  {R : Type _}
  (PoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (runtime : R)
  (payer : solana_account_info.AccountInfo)
  (account : solana_account_info.AccountInfo)
  (system_program_account : solana_account_info.AccountInfo)
  (exact_bytes : Std.Usize)
  (owner : solana_pubkey.Pubkey)
  (signer_seeds : Slice (Slice Std.U8)) (log : List (CallRecord R)) :
  Projects eraseState
    (processor.create_or_allocate_pda_copy_v1 (logged PoolCpiRuntimeV1Inst) (runtime,log) payer account system_program_account exact_bytes owner signer_seeds)
    (processor.create_or_allocate_pda_copy_v1 PoolCpiRuntimeV1Inst runtime payer account system_program_account exact_bytes owner signer_seeds) := by
  unfold processor.create_or_allocate_pda_copy_v1
  project_eval

#check @processor_create_or_allocate_pda_copy_v1_simulation
#print axioms processor_create_or_allocate_pda_copy_v1_simulation

theorem pair_forest_create_checkpoint_account_if_needed_v1_simulation
  {R : Type _}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (planned : pair_forest.PlannedPairForestCheckpointAccountsV1)
  (preparation : processor.FreshPdaPreparationV1)
  (runtime : R) (log : List (CallRecord R)) :
  Projects eraseState
    (pair_forest.create_checkpoint_account_if_needed_v1 (logged processorPoolCpiRuntimeV1Inst) program_id accounts planned preparation (runtime,log))
    (pair_forest.create_checkpoint_account_if_needed_v1 processorPoolCpiRuntimeV1Inst program_id accounts planned preparation runtime) := by
  unfold pair_forest.create_checkpoint_account_if_needed_v1
  project_eval
  all_goals first
  | exact processor_create_or_allocate_pda_copy_v1_simulation _ _ _ _ _ _ _ _ _

#check @pair_forest_create_checkpoint_account_if_needed_v1_simulation
#print axioms pair_forest_create_checkpoint_account_if_needed_v1_simulation

theorem processor_create_or_allocate_pda_copy_two_v1_simulation
  {R : Type _}
  (PoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (runtime : R)
  (payer : solana_account_info.AccountInfo)
  (account : solana_account_info.AccountInfo)
  (system_program_account : solana_account_info.AccountInfo)
  (exact_bytes : Std.Usize)
  (owner : solana_pubkey.Pubkey)
  (signer_seeds : Slice (Slice Std.U8)) (log : List (CallRecord R)) :
  Projects eraseState
    (processor.create_or_allocate_pda_copy_two_v1 (logged PoolCpiRuntimeV1Inst) (runtime,log) payer account system_program_account exact_bytes owner signer_seeds)
    (processor.create_or_allocate_pda_copy_two_v1 PoolCpiRuntimeV1Inst runtime payer account system_program_account exact_bytes owner signer_seeds) := by
  unfold processor.create_or_allocate_pda_copy_two_v1
  project_eval

theorem pair_forest_prepare_fresh_deposit_page_v1_simulation
  {R : Type _}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (payer : solana_account_info.AccountInfo)
  (page : solana_account_info.AccountInfo)
  (system_program : solana_account_info.AccountInfo)
  (lane_key : solana_pubkey.Pubkey)
  (page_number : Std.U64)
  (bump : Std.U8)
  (preparation : processor.FreshPdaPreparationV1)
  (is_native : Bool)
  (rent : solana_rent.Rent)
  (runtime : R) (log : List (CallRecord R)) :
  Projects eraseState
    (pair_forest.prepare_fresh_deposit_page_v1 (logged processorPoolCpiRuntimeV1Inst) program_id payer page system_program lane_key page_number bump preparation is_native rent (runtime,log))
    (pair_forest.prepare_fresh_deposit_page_v1 processorPoolCpiRuntimeV1Inst program_id payer page system_program lane_key page_number bump preparation is_native rent runtime) := by
  unfold pair_forest.prepare_fresh_deposit_page_v1
  project_eval
  all_goals first
  | exact processor_create_or_allocate_pda_copy_v1_simulation _ _ _ _ _ _ _ _ _
  | exact processor_create_or_allocate_pda_copy_two_v1_simulation _ _ _ _ _ _ _ _ _

theorem pair_forest_prepare_deposit_writable_page_v1_simulation
  {R : Type _}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (lane_account : solana_account_info.AccountInfo)
  (current_page : solana_account_info.AccountInfo)
  (mode : pair_forest.PairForestDepositPageModeV1)
  (is_native : Bool)
  (token_start : Std.Usize)
  (rent : solana_rent.Rent)
  (runtime : R) (log : List (CallRecord R)) :
  Projects eraseState
    (pair_forest.prepare_deposit_writable_page_v1 (logged processorPoolCpiRuntimeV1Inst) program_id accounts lane_account current_page mode is_native token_start rent (runtime,log))
    (pair_forest.prepare_deposit_writable_page_v1 processorPoolCpiRuntimeV1Inst program_id accounts lane_account current_page mode is_native token_start rent runtime) := by
  unfold pair_forest.prepare_deposit_writable_page_v1
  project_eval
  all_goals first
  | exact pair_forest_prepare_fresh_deposit_page_v1_simulation _ _ _ _ _ _ _ _ _ _ _ _ _

#check @pair_forest_prepare_deposit_writable_page_v1_simulation
#print axioms pair_forest_prepare_deposit_writable_page_v1_simulation

theorem pair_forest_settle_deposit_transfer_v1_simulation
  {R : Type _}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (runtime : R)
  (accounts : Slice solana_account_info.AccountInfo)
  (token_start : Std.Usize)
  (transfer_plan : pair_forest.DepositTransferPlanV1) (log : List (CallRecord R)) :
  Projects eraseState
    (pair_forest.settle_deposit_transfer_v1 (logged processorPoolCpiRuntimeV1Inst) program_id (runtime,log) accounts token_start transfer_plan)
    (pair_forest.settle_deposit_transfer_v1 processorPoolCpiRuntimeV1Inst program_id runtime accounts token_start transfer_plan) := by
  unfold pair_forest.settle_deposit_transfer_v1
  project_eval

#check @pair_forest_settle_deposit_transfer_v1_simulation
#print axioms pair_forest_settle_deposit_transfer_v1_simulation

theorem processor_initialize_native_vault_account_simulation
  {R : Type _}
  (PoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (runtime : R)
  (program_id : solana_pubkey.Pubkey)
  (pool : solana_pubkey.Pubkey)
  (vault_account : solana_account_info.AccountInfo)
  (payer : solana_account_info.AccountInfo)
  (payer_owner : solana_pubkey.Pubkey)
  (system_program_account : solana_account_info.AccountInfo)
  (preparation : processor.VaultPreparationV1)
  (rent : solana_rent.Rent) (log : List (CallRecord R)) :
  Projects eraseState
    (processor.initialize_native_vault_account (logged PoolCpiRuntimeV1Inst) (runtime,log) program_id pool vault_account payer payer_owner system_program_account preparation rent)
    (processor.initialize_native_vault_account PoolCpiRuntimeV1Inst runtime program_id pool vault_account payer payer_owner system_program_account preparation rent) := by
  unfold processor.initialize_native_vault_account
  project_eval
  all_goals first
  | exact processor_create_or_allocate_pda_copy_owner_and_account_v1_simulation _ _ _ _ _ _ _ _ _ _
  | exact processor_create_or_allocate_pda_v1_simulation _ _ _ _ _ _ _ _ _ _

theorem pair_forest_create_native_initialize_lane_if_needed_v1_simulation
  {R : Type _}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (plan : pair_forest.InitializePlanV1)
  (lane : Std.Usize)
  (payer_owner_after_creation : Option solana_pubkey.Pubkey)
  (runtime : R) (log : List (CallRecord R)) :
  Projects eraseState
    (pair_forest.create_native_initialize_lane_if_needed_v1 (logged processorPoolCpiRuntimeV1Inst) program_id accounts plan lane payer_owner_after_creation (runtime,log))
    (pair_forest.create_native_initialize_lane_if_needed_v1 processorPoolCpiRuntimeV1Inst program_id accounts plan lane payer_owner_after_creation runtime) := by
  unfold pair_forest.create_native_initialize_lane_if_needed_v1
  project_eval
  all_goals first
  | exact processor_create_or_allocate_pda_copy_owner_and_account_v1_simulation _ _ _ _ _ _ _ _ _ _

theorem pair_forest_create_native_initialize_accounts_v1_simulation
  {R : Type _}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (plan : pair_forest.InitializePlanV1)
  (rent : solana_rent.Rent)
  (runtime : R) (log : List (CallRecord R)) :
  Projects eraseState
    (pair_forest.create_native_initialize_accounts_v1 (logged processorPoolCpiRuntimeV1Inst) program_id accounts plan rent (runtime,log))
    (pair_forest.create_native_initialize_accounts_v1 processorPoolCpiRuntimeV1Inst program_id accounts plan rent runtime) := by
  unfold pair_forest.create_native_initialize_accounts_v1
  project_eval
  all_goals first
  | exact processor_create_or_allocate_pda_copy_owner_and_account_v1_simulation _ _ _ _ _ _ _ _ _ _
  | exact pair_forest_create_native_initialize_lane_if_needed_v1_simulation _ _ _ _ _ _ _ _
  | exact processor_initialize_native_vault_account_simulation _ _ _ _ _ _ _ _ _ _ _
end
end AspisRefine.State.Log5

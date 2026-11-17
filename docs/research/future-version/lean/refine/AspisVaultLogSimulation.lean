import AspisPoolLoggedSimulation28

namespace AspisRefine.Pool.VaultConfig
open Aeneas Aeneas.Std AspisX2 Logged28

theorem sim_processor_create_or_allocate_pda_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8)) (log : List (CallRecord R)) :
    Projects eraseState (processor.create_or_allocate_pda_v1 (logged inst) (runtime,log) payer payer_owner account system_program_account exact_bytes owner signer_seeds)
      (processor.create_or_allocate_pda_v1 inst runtime payer payer_owner account system_program_account exact_bytes owner signer_seeds) := by
  unfold processor.create_or_allocate_pda_v1
  project_eval

#check @sim_processor_create_or_allocate_pda_v1
#print axioms sim_processor_create_or_allocate_pda_v1

theorem sim_processor_initialize_vault_account {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R) (program_id : solana_pubkey.Pubkey) (pool : solana_pubkey.Pubkey) (mint : solana_account_info.AccountInfo) (vault_account : solana_account_info.AccountInfo) (token_program : solana_account_info.AccountInfo) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (system_program_account : solana_account_info.AccountInfo) (preparation : processor.VaultPreparationV1) (log : List (CallRecord R)) :
    Projects eraseState (processor.initialize_vault_account (logged inst) (runtime,log) program_id pool mint vault_account token_program payer payer_owner system_program_account preparation)
      (processor.initialize_vault_account inst runtime program_id pool mint vault_account token_program payer payer_owner system_program_account preparation) := by
  unfold processor.initialize_vault_account
  project_eval
  all_goals first
  | exact sim_processor_create_or_allocate_pda_v1 _ _ _ _ _ _ _ _ _ _

#check @sim_processor_initialize_vault_account
#print axioms sim_processor_initialize_vault_account

theorem sim_processor_create_or_allocate_pda_copy_owner_and_account_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8)) (log : List (CallRecord R)) :
    Projects eraseState (processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged inst) (runtime,log) payer payer_owner account system_program_account exact_bytes owner signer_seeds)
      (processor.create_or_allocate_pda_copy_owner_and_account_v1 inst runtime payer payer_owner account system_program_account exact_bytes owner signer_seeds) := by
  unfold processor.create_or_allocate_pda_copy_owner_and_account_v1
  project_eval

#check @sim_processor_create_or_allocate_pda_copy_owner_and_account_v1
#print axioms sim_processor_create_or_allocate_pda_copy_owner_and_account_v1

theorem sim_pair_forest_create_initialize_lane_if_needed_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1) (lane : Std.Usize) (payer_owner_after_creation : Option solana_pubkey.Pubkey) (runtime : R) (log : List (CallRecord R)) :
    Projects eraseState (pair_forest.create_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan lane payer_owner_after_creation (runtime,log))
      (pair_forest.create_initialize_lane_if_needed_v1 inst program_id accounts plan lane payer_owner_after_creation runtime) := by
  unfold pair_forest.create_initialize_lane_if_needed_v1
  project_eval
  all_goals first
  | exact sim_processor_create_or_allocate_pda_copy_owner_and_account_v1 _ _ _ _ _ _ _ _ _ _

#check @sim_pair_forest_create_initialize_lane_if_needed_v1
#print axioms sim_pair_forest_create_initialize_lane_if_needed_v1

theorem sim_pair_forest_create_initialize_accounts_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1) (runtime : R) (log : List (CallRecord R)) :
    Projects eraseState (pair_forest.create_initialize_accounts_v1 (logged inst) program_id accounts plan (runtime,log))
      (pair_forest.create_initialize_accounts_v1 inst program_id accounts plan runtime) := by
  unfold pair_forest.create_initialize_accounts_v1
  project_eval
  all_goals first
  | exact sim_processor_initialize_vault_account _ _ _ _ _ _ _ _ _ _ _ _
  | exact sim_processor_create_or_allocate_pda_copy_owner_and_account_v1 _ _ _ _ _ _ _ _ _ _
  | exact sim_pair_forest_create_initialize_lane_if_needed_v1 _ _ _ _ _ _ _ _

#check @sim_pair_forest_create_initialize_accounts_v1
#print axioms sim_pair_forest_create_initialize_accounts_v1

theorem sim_pair_forest_process_pair_forest_initialize_with_runtime_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R) (log : List (CallRecord R)) :
    Projects eraseState (pair_forest.process_pair_forest_initialize_with_runtime_v1 (logged inst) program_id accounts instruction_data rent (runtime,log))
      (pair_forest.process_pair_forest_initialize_with_runtime_v1 inst program_id accounts instruction_data rent runtime) := by
  unfold pair_forest.process_pair_forest_initialize_with_runtime_v1
  project_eval
  all_goals first
  | exact sim_pair_forest_create_initialize_accounts_v1 _ _ _ _ _ _

#check @sim_pair_forest_process_pair_forest_initialize_with_runtime_v1
#print axioms sim_pair_forest_process_pair_forest_initialize_with_runtime_v1

theorem sim_processor_create_or_allocate_pda_copy_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R) (payer : solana_account_info.AccountInfo) (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8)) (log : List (CallRecord R)) :
    Projects eraseState (processor.create_or_allocate_pda_copy_v1 (logged inst) (runtime,log) payer account system_program_account exact_bytes owner signer_seeds)
      (processor.create_or_allocate_pda_copy_v1 inst runtime payer account system_program_account exact_bytes owner signer_seeds) := by
  unfold processor.create_or_allocate_pda_copy_v1
  project_eval

#check @sim_processor_create_or_allocate_pda_copy_v1
#print axioms sim_processor_create_or_allocate_pda_copy_v1

theorem sim_pair_forest_create_checkpoint_account_if_needed_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (planned : pair_forest.PlannedPairForestCheckpointAccountsV1) (preparation : processor.FreshPdaPreparationV1) (runtime : R) (log : List (CallRecord R)) :
    Projects eraseState (pair_forest.create_checkpoint_account_if_needed_v1 (logged inst) program_id accounts planned preparation (runtime,log))
      (pair_forest.create_checkpoint_account_if_needed_v1 inst program_id accounts planned preparation runtime) := by
  unfold pair_forest.create_checkpoint_account_if_needed_v1
  project_eval
  all_goals first
  | exact sim_processor_create_or_allocate_pda_copy_v1 _ _ _ _ _ _ _ _ _

#check @sim_pair_forest_create_checkpoint_account_if_needed_v1
#print axioms sim_pair_forest_create_checkpoint_account_if_needed_v1

theorem sim_pair_forest_process_pair_forest_checkpoint_with_runtime_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R) (log : List (CallRecord R)) :
    Projects eraseState (pair_forest.process_pair_forest_checkpoint_with_runtime_v1 (logged inst) program_id accounts instruction_data rent (runtime,log))
      (pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst program_id accounts instruction_data rent runtime) := by
  unfold pair_forest.process_pair_forest_checkpoint_with_runtime_v1
  project_eval
  all_goals first
  | exact sim_pair_forest_create_checkpoint_account_if_needed_v1 _ _ _ _ _ _ _

#check @sim_pair_forest_process_pair_forest_checkpoint_with_runtime_v1
#print axioms sim_pair_forest_process_pair_forest_checkpoint_with_runtime_v1

theorem sim_pair_forest_prepare_deposit_writable_page_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (lane_account : solana_account_info.AccountInfo) (current_page : solana_account_info.AccountInfo) (mode : pair_forest.PairForestDepositPageModeV1) (rent : solana_rent.Rent) (runtime : R) (log : List (CallRecord R)) :
    Projects eraseState (pair_forest.prepare_deposit_writable_page_v1 (logged inst) program_id accounts lane_account current_page mode rent (runtime,log))
      (pair_forest.prepare_deposit_writable_page_v1 inst program_id accounts lane_account current_page mode rent runtime) := by
  unfold pair_forest.prepare_deposit_writable_page_v1
  project_eval
  all_goals first
  | exact sim_processor_create_or_allocate_pda_copy_v1 _ _ _ _ _ _ _ _ _

#check @sim_pair_forest_prepare_deposit_writable_page_v1
#print axioms sim_pair_forest_prepare_deposit_writable_page_v1

theorem sim_pair_forest_settle_deposit_transfer_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R) (accounts : Slice solana_account_info.AccountInfo) (token_start : Std.Usize) (transfer_plan : vault.LegacyDepositTransferPlanV1) (log : List (CallRecord R)) :
    Projects eraseState (pair_forest.settle_deposit_transfer_v1 (logged inst) (runtime,log) accounts token_start transfer_plan)
      (pair_forest.settle_deposit_transfer_v1 inst runtime accounts token_start transfer_plan) := by
  unfold pair_forest.settle_deposit_transfer_v1
  project_eval

#check @sim_pair_forest_settle_deposit_transfer_v1
#print axioms sim_pair_forest_settle_deposit_transfer_v1

theorem sim_pair_forest_process_pair_forest_deposit_with_runtime_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R) (log : List (CallRecord R)) :
    Projects eraseState (pair_forest.process_pair_forest_deposit_with_runtime_v1 (logged inst) program_id accounts instruction_data rent (runtime,log))
      (pair_forest.process_pair_forest_deposit_with_runtime_v1 inst program_id accounts instruction_data rent runtime) := by
  unfold pair_forest.process_pair_forest_deposit_with_runtime_v1
  project_eval
  all_goals first
  | exact sim_pair_forest_prepare_deposit_writable_page_v1 _ _ _ _ _ _ _ _ _
  | exact sim_pair_forest_settle_deposit_transfer_v1 _ _ _ _ _ _

#check @sim_pair_forest_process_pair_forest_deposit_with_runtime_v1
#print axioms sim_pair_forest_process_pair_forest_deposit_with_runtime_v1

theorem sim_processor_create_or_allocate_with_seed_copy_with_rent_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R) (payer : solana_account_info.AccountInfo) (account : solana_account_info.AccountInfo) (base : solana_account_info.AccountInfo) (seed : Str) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (base_signer_seeds : Slice (Slice Std.U8)) (rent : solana_rent.Rent) (log : List (CallRecord R)) :
    Projects eraseState (processor.create_or_allocate_with_seed_copy_with_rent_v1 (logged inst) (runtime,log) payer account base seed system_program_account exact_bytes owner base_signer_seeds rent)
      (processor.create_or_allocate_with_seed_copy_with_rent_v1 inst runtime payer account base seed system_program_account exact_bytes owner base_signer_seeds rent) := by
  unfold processor.create_or_allocate_with_seed_copy_with_rent_v1
  project_eval

#check @sim_processor_create_or_allocate_with_seed_copy_with_rent_v1
#print axioms sim_processor_create_or_allocate_with_seed_copy_with_rent_v1

theorem sim_processor_create_pair_forest_nullifier_marker_if_needed_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R) (program_id : solana_pubkey.Pubkey) (master_account : solana_account_info.AccountInfo) (master_signer_seeds : Slice (Slice Std.U8)) (marker_account : solana_account_info.AccountInfo) (payer : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (planned : nullifier.PlannedPairForestNullifierMarkerV1) (rent : solana_rent.Rent) (log : List (CallRecord R)) :
    Projects eraseState (processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged inst) (runtime,log) program_id master_account master_signer_seeds marker_account payer system_program_account planned rent)
      (processor.create_pair_forest_nullifier_marker_if_needed_v1 inst runtime program_id master_account master_signer_seeds marker_account payer system_program_account planned rent) := by
  unfold processor.create_pair_forest_nullifier_marker_if_needed_v1
  project_eval
  all_goals first
  | exact sim_processor_create_or_allocate_with_seed_copy_with_rent_v1 _ _ _ _ _ _ _ _ _ _ _ _

#check @sim_processor_create_pair_forest_nullifier_marker_if_needed_v1
#print axioms sim_processor_create_pair_forest_nullifier_marker_if_needed_v1

theorem sim_pair_forest_prepare_terminal_marker_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (runtime : R) (log : List (CallRecord R)) :
    Projects eraseState (pair_forest.prepare_terminal_marker_v1 (logged inst) program_id accounts inputs rent (runtime,log))
      (pair_forest.prepare_terminal_marker_v1 inst program_id accounts inputs rent runtime) := by
  unfold pair_forest.prepare_terminal_marker_v1
  project_eval
  all_goals first
  | exact sim_processor_create_pair_forest_nullifier_marker_if_needed_v1 _ _ _ _ _ _ _ _ _ _ _

#check @sim_pair_forest_prepare_terminal_marker_v1
#print axioms sim_pair_forest_prepare_terminal_marker_v1

theorem sim_pair_forest_settle_terminal_withdrawal_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R) (accounts : Slice solana_account_info.AccountInfo) (master_account : solana_account_info.AccountInfo) (token_start : Std.Usize) (withdrawal_plan : Option vault.LegacyWithdrawalTransferPlanV1) (log : List (CallRecord R)) :
    Projects eraseState (pair_forest.settle_terminal_withdrawal_v1 (logged inst) (runtime,log) accounts master_account token_start withdrawal_plan)
      (pair_forest.settle_terminal_withdrawal_v1 inst runtime accounts master_account token_start withdrawal_plan) := by
  unfold pair_forest.settle_terminal_withdrawal_v1
  project_eval

#check @sim_pair_forest_settle_terminal_withdrawal_v1
#print axioms sim_pair_forest_settle_terminal_withdrawal_v1

end AspisRefine.Pool.VaultConfig

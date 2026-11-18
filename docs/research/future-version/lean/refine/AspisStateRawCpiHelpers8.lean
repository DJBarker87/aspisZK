import AspisStateRawCpiSource8

namespace AspisRefine.State.RawCpi8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28
open AspisRefine.Pool.VaultConfig

macro "handler_good8" : tactic => `(tactic|
  (repeat' first | assumption | source_chain8 | system_good8))

theorem safe_processor_create_or_allocate_pda_copy_owner_and_account_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8)) (answer : core.result.Result (solana_pubkey.Pubkey ×
    account_write.AccountCopyV1) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged inst) runtime payer payer_owner account system_program_account exact_bytes owner signer_seeds = .ok (answer,final))
    (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold processor.create_or_allocate_pda_copy_owner_and_account_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8)
    | handler_good8

#check @safe_processor_create_or_allocate_pda_copy_owner_and_account_v1
#print axioms safe_processor_create_or_allocate_pda_copy_owner_and_account_v1

theorem safe_processor_create_or_allocate_pda_copy_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8)) (answer : core.result.Result account_write.AccountCopyV1
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_v1 (logged inst) runtime payer account system_program_account exact_bytes owner signer_seeds = .ok (answer,final))
    (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold processor.create_or_allocate_pda_copy_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8)
    | handler_good8

#check @safe_processor_create_or_allocate_pda_copy_v1
#print axioms safe_processor_create_or_allocate_pda_copy_v1

theorem safe_processor_create_or_allocate_with_seed_copy_with_rent_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (account : solana_account_info.AccountInfo) (base : solana_account_info.AccountInfo) (seed : Str) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (base_signer_seeds : Slice (Slice Std.U8)) (rent : solana_rent.Rent) (answer : core.result.Result account_write.AccountCopyV1
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_with_seed_copy_with_rent_v1 (logged inst) runtime payer account base seed system_program_account exact_bytes owner base_signer_seeds rent = .ok (answer,final))
    (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold processor.create_or_allocate_with_seed_copy_with_rent_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8)
    | handler_good8

#check @safe_processor_create_or_allocate_with_seed_copy_with_rent_v1
#print axioms safe_processor_create_or_allocate_with_seed_copy_with_rent_v1


theorem safe_pair_forest_create_initialize_lane_if_needed_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1) (lane : Std.Usize) (payer_owner_after_creation : Option solana_pubkey.Pubkey) (runtime : R × List (CallRecord R)) (answer : core.result.Result ((Option solana_pubkey.Pubkey) × (Option
    account_write.AccountCopyV1)) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan lane payer_owner_after_creation runtime = .ok (answer,final))
    (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold pair_forest.create_initialize_lane_if_needed_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8)
    | handler_good8

#check @safe_pair_forest_create_initialize_lane_if_needed_v1
#print axioms safe_pair_forest_create_initialize_lane_if_needed_v1

theorem safe_pair_forest_create_checkpoint_account_if_needed_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (planned : pair_forest.PlannedPairForestCheckpointAccountsV1) (preparation : processor.FreshPdaPreparationV1) (runtime : R × List (CallRecord R)) (answer : core.result.Result (Option account_write.AccountCopyV1)
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_checkpoint_account_if_needed_v1 (logged inst) program_id accounts planned preparation runtime = .ok (answer,final))
    (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold pair_forest.create_checkpoint_account_if_needed_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8)
    | handler_good8

#check @safe_pair_forest_create_checkpoint_account_if_needed_v1
#print axioms safe_pair_forest_create_checkpoint_account_if_needed_v1

theorem safe_pair_forest_prepare_deposit_writable_page_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (lane_account : solana_account_info.AccountInfo) (current_page : solana_account_info.AccountInfo) (mode : pair_forest.PairForestDepositPageModeV1) (rent : solana_rent.Rent) (runtime : R × List (CallRecord R)) (answer : core.result.Result (Std.Usize × (Option Std.Usize))
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.prepare_deposit_writable_page_v1 (logged inst) program_id accounts lane_account current_page mode rent runtime = .ok (answer,final))
    (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold pair_forest.prepare_deposit_writable_page_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8)
    | handler_good8

#check @safe_pair_forest_prepare_deposit_writable_page_v1
#print axioms safe_pair_forest_prepare_deposit_writable_page_v1

theorem safe_processor_create_pair_forest_nullifier_marker_if_needed_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (program_id : solana_pubkey.Pubkey) (master_account : solana_account_info.AccountInfo) (master_signer_seeds : Slice (Slice Std.U8)) (marker_account : solana_account_info.AccountInfo) (payer : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (planned : nullifier.PlannedPairForestNullifierMarkerV1) (rent : solana_rent.Rent) (answer : core.result.Result (nullifier.PlannedPairForestNullifierMarkerV1 ×
    (Option Std.Usize)) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged inst) runtime program_id master_account master_signer_seeds marker_account payer system_program_account planned rent = .ok (answer,final))
    (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold processor.create_pair_forest_nullifier_marker_if_needed_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8)
    | handler_good8

#check @safe_processor_create_pair_forest_nullifier_marker_if_needed_v1
#print axioms safe_processor_create_pair_forest_nullifier_marker_if_needed_v1

theorem safe_pair_forest_prepare_terminal_marker_v1 {R : Type} (key : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (runtime : R × List (CallRecord R)) (answer : core.result.Result (pair_forest.PairForestSpendLayoutV1 ×
    nullifier.PlannedPairForestNullifierMarkerV1 × (Option
    vault.LegacyWithdrawalTransferPlanV1) × (Option Std.Usize))
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.prepare_terminal_marker_v1 (logged inst) program_id accounts inputs rent runtime = .ok (answer,final))
    (hi : GoodLog8 key runtime)  : GoodLog8 key final := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good8)
    | handler_good8

#check @safe_pair_forest_prepare_terminal_marker_v1
#print axioms safe_pair_forest_prepare_terminal_marker_v1
end AspisRefine.State.RawCpi8

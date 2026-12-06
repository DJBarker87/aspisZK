import AspisVaultSystemCalls
import AspisVaultTransferPlans

namespace AspisRefine.Pool.VaultConfig
open Aeneas Aeneas.Std AspisX2 Logged28

open Lean Meta Elab Tactic in
elab "plan_good" : tactic => withMainContext do
  for d in ← getLCtx do
    let t := (← instantiateMVars d.type).consumeMData
    unless t.isAppOf ``Eq do continue
    let lhs := t.getAppArgs[1]!
    let rhs := t.getAppArgs[2]!
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let returned := rhs.getAppArgs.back!
    unless returned.isAppOf ``core.result.Result.Ok do continue
    let table := [(``pair_forest.plan_deposit_transfer_v1, ``deposit_plan_safe),
      (``vault.plan_legacy_withdrawal_transfer_from_identity_v1, ``withdrawal_identity_safe),
      (``vault.withdrawal_plan_from_checked_values_v1, ``checked_transfer_safe)]
    let some (_,thm) := table.find? (fun x => lhs.isAppOf x.1) | continue
    let saved ← saveState
    try
      let proof ← mkAppM thm (lhs.getAppArgs ++ #[returned.getAppArgs.back!,mkFVar d.fvarId])
      guard (← isDefEq (← inferType proof) (← getMainTarget))
      closeMainGoal `plan_good proof
      return
    catch _ => saved.restore
  throwError "no checked transfer plan equation"

macro "token_good" : tactic => `(tactic|
  first
  | plan_good
  | (apply init_bytes_safe <;> first
      | assumption
      | exact Or.inr (by unfold processor.SPL_TOKEN_INITIALIZE_ACCOUNT3_DISCRIMINANT; rfl))
  | solve_by_elim (maxDepth := 5) [deposit_plan_safe,adjust_deposit_plan_safe,withdrawal_identity_safe,checked_transfer_safe]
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

theorem safe_pair_forest_create_initialize_accounts_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1) (runtime : R × List (CallRecord R)) (answer : core.result.Result pair_forest.InitializeCreatedV1
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_initialize_accounts_v1 (logged inst) program_id accounts plan runtime = .ok (answer,final))
    (hi : GoodLog runtime)  : GoodLog final := by
  unfold pair_forest.create_initialize_accounts_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; vault_handler_good)
    | vault_handler_good

#check @safe_pair_forest_create_initialize_accounts_v1
#print axioms safe_pair_forest_create_initialize_accounts_v1

theorem safe_processor_initialize_native_vault_account {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (program_id : solana_pubkey.Pubkey) (pool : solana_pubkey.Pubkey) (vault_account : solana_account_info.AccountInfo) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (system_program_account : solana_account_info.AccountInfo) (preparation : processor.VaultPreparationV1) (rent : solana_rent.Rent) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.initialize_native_vault_account (logged inst) runtime program_id pool vault_account payer payer_owner system_program_account preparation rent = .ok (answer,final))
    (hi : GoodLog runtime) : GoodLog final := by
  unfold processor.initialize_native_vault_account at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; vault_handler_good)
    | vault_handler_good

theorem safe_pair_forest_create_native_initialize_lane_if_needed_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1) (lane : Std.Usize) (payer_owner_after_creation : Option solana_pubkey.Pubkey) (runtime : R × List (CallRecord R)) (answer : core.result.Result ((Option solana_pubkey.Pubkey) × (Option account_write.AccountCopyV1)) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_native_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan lane payer_owner_after_creation runtime = .ok (answer,final))
    (hi : GoodLog runtime) : GoodLog final := by
  unfold pair_forest.create_native_initialize_lane_if_needed_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; vault_handler_good)
    | vault_handler_good

theorem safe_pair_forest_create_native_initialize_accounts_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1) (rent : solana_rent.Rent) (runtime : R × List (CallRecord R)) (answer : core.result.Result pair_forest.InitializeCreatedV1 solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_native_initialize_accounts_v1 (logged inst) program_id accounts plan rent runtime = .ok (answer,final))
    (hi : GoodLog runtime) : GoodLog final := by
  unfold pair_forest.create_native_initialize_accounts_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; vault_handler_good)
    | vault_handler_good

theorem safe_pair_forest_process_pair_forest_native_initialize_with_runtime_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (initialization : state.PoolInitializationV1) (rent : solana_rent.Rent) (runtime : R × List (CallRecord R)) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.process_pair_forest_native_initialize_with_runtime_v1 (logged inst) program_id accounts initialization rent runtime = .ok (answer,final))
    (hi : GoodLog runtime) : GoodLog final := by
  unfold pair_forest.process_pair_forest_native_initialize_with_runtime_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; vault_handler_good)
    | vault_handler_good

theorem safe_pair_forest_process_pair_forest_initialize_with_runtime_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R × List (CallRecord R)) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.process_pair_forest_initialize_with_runtime_v1 (logged inst) program_id accounts instruction_data rent runtime = .ok (answer,final))
    (hi : GoodLog runtime)  : GoodLog final := by
  unfold pair_forest.process_pair_forest_initialize_with_runtime_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; vault_handler_good)
    | vault_handler_good

#check @safe_pair_forest_process_pair_forest_initialize_with_runtime_v1
#print axioms safe_pair_forest_process_pair_forest_initialize_with_runtime_v1

theorem safe_pair_forest_create_checkpoint_account_if_needed_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (planned : pair_forest.PlannedPairForestCheckpointAccountsV1) (preparation : processor.FreshPdaPreparationV1) (runtime : R × List (CallRecord R)) (answer : core.result.Result (Option account_write.AccountCopyV1)
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_checkpoint_account_if_needed_v1 (logged inst) program_id accounts planned preparation runtime = .ok (answer,final))
    (hi : GoodLog runtime)  : GoodLog final := by
  unfold pair_forest.create_checkpoint_account_if_needed_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; vault_handler_good)
    | vault_handler_good

#check @safe_pair_forest_create_checkpoint_account_if_needed_v1
#print axioms safe_pair_forest_create_checkpoint_account_if_needed_v1

theorem safe_pair_forest_process_pair_forest_checkpoint_with_runtime_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R × List (CallRecord R)) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 (logged inst) program_id accounts instruction_data rent runtime = .ok (answer,final))
    (hi : GoodLog runtime)  : GoodLog final := by
  unfold pair_forest.process_pair_forest_checkpoint_with_runtime_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; vault_handler_good)
    | vault_handler_good

#check @safe_pair_forest_process_pair_forest_checkpoint_with_runtime_v1
#print axioms safe_pair_forest_process_pair_forest_checkpoint_with_runtime_v1

theorem safe_processor_create_or_allocate_pda_copy_two_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo)
    (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo)
    (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8))
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_two_v1 (logged inst) runtime payer account system_program_account exact_bytes owner signer_seeds = .ok (answer,final))
    (hi : GoodLog runtime) : GoodLog final := by
  unfold processor.create_or_allocate_pda_copy_two_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; vault_handler_good)
    | vault_handler_good

theorem safe_pair_forest_prepare_fresh_deposit_page_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (payer : solana_account_info.AccountInfo)
    (page : solana_account_info.AccountInfo) (system_program : solana_account_info.AccountInfo)
    (lane_key : solana_pubkey.Pubkey) (page_number : Std.U64) (bump : Std.U8)
    (preparation : processor.FreshPdaPreparationV1) (is_native : Bool) (rent : solana_rent.Rent)
    (runtime : R × List (CallRecord R))
    (answer : core.result.Result ((Option Std.Usize) × (Option Std.U64)) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.prepare_fresh_deposit_page_v1 (logged inst) program_id payer page system_program lane_key page_number bump preparation is_native rent runtime = .ok (answer,final))
    (hi : GoodLog runtime) : GoodLog final := by
  unfold pair_forest.prepare_fresh_deposit_page_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; vault_handler_good)
    | vault_handler_good

theorem safe_pair_forest_prepare_deposit_writable_page_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (lane_account : solana_account_info.AccountInfo) (current_page : solana_account_info.AccountInfo) (mode : pair_forest.PairForestDepositPageModeV1) (is_native : Bool) (token_start : Std.Usize) (rent : solana_rent.Rent) (runtime : R × List (CallRecord R)) (answer : core.result.Result (Std.Usize × (Option Std.Usize) × (Option Std.U64))
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.prepare_deposit_writable_page_v1 (logged inst) program_id accounts lane_account current_page mode is_native token_start rent runtime = .ok (answer,final))
    (hi : GoodLog runtime)  : GoodLog final := by
  unfold pair_forest.prepare_deposit_writable_page_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; vault_handler_good)
    | vault_handler_good

#check @safe_pair_forest_prepare_deposit_writable_page_v1
#print axioms safe_pair_forest_prepare_deposit_writable_page_v1

theorem safe_pair_forest_settle_deposit_transfer_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (runtime : R × List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo) (token_start : Std.Usize) (transfer_plan : pair_forest.DepositTransferPlanV1) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.settle_deposit_transfer_v1 (logged inst) program_id runtime accounts token_start transfer_plan = .ok (answer,final))
    (hi : GoodLog runtime) (hplan : SafeDepositPlan transfer_plan) : GoodLog final := by
  cases transfer_plan with
  | Spl p =>
    dsimp only [SafeDepositPlan] at hplan
    unfold pair_forest.settle_deposit_transfer_v1 at h
    accepted_steps h
    all_goals
      first
      | (have he := Result.ok_injective h; cases he; vault_handler_good)
      | vault_handler_good
  | Native p =>
    dsimp only [SafeDepositPlan] at hplan
    unfold pair_forest.settle_deposit_transfer_v1 at h
    accepted_steps h
    all_goals
      first
      | (have he := Result.ok_injective h; cases he; vault_handler_good)
      | vault_handler_good

#check @safe_pair_forest_settle_deposit_transfer_v1
#print axioms safe_pair_forest_settle_deposit_transfer_v1

theorem safe_pair_forest_process_pair_forest_deposit_with_runtime_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R × List (CallRecord R)) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.process_pair_forest_deposit_with_runtime_v1 (logged inst) program_id accounts instruction_data rent runtime = .ok (answer,final))
    (hi : GoodLog runtime)  : GoodLog final := by
  unfold pair_forest.process_pair_forest_deposit_with_runtime_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; vault_handler_good)
    | vault_handler_good

#check @safe_pair_forest_process_pair_forest_deposit_with_runtime_v1
#print axioms safe_pair_forest_process_pair_forest_deposit_with_runtime_v1

theorem safe_processor_create_pair_forest_nullifier_marker_if_needed_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (program_id : solana_pubkey.Pubkey) (master_account : solana_account_info.AccountInfo) (master_signer_seeds : Slice (Slice Std.U8)) (marker_account : solana_account_info.AccountInfo) (payer : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (planned : nullifier.PlannedPairForestNullifierMarkerV1) (rent : solana_rent.Rent) (answer : core.result.Result (nullifier.PlannedPairForestNullifierMarkerV1 ×
    (Option Std.Usize)) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged inst) runtime program_id master_account master_signer_seeds marker_account payer system_program_account planned rent = .ok (answer,final))
    (hi : GoodLog runtime)  : GoodLog final := by
  unfold processor.create_pair_forest_nullifier_marker_if_needed_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; vault_handler_good)
    | vault_handler_good

#check @safe_processor_create_pair_forest_nullifier_marker_if_needed_v1
#print axioms safe_processor_create_pair_forest_nullifier_marker_if_needed_v1

theorem safe_pair_forest_prepare_terminal_marker_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (runtime : R × List (CallRecord R)) (answer : core.result.Result (pair_forest.PairForestSpendLayoutV1 ×
    nullifier.PlannedPairForestNullifierMarkerV1 × (Option
    pair_forest.TerminalWithdrawalPlanV1) × (Option
    pair_forest.TerminalWithdrawalPlanV1) × (Option Std.Usize))
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.prepare_terminal_marker_v1 (logged inst) program_id accounts inputs rent runtime = .ok (answer,final))
    (hi : GoodLog runtime)  : GoodLog final := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; vault_handler_good)
    | vault_handler_good

#check @safe_pair_forest_prepare_terminal_marker_v1
#print axioms safe_pair_forest_prepare_terminal_marker_v1

theorem safe_pair_forest_settle_terminal_withdrawal_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo) (master_account : solana_account_info.AccountInfo) (token_start : Std.Usize) (withdrawal_plan : Option pair_forest.TerminalWithdrawalPlanV1) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.settle_terminal_withdrawal_v1 (logged inst) runtime accounts master_account token_start withdrawal_plan = .ok (answer,final))
    (hi : GoodLog runtime) (hplan : SafePlan withdrawal_plan) : GoodLog final := by
  unfold pair_forest.settle_terminal_withdrawal_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; vault_handler_good)
    | vault_handler_good

#check @safe_pair_forest_settle_terminal_withdrawal_v1
#print axioms safe_pair_forest_settle_terminal_withdrawal_v1

theorem safe_pair_forest_settle_terminal_fee_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo) (master_account : solana_account_info.AccountInfo) (token_start : Std.Usize) (withdrawal : Bool) (plan : pair_forest.TerminalWithdrawalPlanV1) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.settle_terminal_fee_v1 (logged inst) runtime accounts master_account token_start withdrawal plan = .ok (answer,final))
    (hi : GoodLog runtime) (hplan : SafePlan (some plan)) : GoodLog final := by
  cases plan with
  | Spl p =>
    unfold pair_forest.settle_terminal_fee_v1 at h
    simp only [Aeneas.Std.lift, bind_ok] at h
    accepted_steps h
    all_goals
      exact safe_pair_forest_settle_terminal_withdrawal_v1 inst runtime _ master_account 0#usize
        (some (.Spl p)) answer final h hi hplan
  | Native p =>
    unfold pair_forest.settle_terminal_fee_v1 at h
    accepted_steps h
    all_goals
      have he := Result.ok_injective h; cases he; exact hi

#check @safe_pair_forest_settle_terminal_fee_v1
#print axioms safe_pair_forest_settle_terminal_fee_v1

end AspisRefine.Pool.VaultConfig

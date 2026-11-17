import AspisVaultSourceCalls
import AspisVaultTransferPlans

namespace AspisRefine.Pool.VaultConfig
open Aeneas Aeneas.Std AspisX2 Logged28

macro "handler_good" : tactic => `(tactic|
  (repeat' first | assumption | source_chain | system_good))

theorem safe_processor_create_or_allocate_pda_copy_owner_and_account_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8)) (answer : core.result.Result (solana_pubkey.Pubkey ×
    account_write.AccountCopyV1) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged inst) runtime payer payer_owner account system_program_account exact_bytes owner signer_seeds = .ok (answer,final))
    (hi : GoodLog runtime)  : GoodLog final := by
  unfold processor.create_or_allocate_pda_copy_owner_and_account_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good)
    | handler_good

#check @safe_processor_create_or_allocate_pda_copy_owner_and_account_v1
#print axioms safe_processor_create_or_allocate_pda_copy_owner_and_account_v1

theorem safe_processor_create_or_allocate_pda_copy_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8)) (answer : core.result.Result account_write.AccountCopyV1
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_v1 (logged inst) runtime payer account system_program_account exact_bytes owner signer_seeds = .ok (answer,final))
    (hi : GoodLog runtime)  : GoodLog final := by
  unfold processor.create_or_allocate_pda_copy_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good)
    | handler_good

#check @safe_processor_create_or_allocate_pda_copy_v1
#print axioms safe_processor_create_or_allocate_pda_copy_v1

theorem safe_processor_create_or_allocate_with_seed_copy_with_rent_v1 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (account : solana_account_info.AccountInfo) (base : solana_account_info.AccountInfo) (seed : Str) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (base_signer_seeds : Slice (Slice Std.U8)) (rent : solana_rent.Rent) (answer : core.result.Result account_write.AccountCopyV1
    solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_with_seed_copy_with_rent_v1 (logged inst) runtime payer account base seed system_program_account exact_bytes owner base_signer_seeds rent = .ok (answer,final))
    (hi : GoodLog runtime)  : GoodLog final := by
  unfold processor.create_or_allocate_with_seed_copy_with_rent_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; handler_good)
    | handler_good

#check @safe_processor_create_or_allocate_with_seed_copy_with_rent_v1
#print axioms safe_processor_create_or_allocate_with_seed_copy_with_rent_v1

end AspisRefine.Pool.VaultConfig

import AspisVaultCallSafety
import AspisPoolWithdrawalIdentity

namespace AspisRefine.Pool.VaultConfig
open Aeneas Aeneas.Std AspisX2 Logged28

theorem invoke_good {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) 
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : (logged inst).invoke initial ix infos  = .ok (answer,final))
    (hi : GoodLog initial) (hx : SafeIx ix) : GoodLog final := by
  dsimp only [logged] at h
  refine append_good initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_signed_good {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed initial ix infos seeds = .ok (answer,final))
    (hi : GoodLog initial) (hx : SafeIx ix) : GoodLog final := by
  dsimp only [logged] at h
  refine append_good initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_copy_v1_good {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (index : Usize)
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (h : (logged inst).invoke_copy_v1 initial ix infos index = .ok (answer,final))
    (hi : GoodLog initial) (hx : SafeIx ix) : GoodLog final := by
  dsimp only [logged] at h
  refine append_good initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_copy_two_v1_good {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (first second : Usize)
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : (logged inst).invoke_copy_two_v1 initial ix infos first second = .ok (answer,final))
    (hi : GoodLog initial) (hx : SafeIx ix) : GoodLog final := by
  dsimp only [logged] at h
  refine append_good initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_signed_copy_v1_good {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (index : Usize)
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_v1 initial ix infos seeds index = .ok (answer,final))
    (hi : GoodLog initial) (hx : SafeIx ix) : GoodLog final := by
  dsimp only [logged] at h
  refine append_good initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_signed_copy_owner_and_account_v1_good {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (ownerIndex accountIndex : Usize)
    (answer : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_owner_and_account_v1 initial ix infos seeds ownerIndex accountIndex = .ok (answer,final))
    (hi : GoodLog initial) (hx : SafeIx ix) : GoodLog final := by
  dsimp only [logged] at h
  refine append_good initial final _ _ answer ?_ hi h
  intros
  exact hx

theorem invoke_signed_copy_two_v1_good {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (first second : Usize)
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_two_v1 initial ix infos seeds first second = .ok (answer,final))
    (hi : GoodLog initial) (hx : SafeIx ix) : GoodLog final := by
  dsimp only [logged] at h
  refine append_good initial final _ _ answer ?_ hi h
  intros
  exact hx

macro "system_good" : tactic => `(tactic|
  (apply Or.inl; solve_by_elim (maxDepth := 2)
    [SystemBuilt.create, SystemBuilt.transfer, SystemBuilt.allocate, SystemBuilt.assign,
     SystemBuilt.createSeed, SystemBuilt.allocateSeed, SystemBuilt.assignSeed]))

syntax "chain_good" : tactic
macro_rules
| `(tactic| chain_good) => `(tactic|
  first
  | assumption
  | system_good
  | (apply invoke_good <;> chain_good)
  | (apply invoke_signed_good <;> chain_good)
  | (apply invoke_copy_v1_good <;> chain_good)
  | (apply invoke_copy_two_v1_good <;> chain_good)
  | (apply invoke_signed_copy_v1_good <;> chain_good)
  | (apply invoke_signed_copy_owner_and_account_v1_good <;> chain_good)
  | (apply invoke_signed_copy_two_v1_good <;> chain_good))

theorem safe_create_pda {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Std.Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice Std.U8)) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_v1 (logged inst) runtime payer payer_owner account system_program_account exact_bytes owner signer_seeds = .ok (answer,final))
    (hi : GoodLog runtime) : GoodLog final := by
  unfold processor.create_or_allocate_pda_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he
       chain_good)
    | chain_good
  all_goals system_good

#check @safe_create_pda
#print axioms safe_create_pda
end AspisRefine.Pool.VaultConfig

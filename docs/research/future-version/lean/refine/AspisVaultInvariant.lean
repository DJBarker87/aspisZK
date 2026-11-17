import AspisVaultConfig21

namespace AspisRefine.Pool.VaultConfig
open Aeneas Aeneas.Std AspisX2 Logged28

/-- Source execution evidence only. Every constructor stores an equation of
one of the four actual emitted handlers, with an initially empty call log.
No constructor stores a configuration or no-administration assertion. -/
inductive SourceCall {R : Type} (inst : processor.PoolCpiRuntimeV1 R) : List (CallRecord R) → Prop where
  | initialize (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
      (data : Slice U8)  (rent : solana_rent.Rent) (r out : R)
      (answer : core.result.Result Unit solana_program_error.ProgramError) (log : List (CallRecord R))
      (run : pair_forest.process_pair_forest_initialize_with_runtime_v1 (logged inst) program accounts data rent (r,[]) =
        .ok (answer,(out,log))) : SourceCall inst log
  | checkpoint (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
      (data : Slice U8)  (rent : solana_rent.Rent) (r out : R)
      (answer : core.result.Result Unit solana_program_error.ProgramError) (log : List (CallRecord R))
      (run : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 (logged inst) program accounts data rent (r,[]) =
        .ok (answer,(out,log))) : SourceCall inst log
  | deposit (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
      (data : Slice U8)  (rent : solana_rent.Rent) (r out : R)
      (answer : core.result.Result Unit solana_program_error.ProgramError) (log : List (CallRecord R))
      (run : pair_forest.process_pair_forest_deposit_with_runtime_v1 (logged inst) program accounts data rent (r,[]) =
        .ok (answer,(out,log))) : SourceCall inst log
  | terminal (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
      (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r out : R)
      (answer : core.result.Result Unit solana_program_error.ProgramError) (log : List (CallRecord R))
      (run : pair_forest.process_pair_forest_terminal_v1 (logged inst) program accounts data slot rent (r,[]) =
        .ok (answer,(out,log))) : SourceCall inst log

theorem source_call_safe {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (log : List (CallRecord R)) (source : SourceCall inst log) :
    ∀ entry ∈ log, SafeIx (instruction entry) := by
  cases source with
  | initialize program accounts data rent r out answer log run =>
    exact safe_pair_forest_process_pair_forest_initialize_with_runtime_v1 inst program accounts data rent (r,[]) answer (out,log) run (by intro e he; cases he)
  | checkpoint program accounts data rent r out answer log run =>
    exact safe_pair_forest_process_pair_forest_checkpoint_with_runtime_v1 inst program accounts data rent (r,[]) answer (out,log) run (by intro e he; cases he)
  | deposit program accounts data rent r out answer log run =>
    exact safe_pair_forest_process_pair_forest_deposit_with_runtime_v1 inst program accounts data rent (r,[]) answer (out,log) run (by intro e he; cases he)
  | terminal program accounts data slot rent r out answer log run =>
    exact safe_pair_forest_process_pair_forest_terminal_v1 inst program accounts data slot rent (r,[]) (out,log) answer run (by intro e he; cases he)

variable (create : AspisContracts.SdkInstructionBuilders.poolCreateAccount)
variable (transfer : AspisContracts.SdkInstructionBuilders.poolTransfer)
variable (allocate : AspisContracts.SdkInstructionBuilders.poolAllocate)
variable (assign : AspisContracts.SdkInstructionBuilders.poolAssign)
variable (createSeed : AspisContracts.SdkInstructionBuilders.poolCreateAccountWithSeed)
variable (allocateSeed : AspisContracts.SdkInstructionBuilders.poolAllocateWithSeed)
variable (assignSeed : AspisContracts.SdkInstructionBuilders.poolAssignWithSeed)
variable (distinctIds : AspisContracts.SdkConstant.poolSystemTokenDistinct)

include create transfer allocate assign createSeed allocateSeed assignSeed distinctIds in
theorem source_history_no_admin {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (logs : List (List (CallRecord R)))
    (history : ∀ log ∈ logs, SourceCall inst log) :
    ∀ entry ∈ logs.flatten, ¬ Administrative (instruction entry) := by
  intro entry member
  obtain ⟨log,hl,he⟩ := List.mem_flatten.mp member
  exact safe_no_admin create transfer allocate assign createSeed allocateSeed assignSeed distinctIds _ (source_call_safe inst log (history log hl) entry he)

include create transfer allocate assign createSeed allocateSeed assignSeed distinctIds in
/-- Configuration invariant for complete source-covered physical intervals.
The SDK hypotheses are existing external-item contracts. The only persistence
boundary is the explicitly unadopted RuntimeFaithful31 interpretation.
Conservation and adoption of any row are outside this theorem. -/
theorem pool_vault_configuration_invariant {Physical R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (logs : List (List (CallRecord R)))
    (history : ∀ log ∈ logs, SourceCall inst log)
    (physicalStep : Physical → Physical → Prop) (read : Physical → Image)
    (tokenProgram pda : solana_pubkey.Pubkey)
    (faithful : RuntimeFaithful31 physicalStep read pda logs.flatten)
    (before after : Physical) (base : Configured tokenProgram pda (read before))
    (run : physicalStep before after) : Configured tokenProgram pda (read after) := by
  exact physical_persistence physicalStep read tokenProgram pda logs.flatten faithful
    (source_history_no_admin create transfer allocate assign createSeed allocateSeed assignSeed distinctIds inst logs history) before after base run

#check @source_call_safe
#print axioms source_call_safe
#check @source_history_no_admin
#print axioms source_history_no_admin
#check @pool_vault_configuration_invariant
#print axioms pool_vault_configuration_invariant
end AspisRefine.Pool.VaultConfig

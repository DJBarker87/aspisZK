import AspisVaultNoAdministrativeCpi
import AspisVaultLogSimulation
import AspisVaultInitialization
import AspisVaultPersistence

namespace AspisRefine.Pool.VaultConfig
open Aeneas Aeneas.Std AspisX2 Logged28

theorem projected_return_log {R A : Type} (left : Result (A × (R × List (CallRecord R))))
    (right : Result (A × R)) (answer : A) (out : R)
    (projection : Projects eraseState left right) (h : right = .ok (answer,out)) :
    ∃ log, left = .ok (answer,(out,log)) := by
  unfold Projects at projection
  rw [h] at projection
  obtain ⟨⟨a,s,log⟩,hc,he⟩ := bind_ok_inv _ _ _ projection
  have he := Result.ok_injective he
  dsimp only [eraseState] at he
  cases he
  exact ⟨log,hc⟩

variable (create : AspisContracts.SdkInstructionBuilders.poolCreateAccount)
variable (transfer : AspisContracts.SdkInstructionBuilders.poolTransfer)
variable (allocate : AspisContracts.SdkInstructionBuilders.poolAllocate)
variable (assign : AspisContracts.SdkInstructionBuilders.poolAssign)
variable (createSeed : AspisContracts.SdkInstructionBuilders.poolCreateAccountWithSeed)
variable (allocateSeed : AspisContracts.SdkInstructionBuilders.poolAllocateWithSeed)
variable (assignSeed : AspisContracts.SdkInstructionBuilders.poolAssignWithSeed)
variable (distinctIds : AspisContracts.SdkConstant.poolSystemTokenDistinct)

include create transfer allocate assign createSeed allocateSeed assignSeed distinctIds in
theorem as8i_no_administrative_cpi {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)  (rent : solana_rent.Rent) (r out : R)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : pair_forest.process_pair_forest_initialize_with_runtime_v1 inst program accounts data rent r = .ok (answer,out)) :
    ∃ log, pair_forest.process_pair_forest_initialize_with_runtime_v1 (logged inst) program accounts data rent
        (r,[]) = .ok (answer,(out,log)) ∧
      ∀ entry ∈ log, ¬ Administrative (instruction entry) := by
  obtain ⟨log,hl⟩ := projected_return_log _ _ answer out
    (sim_pair_forest_process_pair_forest_initialize_with_runtime_v1 inst program accounts data rent r []) h
  have good := safe_pair_forest_process_pair_forest_initialize_with_runtime_v1 inst program accounts data rent (r,[]) answer (out,log) hl (by intro e he; cases he)
  exact ⟨log,hl,good_log_no_admin create transfer allocate assign createSeed allocateSeed assignSeed distinctIds (out,log) good⟩

#check @as8i_no_administrative_cpi
#print axioms as8i_no_administrative_cpi

include create transfer allocate assign createSeed allocateSeed assignSeed distinctIds in
theorem as8c_no_administrative_cpi {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)  (rent : solana_rent.Rent) (r out : R)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst program accounts data rent r = .ok (answer,out)) :
    ∃ log, pair_forest.process_pair_forest_checkpoint_with_runtime_v1 (logged inst) program accounts data rent
        (r,[]) = .ok (answer,(out,log)) ∧
      ∀ entry ∈ log, ¬ Administrative (instruction entry) := by
  obtain ⟨log,hl⟩ := projected_return_log _ _ answer out
    (sim_pair_forest_process_pair_forest_checkpoint_with_runtime_v1 inst program accounts data rent r []) h
  have good := safe_pair_forest_process_pair_forest_checkpoint_with_runtime_v1 inst program accounts data rent (r,[]) answer (out,log) hl (by intro e he; cases he)
  exact ⟨log,hl,good_log_no_admin create transfer allocate assign createSeed allocateSeed assignSeed distinctIds (out,log) good⟩

#check @as8c_no_administrative_cpi
#print axioms as8c_no_administrative_cpi

include create transfer allocate assign createSeed allocateSeed assignSeed distinctIds in
theorem as8d_no_administrative_cpi {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)  (rent : solana_rent.Rent) (r out : R)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : pair_forest.process_pair_forest_deposit_with_runtime_v1 inst program accounts data rent r = .ok (answer,out)) :
    ∃ log, pair_forest.process_pair_forest_deposit_with_runtime_v1 (logged inst) program accounts data rent
        (r,[]) = .ok (answer,(out,log)) ∧
      ∀ entry ∈ log, ¬ Administrative (instruction entry) := by
  obtain ⟨log,hl⟩ := projected_return_log _ _ answer out
    (sim_pair_forest_process_pair_forest_deposit_with_runtime_v1 inst program accounts data rent r []) h
  have good := safe_pair_forest_process_pair_forest_deposit_with_runtime_v1 inst program accounts data rent (r,[]) answer (out,log) hl (by intro e he; cases he)
  exact ⟨log,hl,good_log_no_admin create transfer allocate assign createSeed allocateSeed assignSeed distinctIds (out,log) good⟩

#check @as8d_no_administrative_cpi
#print axioms as8d_no_administrative_cpi

include create transfer allocate assign createSeed allocateSeed assignSeed distinctIds in
theorem asq8_no_administrative_cpi {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r out : R)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : pair_forest.process_pair_forest_terminal_v1 inst program accounts data slot rent r = .ok (answer,out)) :
    ∃ log, pair_forest.process_pair_forest_terminal_v1 (logged inst) program accounts data slot rent
        (r,[]) = .ok (answer,(out,log)) ∧
      ∀ entry ∈ log, ¬ Administrative (instruction entry) := by
  obtain ⟨log,hl⟩ := projected_return_log _ _ answer out
    (handler_simulation inst program accounts data slot rent r []) h
  have good := safe_pair_forest_process_pair_forest_terminal_v1 inst program accounts data slot rent (r,[]) (out,log) answer hl (by intro e he; cases he)
  exact ⟨log,hl,good_log_no_admin create transfer allocate assign createSeed allocateSeed assignSeed distinctIds (out,log) good⟩

#check @asq8_no_administrative_cpi
#print axioms asq8_no_administrative_cpi

#check @projected_return_log
#print axioms projected_return_log
end AspisRefine.Pool.VaultConfig

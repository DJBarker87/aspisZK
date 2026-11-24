import AspisCheckpointRunStored60

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix77
open Aeneas Aeneas.Std AspisX2

theorem checkpoint_reuse77 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (planned : pair_forest.PlannedPairForestCheckpointAccountsV1) (runtime : R) :
    pair_forest.create_checkpoint_account_if_needed_v1 inst program accounts planned
      processor.FreshPdaPreparationV1.ProgramOwnedZeroed runtime = .ok (.Ok none, runtime) := by
  simp [pair_forest.create_checkpoint_account_if_needed_v1,
    processor.FreshPdaPreparationV1.Insts.CoreCmpPartialEqFreshPdaPreparationV1.eq,
    processor.FreshPdaPreparationV1.read_discriminant, bind_tc_eq]

#print axioms checkpoint_reuse77
end AspisRefine.BorrowFix77
end

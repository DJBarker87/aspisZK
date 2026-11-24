import AspisCheckpointReuse77

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix78
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix12

theorem checkpoint_writes78
    (checkpoint master : solana_account_info.AccountInfo)
    (checkpointImage : Array U8 192#usize) (masterImage : Array U8 384#usize)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (masterBytes : Array U8 384#usize)
    (borrow : solana_account_info.AccountInfo.try_borrow_data master = .ok (.Ok guard, release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice masterBytes))
    (writeCheckpoint : account_write.write_account_data_v1 checkpoint 0#usize
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
      (Array.to_slice checkpointImage) = .ok (.Ok ()))
    (writeMaster : account_write.write_account_data_v1 master 0#usize
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
      (Array.to_slice masterImage) = .ok (.Ok ())) :
    pair_forest.write_checkpoint_accounts_v1 checkpoint master 192#usize checkpointImage masterImage = .ok (.Ok ()) := by
  simp only [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES] at writeCheckpoint
  simp only [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES] at writeMaster
  have masterLen := length_from_borrow12 master guard release _ borrow read
  simp only [array_len12] at masterLen
  have sub192 : Usize.wrapping_sub 192#usize 0#usize = 192#usize := by
    apply UScalar.eq_of_val_eq
    simpa using small_sub12 (192#usize) (0#usize) (by decide)
  have sub384 : Usize.wrapping_sub 384#usize 0#usize = 384#usize := by
    apply UScalar.eq_of_val_eq
    simpa using small_sub12 (384#usize) (0#usize) (by decide)
  simp [pair_forest.write_checkpoint_accounts_v1, masterLen,
    pair_forest.write_range_fits_v1, writeCheckpoint, writeMaster, array_len12, sub192, sub384,
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES,
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
    core.result.Result.Insts.CoreOpsTry.branch, lift, bind_tc_eq]

#print axioms checkpoint_writes78
end AspisRefine.BorrowFix78
end

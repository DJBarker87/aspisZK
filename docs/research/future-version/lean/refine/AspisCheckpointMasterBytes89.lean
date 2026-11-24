import AspisCheckpointDecodersOnTable86

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix89
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix76

theorem checkpoint_master_bytes89
    (table : Fin 12 → solana_account_info.AccountInfo)
    (info : solana_account_info.AccountInfo) (program : solana_pubkey.Pubkey)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (bytes : Array U8 32#usize)
    (tableMaster : table 0 = CheckpointMasterInfo76 info program)
    (masterBytes : solana_pubkey.Pubkey.to_bytes info.key = .ok master.identity.pool)
    (laneBytes : solana_pubkey.Pubkey.to_bytes (table 0).key = .ok bytes) :
    bytes = master.identity.pool := by
  have h : (table 0).key = info.key := by simp [tableMaster, CheckpointMasterInfo76]
  rw [h, masterBytes] at laneBytes
  simpa using laneBytes.symm

#print axioms checkpoint_master_bytes89
end AspisRefine.BorrowFix89
end

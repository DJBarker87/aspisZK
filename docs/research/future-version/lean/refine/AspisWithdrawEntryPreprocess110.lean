import AspisCheckpointEntryCells104
import AspisWithdrawLayer2Plug18

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix110
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.BorrowFix104 AspisRefine.Pool.VaultConfig.Sequence13

/-- A withdrawal entry cell reflects the preceding transaction's committed
image when preprocessing cannot change the Pool-owned account's data. -/
theorem withdraw_entry_from_checkpoint110
    (system pool : solana_pubkey.Pubkey) (checkpoint withdrawal : ObservedTransaction13)
    (root : Execution21) (cells : PoolCellBytes)
    (accounts : Slice solana_account_info.AccountInfo) (i : Usize)
    (account : solana_account_info.AccountInfo)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system withdrawal.1)
    (different : pool ≠ system)
    (rootEnumeration : withdrawal.1.instructions = withdrawal.2.map Prod.fst)
    (soleRoot : withdrawal.2.map Prod.fst = [root])
    (threading : Thread21 withdrawal.1.instructions withdrawal.1.entry withdrawal.1.tentative)
    (transactions : Transactions13 [checkpoint, withdrawal] checkpoint.1.before withdrawal.1.after)
    (owner : (root.pre account.key).copied_owner = pool)
    (entry : AspisContracts.EntryData cells accounts root)
    (index : Slice.index_usize accounts i = .ok account) :
    cells account.data = (checkpoint.1.after account.key).copied_data.deref := by
  have rootList : withdrawal.1.instructions = [root] := rootEnumeration.trans soleRoot
  have rootEntry : root.pre = withdrawal.1.entry := by
    rw [rootList] at threading
    cases threading with | cons _ _ _ _ h _ => exact h
  have before : withdrawal.1.before = checkpoint.1.after := transactions.2.1
  have own : (withdrawal.1.before account.key).copied_owner = pool := by
    have h := (preprocess.2 account.key).1
    rw [← rootEntry] at h
    exact h.symm.trans owner
  have data : (withdrawal.1.entry account.key).copied_data =
      (withdrawal.1.before account.key).copied_data := by
    rcases (preprocess.2 account.key).2 with frame | nonce
    · exact frame
    · exact False.elim (different (own.symm.trans nonce))
  rw [entry i account index, rootEntry, data, before]

#print axioms withdraw_entry_from_checkpoint110
end AspisRefine.BorrowFix110
end

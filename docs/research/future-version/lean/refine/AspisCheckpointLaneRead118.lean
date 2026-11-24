import AspisWithdrawEntryPreprocess110
import AspisPoolHashLaneDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix118
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.BorrowFix104 AspisRefine.BorrowFix110
open AspisRefine.Pool.VaultConfig.Sequence13
open aspis_statement.pool_v1.pair_forest_accounts

/-- Separate invocation cells observe the same lane bytes when the checkpoint
frame and the transaction threading connect their physical states. -/
theorem checkpoint_withdraw_lane_read118
    (system pool : solana_pubkey.Pubkey) (checkpoint withdrawal : ObservedTransaction13)
    (ckRoot wdRoot : Execution21) (ckCells wdCells : PoolCellBytes)
    (ckAccounts wdAccounts : Slice solana_account_info.AccountInfo)
    (ckLane wdLane : solana_account_info.AccountInfo) (ci wi : Usize)
    (cg wg : core.cell.Ref (Slice U8))
    (cr wr : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (cb wb : Slice U8)
    (sameKey : ckLane.key = wdLane.key)
    (ckEnumeration : checkpoint.1.instructions = checkpoint.2.map Prod.fst)
    (ckSole : checkpoint.2.map Prod.fst = [ckRoot])
    (ckThread : Thread21 checkpoint.1.instructions checkpoint.1.entry checkpoint.1.tentative)
    (frame : (checkpoint.1.after ckLane.key).copied_data = (checkpoint.1.entry ckLane.key).copied_data)
    (ckEntry : AspisContracts.EntryData ckCells ckAccounts ckRoot)
    (ckCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried ckCells)
    (ckIndex : Slice.index_usize ckAccounts ci = .ok ckLane)
    (ckBorrow : solana_account_info.AccountInfo.try_borrow_data ckLane = .ok (.Ok cg,cr))
    (ckRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref cg = .ok cb)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system withdrawal.1)
    (different : pool ≠ system)
    (wdEnumeration : withdrawal.1.instructions = withdrawal.2.map Prod.fst)
    (wdSole : withdrawal.2.map Prod.fst = [wdRoot])
    (wdThread : Thread21 withdrawal.1.instructions withdrawal.1.entry withdrawal.1.tentative)
    (transactions : Transactions13 [checkpoint, withdrawal] checkpoint.1.before withdrawal.1.after)
    (owner : (wdRoot.pre wdLane.key).copied_owner = pool)
    (wdEntry : AspisContracts.EntryData wdCells wdAccounts wdRoot)
    (wdCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried wdCells)
    (wdIndex : Slice.index_usize wdAccounts wi = .ok wdLane)
    (wdBorrow : solana_account_info.AccountInfo.try_borrow_data wdLane = .ok (.Ok wg,wr))
    (wdRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref wg = .ok wb) :
    cb = wb := by
  have ckList : checkpoint.1.instructions = [ckRoot] := ckEnumeration.trans ckSole
  have ckRootEntry : ckRoot.pre = checkpoint.1.entry := by
    rw [ckList] at ckThread
    cases ckThread with | cons _ _ _ _ h _ => exact h
  have c := checkpoint_entry_cell104 ckCells ckAccounts ckRoot ci ckLane cg cr cb ckCarried ckEntry ckIndex ckBorrow ckRead
  have w := withdraw_entry_from_checkpoint110 system pool checkpoint withdrawal wdRoot wdCells wdAccounts wi wdLane
    preprocess different wdEnumeration wdSole wdThread transactions owner wdEntry wdIndex
  have wc := wdCarried wdLane wg wr wb wdBorrow wdRead
  rw [ckRootEntry] at c
  rw [← sameKey, frame] at w
  exact c.trans (w.symm.trans wc.symm)

#print axioms checkpoint_withdraw_lane_read118
end AspisRefine.BorrowFix118
end

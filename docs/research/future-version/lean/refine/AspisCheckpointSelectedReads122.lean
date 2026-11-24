import AspisCheckpointSelectedFrame119
import AspisCheckpointEndpoint107
import AspisWithdrawEntryPreprocess110

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix122
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.BorrowFix104 AspisRefine.BorrowFix107 AspisRefine.BorrowFix110 AspisRefine.BorrowFix119
open AspisRefine.Pool.VaultConfig.Sequence13

/-- A selected lane's two borrow reads agree across the checkpoint transaction. -/
theorem checkpoint_selected_reads122
    (system pool : solana_pubkey.Pubkey) (checkpoint withdrawal : ObservedTransaction13)
    (cr wr : Execution21) (cc wc : PoolCellBytes)
    (ca wa : Slice solana_account_info.AccountInfo)
    (table : Fin 12 → solana_account_info.AccountInfo) (i : Fin 8)
    (ckAccount wAccount : solana_account_info.AccountInfo) (ci wi : Usize)
    (cg wg : core.cell.Ref (Slice U8))
    (crel wrel : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (cb wb : Slice U8)
    (unique : Function.Injective (fun j => (table j).key))
    (ckKey : ckAccount.key = (table ⟨i.val + 1, by omega⟩).key)
    (wKey : wAccount.key = ckAccount.key)
    (frame : ∀ key, key ≠ (table 9).key → key ≠ (table 0).key →
      (checkpoint.1.after key).copied_data = (checkpoint.1.entry key).copied_data)
    (committed : checkpoint.1.committed = true)
    (ce : checkpoint.1.instructions = checkpoint.2.map Prod.fst)
    (cs : checkpoint.2.map Prod.fst = [cr])
    (ct : Thread21 checkpoint.1.instructions checkpoint.1.entry checkpoint.1.tentative)
    (ccarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cc)
    (centry : AspisContracts.EntryData cc ca cr)
    (cindex : Slice.index_usize ca ci = .ok ckAccount)
    (cborrow : solana_account_info.AccountInfo.try_borrow_data ckAccount = .ok (.Ok cg,crel))
    (cread : core.cell.Ref.Insts.CoreOpsDerefDeref.deref cg = .ok cb)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system withdrawal.1)
    (different : pool ≠ system)
    (we : withdrawal.1.instructions = withdrawal.2.map Prod.fst)
    (ws : withdrawal.2.map Prod.fst = [wr])
    (wt : Thread21 withdrawal.1.instructions withdrawal.1.entry withdrawal.1.tentative)
    (transactions : Transactions13 [checkpoint, withdrawal] checkpoint.1.before withdrawal.1.after)
    (owner : (wr.pre wAccount.key).copied_owner = pool)
    (wentry : AspisContracts.EntryData wc wa wr)
    (wcarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried wc)
    (windex : Slice.index_usize wa wi = .ok wAccount)
    (wborrow : solana_account_info.AccountInfo.try_borrow_data wAccount = .ok (.Ok wg,wrel))
    (wread : core.cell.Ref.Insts.CoreOpsDerefDeref.deref wg = .ok wb) :
    cb = wb := by
  have cp := checkpoint_entry_cell104 cc ca cr ci ckAccount cg crel cb ccarried centry cindex cborrow cread
  have ep := (checkpoint_endpoint107 cr checkpoint committed ce cs ct).1
  have wp := withdraw_entry_from_checkpoint110 system pool checkpoint withdrawal wr wc wa wi wAccount
    preprocess different we ws wt transactions owner wentry windex
  have ww := wcarried wAccount wg wrel wb wborrow wread
  have fr := checkpoint_selected_frame119 table unique checkpoint frame i
  rw [ep, ckKey] at cp
  rw [wKey, ckKey] at wp
  exact cp.trans ((congrArg (fun x => x.deref) fr).symm.trans (wp.symm.trans ww.symm))

#print axioms checkpoint_selected_reads122
end AspisRefine.BorrowFix122
end

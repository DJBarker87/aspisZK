import AspisCheckpointSelectedFrame119
import AspisWithdrawEntryPreprocess110

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix120
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.BorrowFix104 AspisRefine.BorrowFix110 AspisRefine.BorrowFix119
open AspisRefine.Pool.VaultConfig.Sequence13

/-- The selected checkpoint lane's borrow and the subsequent withdrawal borrow
read the same bytes, through the transaction frame and runtime preprocessing. -/
theorem checkpoint_selected_reads120
    (system pool : solana_pubkey.Pubkey) (checkpoint withdrawal : ObservedTransaction13)
    (ckroot wroot : Execution21) (ckcells wcells : PoolCellBytes)
    (ckaccounts waccounts : Slice solana_account_info.AccountInfo)
    (table : Fin 12 → solana_account_info.AccountInfo) (i : Fin 8)
    (unique : Function.Injective (fun j => (table j).key))
    (wa : solana_account_info.AccountInfo) (ci wi : Usize)
    (cg wg : core.cell.Ref (Slice U8))
    (cr wr : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (cb wb : Slice U8)
    (keys : wa.key = (table ⟨i.val + 1, by omega⟩).key)
    (frame : ∀ key, key ≠ (table 9).key → key ≠ (table 0).key →
      (checkpoint.1.after key).copied_data = (checkpoint.1.entry key).copied_data)
    (ckEnumeration : checkpoint.1.instructions = checkpoint.2.map Prod.fst)
    (ckSole : checkpoint.2.map Prod.fst = [ckroot])
    (ckThread : Thread21 checkpoint.1.instructions checkpoint.1.entry checkpoint.1.tentative)
    (ckEntry : AspisContracts.EntryData ckcells ckaccounts ckroot)
    (ckCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried ckcells)
    (ckIndex : Slice.index_usize ckaccounts ci = .ok (table ⟨i.val + 1, by omega⟩))
    (ckBorrow : solana_account_info.AccountInfo.try_borrow_data (table ⟨i.val + 1, by omega⟩) = .ok (.Ok cg,cr))
    (ckRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref cg = .ok cb)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system withdrawal.1)
    (different : pool ≠ system)
    (wEnumeration : withdrawal.1.instructions = withdrawal.2.map Prod.fst)
    (wSole : withdrawal.2.map Prod.fst = [wroot])
    (wThread : Thread21 withdrawal.1.instructions withdrawal.1.entry withdrawal.1.tentative)
    (transactions : Transactions13 [checkpoint, withdrawal] checkpoint.1.before withdrawal.1.after)
    (owner : (wroot.pre wa.key).copied_owner = pool)
    (wEntry : AspisContracts.EntryData wcells waccounts wroot)
    (wCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried wcells)
    (wIndex : Slice.index_usize waccounts wi = .ok wa)
    (wBorrow : solana_account_info.AccountInfo.try_borrow_data wa = .ok (.Ok wg,wr))
    (wRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref wg = .ok wb) :
    cb = wb := by
  have crd := checkpoint_entry_cell104 ckcells ckaccounts ckroot ci _ cg cr cb ckCarried ckEntry ckIndex ckBorrow ckRead
  have wrd := withdraw_entry_from_checkpoint110 system pool checkpoint withdrawal wroot wcells waccounts wi wa preprocess different wEnumeration wSole wThread transactions owner wEntry wIndex
  have wborrow := wCarried wa wg wr wb wBorrow wRead
  have rootEntry : ckroot.pre = checkpoint.1.entry := by
    rw [ckEnumeration.trans ckSole] at ckThread
    cases ckThread with | cons _ _ _ _ h _ => exact h
  have framed := checkpoint_selected_frame119 table unique checkpoint frame i
  rw [rootEntry] at crd
  rw [keys] at wrd
  exact crd.trans ((congrArg (fun x => x.deref) framed).symm.trans (wrd.symm.trans wborrow.symm))

#print axioms checkpoint_selected_reads120
end AspisRefine.BorrowFix120
end

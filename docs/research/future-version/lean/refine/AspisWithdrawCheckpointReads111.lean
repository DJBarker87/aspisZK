import AspisWithdrawEntryPreprocess110

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix111
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.BorrowFix104 AspisRefine.BorrowFix110
open AspisRefine.Pool.VaultConfig.Sequence13

/-- The two withdrawal borrow reads see the images committed by the preceding
checkpoint, when the account keys and runtime observations are connected. -/
theorem withdraw_checkpoint_reads111
    (system pool : solana_pubkey.Pubkey) (checkpoint withdrawal : ObservedTransaction13)
    (root : Execution21) (cells : PoolCellBytes)
    (accounts : Slice solana_account_info.AccountInfo)
    (master ck : solana_account_info.AccountInfo) (im ic : Usize)
    (gm gc : core.cell.Ref (Slice U8))
    (rm rc : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (mb cb mi ci : Slice U8)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system withdrawal.1)
    (different : pool ≠ system)
    (rootEnumeration : withdrawal.1.instructions = withdrawal.2.map Prod.fst)
    (soleRoot : withdrawal.2.map Prod.fst = [root])
    (threading : Thread21 withdrawal.1.instructions withdrawal.1.entry withdrawal.1.tentative)
    (transactions : Transactions13 [checkpoint, withdrawal] checkpoint.1.before withdrawal.1.after)
    (masterOwner : (root.pre master.key).copied_owner = pool)
    (ckOwner : (root.pre ck.key).copied_owner = pool)
    (entry : AspisContracts.EntryData cells accounts root)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (masterIndex : Slice.index_usize accounts im = .ok master)
    (ckIndex : Slice.index_usize accounts ic = .ok ck)
    (masterBorrow : solana_account_info.AccountInfo.try_borrow_data master = .ok (.Ok gm,rm))
    (ckBorrow : solana_account_info.AccountInfo.try_borrow_data ck = .ok (.Ok gc,rc))
    (masterRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref gm = .ok mb)
    (ckRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref gc = .ok cb)
    (masterImage : (checkpoint.1.after master.key).copied_data.deref.val = mi.val)
    (ckImage : (checkpoint.1.after ck.key).copied_data.deref.val = ci.val) :
    mb.val = mi.val ∧ cb.val = ci.val := by
  have m := withdraw_entry_from_checkpoint110 system pool checkpoint withdrawal root cells accounts im master
    preprocess different rootEnumeration soleRoot threading transactions masterOwner entry masterIndex
  have c := withdraw_entry_from_checkpoint110 system pool checkpoint withdrawal root cells accounts ic ck
    preprocess different rootEnumeration soleRoot threading transactions ckOwner entry ckIndex
  exact ⟨congrArg Slice.val ((carried master gm rm mb masterBorrow masterRead).trans m) |>.trans masterImage,
    congrArg Slice.val ((carried ck gc rc cb ckBorrow ckRead).trans c) |>.trans ckImage⟩

#print axioms withdraw_checkpoint_reads111
end AspisRefine.BorrowFix111
end

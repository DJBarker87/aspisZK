import contracts.S2TrustedSdkBorrow_poolTryBorrowDataBytes

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- The existing success-only borrow contract describes one snapshot. Two
instances of it cannot describe changed bytes at an account with a successful
emitted borrow/dereference. This is an interface limitation, not a property
of Solana execution or an assertion that a real handler cannot refine step. -/
theorem borrow_snapshots_agree
    (first second : solana_pubkey.Pubkey → Slice U8)
    (firstRead : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes first)
    (secondRead : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes second)
    (account : solana_account_info.AccountInfo) (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (bytes : Slice U8)
    (hb : solana_account_info.AccountInfo.try_borrow_data account = .ok (.Ok guard,release))
    (hd : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes) :
    first account.key = second account.key :=
  (firstRead account guard release bytes hb hd).symm.trans
    (secondRead account guard release bytes hb hd)

#print axioms borrow_snapshots_agree
end AspisRefine.Pool

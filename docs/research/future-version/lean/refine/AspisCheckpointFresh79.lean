import AspisCheckpointZeroed78

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix79
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10 AspisRefine.BorrowFix12 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

theorem checkpoint_fresh_reuse79 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (info : solana_account_info.AccountInfo)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (owner : info.owner = pool) (writable : info.is_writable = true)
    (executable : info.executable = false) (signer : info.is_signer = false)
    (borrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok guard, release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice (zeroBytes3 192#usize))) :
    processor.plan_fresh_program_pda info pool info.key 192#usize =
      .ok (.Ok processor.FreshPdaPreparationV1.ProgramOwnedZeroed) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have zero := page_zero3 192#usize
  simp [-List.reduceReplicate, processor.plan_fresh_program_pda,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    eqRow, owner, writable, executable, signer, borrow, read, array_len12, zero,
    lift, bind_tc_eq]

#print axioms checkpoint_fresh_reuse79
end AspisRefine.BorrowFix79
end

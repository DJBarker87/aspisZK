import AspisCheckpointWrites78
import AspisPoolHashBytes3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix78
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10 AspisRefine.BorrowFix12 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

theorem checkpoint_zeroed78 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (info : solana_account_info.AccountInfo) (rent : solana_rent.Rent)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (lamports : U64)
    (owner : info.owner = pool) (writable : info.is_writable = true) (executable : info.executable = false)
    (borrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok guard, release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice (zeroBytes3 192#usize)))
    (balance : solana_account_info.AccountInfo.impl.lamports info = .ok lamports)
    (exempt : solana_rent.Rent.is_exempt rent lamports 192#usize = .ok true) :
    pair_forest.checkpoint_zeroed_data_len_v1 pool info none rent = .ok (.Ok 192#usize) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have zero := page_zero3 192#usize
  simp [-List.reduceReplicate, pair_forest.checkpoint_zeroed_data_len_v1, pair_forest.require_program_owned_zeroed,
    history.require_program_account, core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default,
    eqRow, owner, writable, executable, borrow, read, array_len12, zero, balance, exempt,
    pair_forest.account_data_len_v1, aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES,
    core.result.Result.Insts.CoreOpsTry.branch, lift, bind_tc_eq]

#print axioms checkpoint_zeroed78
end AspisRefine.BorrowFix78
end

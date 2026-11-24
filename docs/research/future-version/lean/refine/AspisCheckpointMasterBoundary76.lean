import AspisDepositMasterEnvironment12

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix76
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10 AspisRefine.BorrowFix12
attribute [local instance] Classical.propDecidable

def CheckpointMasterInfo76 (info : solana_account_info.AccountInfo) (pool : solana_pubkey.Pubkey) :
    solana_account_info.AccountInfo :=
  { info with owner := pool, is_signer := false, is_writable := true, executable := false }

theorem checkpoint_master_from_image76
    (pool : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (bytes : Array U8 384#usize) (fixed : Fixed10)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (borrow : solana_account_info.AccountInfo.try_borrow_data (CheckpointMasterInfo76 info pool) = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice bytes))
    (decode : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1
      (Array.to_slice bytes) = .ok (.Ok master))
    (keyBytes : solana_pubkey.Pubkey.to_bytes info.key = .ok master.identity.pool)
    (pda : solana_pubkey.Pubkey.create_program_address (MasterSeeds12 master.identity.asset_mint master.bump)
      pool = .ok (.Ok info.key)) :
    pair_forest.decode_checkpoint_master_box_v1 pool (CheckpointMasterInfo76 info pool) = .ok (.Ok master) := by
  have eqRow := fixed.1
  have combinator := fixed.2.2.2.2.2.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold AspisContracts.CoreOptionResultCombinators.poolIsOkAnd at combinator
  simp only [CheckpointMasterInfo76] at borrow
  simp only [MasterSeeds12] at pda
  simp [pair_forest.decode_checkpoint_master_box_v1,pair_forest.decode_master_account,
    history.require_program_account,CheckpointMasterInfo76,core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.default,eqRow,borrow,read,decode,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    pair_forest.master_address_matches,registry.stored_bump_address_matches,
    MasterSeeds12,pda,combinator,
    registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool,
    registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool.call_once,
    core.convert.IntoFrom.into,keyBytes,lift,bind_tc_eq,
    core.array.equality.PartialEqArray.ne,core.array.equality.PartialEqArray.eq,
    core.slice.cmp.PartialEqSlice.eq,byte_zip_self12]


#print axioms checkpoint_master_from_image76
end AspisRefine.BorrowFix76
end

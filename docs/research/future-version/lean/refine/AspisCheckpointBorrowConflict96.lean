import AspisCheckpointRunObservations91
import AspisMasterCodec64
import contracts.S2TrustedSdkBorrow_PoolBorrowCarried

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix96
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12 AspisRefine.BorrowFix14 AspisRefine.BorrowFix60
open AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_borrow_conflict96
    (cells : PoolCellBytes) (pre post : solana_account_info.AccountInfo)
    (pg qg : Guard14) (pr qr : Release14)
    (before after : Array U8 384#usize)
    (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (bump : U8)
    (pool mint token deployment : Array U8 32#usize) (asset : U32)
    (nx : U64) (last : Array U64 8#usize)
    (sameCell : pre.data = post.data)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (pb : solana_account_info.AccountInfo.try_borrow_data pre = .ok (.Ok pg, pr))
    (pd : core.cell.Ref.Insts.CoreOpsDerefDeref.deref pg = .ok (Array.to_slice before))
    (qb : solana_account_info.AccountInfo.try_borrow_data post = .ok (.Ok qg, qr))
    (qd : core.cell.Ref.Insts.CoreOpsDerefDeref.deref qg = .ok (Array.to_slice after))
    (preDecode : decode_pool_v1_pair_forest_master_v1 (Array.to_slice before) =
      .ok (.Ok (masterValue3 id registry authority binding bump)))
    (postDecode : decode_pool_v1_pair_forest_master_v1 (Array.to_slice after) =
      .ok (.Ok (MasterValue60 pool mint token deployment registry authority binding asset bump nx last))) : False := by
  have hpre := carried pre pg pr (Array.to_slice before) pb pd
  have hpost := carried post qg qr (Array.to_slice after) qb qd
  have same : Array.to_slice before = Array.to_slice after := hpre.trans (sameCell ▸ hpost.symm)
  rw [same] at preDecode
  have values := core.result.Result.Ok.inj (Result.ok_injective (preDecode.symm.trans postDecode))
  have flags := congrArg (fun x : PoolV1PairForestMasterV1 => x.has_checkpoint) values
  simp [masterValue3, MasterValue60] at flags

#print axioms checkpoint_borrow_conflict96
end AspisRefine.BorrowFix96
end

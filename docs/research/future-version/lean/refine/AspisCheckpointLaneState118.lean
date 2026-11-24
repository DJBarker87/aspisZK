import AspisCheckpointLaneDecode118

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix118
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash3
open AspisRefine.BorrowFix104 AspisRefine.Pool.VaultConfig.Sequence13
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.incremental_merkle

/-- Frame and transaction threading identify the two decoded lane states. -/
theorem checkpoint_withdraw_lane_state118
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
    (wdRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref wg = .ok wb)
    (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (masterC masterW : Array U8 32#usize) (idC idW bumpC bumpW : U8)
    (treeC treeW : Tree12) (empty : EmptyRoots12)
    (nonzeroC : masterC.val ≠ List.replicate 32 (0#u8))
    (nonzeroW : masterW.val ≠ List.replicate 32 (0#u8))
    (laneRangeC : idC.val < 8) (laneRangeW : idW.val < 8)
    (indexRangeC : treeC.next_leaf_index.val ≤ 2^20)
    (indexRangeW : treeW.next_leaf_index.val ≤ 2^20)
    (rootC : CanonicalWords11 treeC.root) (rootW : CanonicalWords11 treeW.root)
    (nodesC : CanonicalNodes12 treeC.frontier) (nodesW : CanonicalNodes12 treeW.frontier)
    (validC : IncrementalMerkleTreeV1.validate_with_empty_roots treeC empty = .ok (.Ok ()))
    (validW : IncrementalMerkleTreeV1.validate_with_empty_roots treeW empty = .ok (.Ok ()))
    (ckImage : cb = Array.to_slice (laneBytes3 masterC idC bumpC treeC))
    (wdImage : wb = Array.to_slice (laneBytes3 masterW idW bumpW treeW)) :
    (⟨bumpC, masterC, idC, treeC⟩ : PoolV1PairForestLaneStateV1) =
      ⟨bumpW, masterW, idW, treeW⟩ := by
  have reads := checkpoint_withdraw_lane_read118 system pool checkpoint withdrawal ckRoot wdRoot ckCells wdCells
    ckAccounts wdAccounts ckLane wdLane ci wi cg wg cr wr cb wb sameKey ckEnumeration ckSole ckThread
    frame ckEntry ckCarried ckIndex ckBorrow ckRead preprocess different wdEnumeration wdSole wdThread
    transactions owner wdEntry wdCarried wdIndex wdBorrow wdRead
  rw [ckImage, wdImage] at reads
  exact checkpoint_lane_decode_equal118 row masterC masterW idC idW bumpC bumpW treeC treeW empty
    nonzeroC nonzeroW laneRangeC laneRangeW indexRangeC indexRangeW rootC rootW nodesC nodesW validC validW reads

#print axioms checkpoint_withdraw_lane_state118
end AspisRefine.BorrowFix118
end

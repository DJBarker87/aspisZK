import AspisCheckpointImages121
import AspisCheckpointSelectedWithdraw124
import AspisCheckpointSelectedReads122
import AspisCheckpointSelectedFrame119
import AspisCheckpointSelectedDecode119
import AspisCheckpointEndpoint107
import AspisWithdrawEntryPreprocess110

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix127
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.BorrowFix122 AspisRefine.BorrowFix124 AspisRefine.BorrowFix121
open AspisRefine.BorrowFix60 AspisRefine.BorrowFix82 AspisRefine.PoolHash3 AspisRefine.PoolHash59 AspisRefine.PoolHash60
open aspis_statement.pool_v1.pair_forest_accounts
open AspisRefine.BorrowFix104 AspisRefine.BorrowFix107 AspisRefine.BorrowFix110 AspisRefine.BorrowFix119
open AspisRefine.Pool.VaultConfig.Sequence13

theorem checkpoint_selected_images127
    (system pool : solana_pubkey.Pubkey) (checkpoint withdrawal : ObservedTransaction13)
    (cr wr : Execution21) (cc wc : PoolCellBytes)
    (ca wa : Slice solana_account_info.AccountInfo)
    (table : Fin 12 → solana_account_info.AccountInfo) (i : Fin 8)
    (ckAccount wAccount : solana_account_info.AccountInfo) (ci wi : Usize)
    (cg wg : core.cell.Ref (Slice U8))
    (crel wrel : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (master wm : Array U8 32#usize) (b : Fin 8 → U8) (t : Fin 8 → AspisRefine.BorrowFix12.Tree12)
    (lanes : Array AspisRefine.PoolHash59.LaneState59 8#usize)
    (wid wbump : U8) (tree : AspisRefine.BorrowFix12.Tree12)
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
    (cread : core.cell.Ref.Insts.CoreOpsDerefDeref.deref cg = .ok (Array.to_slice (AspisRefine.PoolHash3.laneBytes3 master (UScalar.ofNat i.val (by scalar_tac)) (b i) (t i))))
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
    (wread : core.cell.Ref.Insts.CoreOpsDerefDeref.deref wg = .ok (Array.to_slice (AspisRefine.PoolHash3.laneBytes3 wm wid wbump tree)))
    (decoded : lanes.val = [⟨b 0,master,0#u8,t 0⟩,⟨b 1,master,1#u8,t 1⟩,
      ⟨b 2,master,2#u8,t 2⟩,⟨b 3,master,3#u8,t 3⟩,
      ⟨b 4,master,4#u8,t 4⟩,⟨b 5,master,5#u8,t 5⟩,
      ⟨b 6,master,6#u8,t 6⟩,⟨b 7,master,7#u8,t 7⟩])
    (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (empty : AspisRefine.BorrowFix12.EmptyRoots12)
    (cn : master.val ≠ List.replicate 32 (0#u8))
    (wn : wm.val ≠ List.replicate 32 (0#u8))
    (wrange : wid.val < 8) (cirange : (t i).next_leaf_index.val ≤ 2^20)
    (wirange : tree.next_leaf_index.val ≤ 2^20)
    (crange : AspisRefine.BorrowFix11.CanonicalWords11 (t i).root)
    (wroot : AspisRefine.BorrowFix11.CanonicalWords11 tree.root)
    (cf : AspisRefine.BorrowFix12.CanonicalNodes12 (t i).frontier)
    (wf : AspisRefine.BorrowFix12.CanonicalNodes12 tree.frontier)
    (cv : aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots (t i) empty = .ok (.Ok ()))
    (wv : aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots tree empty = .ok (.Ok ()))
    (inputs : pair_forest.TerminalInputsV1)
    (laneMaster : inputs.lane.master = wm) (laneId : inputs.lane.lane_id = wid)
    (laneBump : inputs.lane.bump = wbump) (laneTree : inputs.lane.tree = tree)
    (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (masterBump checkpointBump : U8)
    (root : AspisRefine.BorrowFix12.Digest12) (plan : PoolV1PairForestCheckpointPlanV1)
    (mi m : Array U8 384#usize) (image c : Array U8 192#usize)
    (asset : id.asset_id = 1#u32)
    (hp : plan_pool_v1_pair_forest_checkpoint_v1 (masterValue3 id registry authority binding masterBump) lanes root checkpointBump = .ok (.Ok plan))
    (hm : encode_pool_v1_pair_forest_master_v1 plan.next_master = .ok (.Ok mi))
    (hc : encode_pool_v1_pair_forest_checkpoint_v1 plan.checkpoint = .ok (.Ok image))
    (withdrawMaster : encode_pool_v1_pair_forest_master_v1
      (MasterValue60 id.pool id.asset_mint id.token_program id.deployment_domain registry authority binding 1#u32 masterBump 1#u64 (laneSequences82 lanes)) = .ok (.Ok m))
    (withdrawCheckpoint : encode_pool_v1_pair_forest_checkpoint_v1
      (CheckpointValue60 0#u64 (laneSequences82 lanes) root id.pool id.deployment_domain checkpointBump) = .ok (.Ok c)) :
    (lanes.val[i.val]'(by simp)) = inputs.lane ∧ m = mi ∧ c = image := by
  have lane := checkpoint_selected_withdraw124 system pool checkpoint withdrawal cr wr cc wc ca wa table i
    ckAccount wAccount ci wi cg wg crel wrel master wm b t lanes wid wbump tree unique ckKey wKey frame
    committed ce cs ct ccarried centry cindex cborrow cread preprocess different we ws wt transactions
    owner wentry wcarried windex wborrow wread decoded row empty cn wn wrange cirange wirange crange
    wroot cf wf cv wv inputs laneMaster laneId laneBump laneTree
  obtain ⟨me, ce⟩ := checkpoint_images121 id registry authority binding masterBump lanes root checkpointBump plan mi image asset hp hm hc
  have eqm : m = mi := by exact core.result.Result.Ok.inj (Result.ok_injective (withdrawMaster.symm.trans me))
  have eqc : c = image := by
    change encode_pool_v1_pair_forest_checkpoint_v1
      (CheckpointValue60 0#u64 (laneSequences82 lanes) root id.pool id.deployment_domain checkpointBump) = .ok (.Ok image) at ce
    exact core.result.Result.Ok.inj (Result.ok_injective (withdrawCheckpoint.symm.trans ce))
  exact ⟨lane, eqm, eqc⟩

#print axioms checkpoint_selected_images127
end AspisRefine.BorrowFix127
end

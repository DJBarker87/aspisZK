import AspisCheckpointFresh79
import AspisCheckpointAlias78
import AspisCheckpointPayer75
import AspisCheckpointEntry74

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix88
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10 AspisRefine.BorrowFix12 AspisRefine.PoolHash3
open AspisRefine.BorrowFix74 AspisRefine.BorrowFix75 AspisRefine.BorrowFix77 AspisRefine.BorrowFix78 AspisRefine.BorrowFix79

 theorem checkpoint_handler88 {R : Type} (inst : processor.PoolCpiRuntimeV1 R) (runtime : R)
    (fixed : Fixed10) (pool : solana_pubkey.Pubkey) (table : Fin 12 → solana_account_info.AccountInfo)
    (wire : Array U8 8#usize) (rent : solana_rent.Rent)
    (instructionRow : AspisContracts.CoreArraySliceOps.poolSharedSliceArrayNe74)
    (encoded : pair_forest.encode_pair_forest_checkpoint_instruction_v1 = .ok wire)
    (unique : Function.Injective (fun i => (table i).key))
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (system nativeLoader : solana_pubkey.Pubkey)
    (signer : (table 10).is_signer = true) (writable : (table 10).is_writable = true)
    (notExecutable : (table 10).executable = false) (payerOwner : (table 10).owner = system)
    (systemKey : (table 11).key = system) (systemOwner : (table 11).owner = nativeLoader)
    (systemExecutable : (table 11).executable = true) (systemSigner : (table 11).is_signer = false)
    (systemWritable : (table 11).is_writable = false)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (planned : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (plan : pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool (table 0) (checkpointLanes74 table) (table 9) = .ok (.Ok planned))
    (key : planned.checkpoint = (table 9).key)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (owner : (table 9).owner = pool) (ckWritable : (table 9).is_writable = true)
    (executable : (table 9).executable = false) (ckSigner : (table 9).is_signer = false)
    (borrow : solana_account_info.AccountInfo.try_borrow_data (table 9) = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice (zeroBytes3 192#usize)))
    (lamports : U64) (balance : solana_account_info.AccountInfo.impl.lamports (table 9) = .ok lamports)
    (exempt : solana_rent.Rent.is_exempt rent lamports 192#usize = .ok true)
    (mg : core.cell.Ref (Slice U8))
    (mr : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (masterImage : Array U8 384#usize)
    (mborrow : solana_account_info.AccountInfo.try_borrow_data (table 0) = .ok (.Ok mg,mr))
    (mread : core.cell.Ref.Insts.CoreOpsDerefDeref.deref mg = .ok (Array.to_slice masterImage))
    (wc : account_write.write_account_data_v1 (table 9) 0#usize aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES (Array.to_slice planned.checkpoint_image) = .ok (.Ok ()))
    (wm : account_write.write_account_data_v1 (table 0) 0#usize aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES (Array.to_slice planned.next_master_image) = .ok (.Ok ())) :
    pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst pool (checkpointTable74 table) (Array.to_slice wire) rent runtime = .ok (.Ok (), runtime) := by
  have hi := checkpoint_instruction74 instructionRow wire encoded
  have hc := checkpoint_table_count74 table
  have hu := checkpoint_table_unique74 table unique fixed.1 bytesRow
  obtain ⟨v0,v9,v10,v11,vl⟩ := checkpoint_table_views74 table
  change core.slice.index.SliceIndexRangeUsizeSlice.index {start := 1#usize, «end» := 9#usize} (checkpointTable74 table) = .ok (checkpointLanes74 table) at vl
  have hp := checkpoint_payer75 table fixed.1 system nativeLoader signer writable notExecutable payerOwner systemKey systemOwner systemExecutable systemSigner systemWritable systemId nativeId
  have hf := checkpoint_fresh_reuse79 fixed pool (table 9) guard release owner ckWritable executable ckSigner borrow read
  have hz := checkpoint_zeroed78 fixed pool (table 9) rent guard release lamports owner ckWritable executable borrow read balance exempt
  have hw := checkpoint_writes78 (table 9) (table 0) planned.checkpoint_image planned.next_master_image mg mr masterImage mborrow mread wc wm
  have hr := checkpoint_reuse77 inst pool (checkpointTable74 table) planned runtime
  have add : Usize.wrapping_add 1#usize 8#usize = 9#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  simp [pair_forest.process_pair_forest_checkpoint_with_runtime_v1, hi, hc, hu, v0, v9, v10, v11, vl, hp, plan, key, hf, hr, hz, hw, add, pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX, aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT, aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES, core.result.Result.Insts.CoreOpsTry.branch, lift, bind_tc_eq]

#print axioms checkpoint_handler88
end AspisRefine.BorrowFix88
end

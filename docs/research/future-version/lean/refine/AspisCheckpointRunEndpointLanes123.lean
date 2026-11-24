import AspisCheckpointEndpoint107
import AspisCheckpointMasterBytes89
import AspisCheckpointLaneFacts89
import AspisCheckpointHandler89
import AspisCheckpointPlanningJoin86

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix123
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash59
open AspisRefine.Payment AspisRefine.BorrowFix104 AspisRefine.BorrowFix106 AspisRefine.BorrowFix107
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix89
open AspisRefine.BorrowFix74 AspisRefine.BorrowFix75 AspisRefine.BorrowFix76 AspisRefine.BorrowFix86
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_run_endpoint_lanes123 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (rent : solana_rent.Rent) (runtime : R)
    (fixed : Fixed10)
    (pool : solana_pubkey.Pubkey) (table : Fin 12 → solana_account_info.AccountInfo)
    (info : solana_account_info.AccountInfo)
    (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (bump : U8)
    (masterImage : Array U8 384#usize) (mg : Guard14) (mr : Release14)
    (masterTable : table 0 = CheckpointMasterInfo76 info pool)
    (mborrow : solana_account_info.AccountInfo.try_borrow_data (CheckpointMasterInfo76 info pool) = .ok (.Ok mg,mr))
    (mread : core.cell.Ref.Insts.CoreOpsDerefDeref.deref mg = .ok (Array.to_slice masterImage))
    (mdecode : decode_pool_v1_pair_forest_master_v1 (Array.to_slice masterImage) = .ok (.Ok (masterValue3 id registry authority binding bump)))
    (mkey : solana_pubkey.Pubkey.to_bytes info.key = .ok (masterValue3 id registry authority binding bump).identity.pool)
    (mpda : solana_pubkey.Pubkey.create_program_address (MasterSeeds12 (masterValue3 id registry authority binding bump).identity.asset_mint (masterValue3 id registry authority binding bump).bump) pool = .ok (.Ok info.key))
    (masterBytes : Array U8 32#usize) (empty : EmptyRoots12)
    (nonzero : NonzeroBytes18 masterBytes)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (keyBytes : solana_pubkey.Pubkey.to_bytes (table 0).key = .ok masterBytes)
    (bump0 : U8) (tree0 : Tree12)
    (positive0 : 0 < tree0.next_leaf_index.val) (range0 : tree0.next_leaf_index.val ≤ 1048576)
    (canonical0 : CanonicalWords11 tree0.root) (nodes0 : CanonicalNodes12 tree0.frontier)
    (shape0 : FrontierShape12 tree0.next_leaf_index tree0.frontier empty)
    (owner0 : (table 1).owner = pool) (writable0 : (table 1).is_writable = false)
    (signer0 : (table 1).is_signer = false) (executable0 : (table 1).executable = false)
    (guard0 : Guard14) (release0 : Release14)
    (borrow0 : solana_account_info.AccountInfo.try_borrow_data (table 1) = .ok (.Ok guard0,release0))
    (read0 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard0 =
      .ok (Array.to_slice (laneBytes3 masterBytes 0#u8 bump0 tree0)))
    (pda0 : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes 0#u8 bump0) pool = .ok (.Ok (table 1).key))
    (bump1 : U8) (tree1 : Tree12)
    (positive1 : 0 < tree1.next_leaf_index.val) (range1 : tree1.next_leaf_index.val ≤ 1048576)
    (canonical1 : CanonicalWords11 tree1.root) (nodes1 : CanonicalNodes12 tree1.frontier)
    (shape1 : FrontierShape12 tree1.next_leaf_index tree1.frontier empty)
    (owner1 : (table 2).owner = pool) (writable1 : (table 2).is_writable = false)
    (signer1 : (table 2).is_signer = false) (executable1 : (table 2).executable = false)
    (guard1 : Guard14) (release1 : Release14)
    (borrow1 : solana_account_info.AccountInfo.try_borrow_data (table 2) = .ok (.Ok guard1,release1))
    (read1 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard1 =
      .ok (Array.to_slice (laneBytes3 masterBytes 1#u8 bump1 tree1)))
    (pda1 : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes 1#u8 bump1) pool = .ok (.Ok (table 2).key))
    (bump2 : U8) (tree2 : Tree12)
    (positive2 : 0 < tree2.next_leaf_index.val) (range2 : tree2.next_leaf_index.val ≤ 1048576)
    (canonical2 : CanonicalWords11 tree2.root) (nodes2 : CanonicalNodes12 tree2.frontier)
    (shape2 : FrontierShape12 tree2.next_leaf_index tree2.frontier empty)
    (owner2 : (table 3).owner = pool) (writable2 : (table 3).is_writable = false)
    (signer2 : (table 3).is_signer = false) (executable2 : (table 3).executable = false)
    (guard2 : Guard14) (release2 : Release14)
    (borrow2 : solana_account_info.AccountInfo.try_borrow_data (table 3) = .ok (.Ok guard2,release2))
    (read2 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard2 =
      .ok (Array.to_slice (laneBytes3 masterBytes 2#u8 bump2 tree2)))
    (pda2 : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes 2#u8 bump2) pool = .ok (.Ok (table 3).key))
    (bump3 : U8) (tree3 : Tree12)
    (positive3 : 0 < tree3.next_leaf_index.val) (range3 : tree3.next_leaf_index.val ≤ 1048576)
    (canonical3 : CanonicalWords11 tree3.root) (nodes3 : CanonicalNodes12 tree3.frontier)
    (shape3 : FrontierShape12 tree3.next_leaf_index tree3.frontier empty)
    (owner3 : (table 4).owner = pool) (writable3 : (table 4).is_writable = false)
    (signer3 : (table 4).is_signer = false) (executable3 : (table 4).executable = false)
    (guard3 : Guard14) (release3 : Release14)
    (borrow3 : solana_account_info.AccountInfo.try_borrow_data (table 4) = .ok (.Ok guard3,release3))
    (read3 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard3 =
      .ok (Array.to_slice (laneBytes3 masterBytes 3#u8 bump3 tree3)))
    (pda3 : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes 3#u8 bump3) pool = .ok (.Ok (table 4).key))
    (bump4 : U8) (tree4 : Tree12)
    (positive4 : 0 < tree4.next_leaf_index.val) (range4 : tree4.next_leaf_index.val ≤ 1048576)
    (canonical4 : CanonicalWords11 tree4.root) (nodes4 : CanonicalNodes12 tree4.frontier)
    (shape4 : FrontierShape12 tree4.next_leaf_index tree4.frontier empty)
    (owner4 : (table 5).owner = pool) (writable4 : (table 5).is_writable = false)
    (signer4 : (table 5).is_signer = false) (executable4 : (table 5).executable = false)
    (guard4 : Guard14) (release4 : Release14)
    (borrow4 : solana_account_info.AccountInfo.try_borrow_data (table 5) = .ok (.Ok guard4,release4))
    (read4 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard4 =
      .ok (Array.to_slice (laneBytes3 masterBytes 4#u8 bump4 tree4)))
    (pda4 : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes 4#u8 bump4) pool = .ok (.Ok (table 5).key))
    (bump5 : U8) (tree5 : Tree12)
    (positive5 : 0 < tree5.next_leaf_index.val) (range5 : tree5.next_leaf_index.val ≤ 1048576)
    (canonical5 : CanonicalWords11 tree5.root) (nodes5 : CanonicalNodes12 tree5.frontier)
    (shape5 : FrontierShape12 tree5.next_leaf_index tree5.frontier empty)
    (owner5 : (table 6).owner = pool) (writable5 : (table 6).is_writable = false)
    (signer5 : (table 6).is_signer = false) (executable5 : (table 6).executable = false)
    (guard5 : Guard14) (release5 : Release14)
    (borrow5 : solana_account_info.AccountInfo.try_borrow_data (table 6) = .ok (.Ok guard5,release5))
    (read5 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard5 =
      .ok (Array.to_slice (laneBytes3 masterBytes 5#u8 bump5 tree5)))
    (pda5 : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes 5#u8 bump5) pool = .ok (.Ok (table 6).key))
    (bump6 : U8) (tree6 : Tree12)
    (positive6 : 0 < tree6.next_leaf_index.val) (range6 : tree6.next_leaf_index.val ≤ 1048576)
    (canonical6 : CanonicalWords11 tree6.root) (nodes6 : CanonicalNodes12 tree6.frontier)
    (shape6 : FrontierShape12 tree6.next_leaf_index tree6.frontier empty)
    (owner6 : (table 7).owner = pool) (writable6 : (table 7).is_writable = false)
    (signer6 : (table 7).is_signer = false) (executable6 : (table 7).executable = false)
    (guard6 : Guard14) (release6 : Release14)
    (borrow6 : solana_account_info.AccountInfo.try_borrow_data (table 7) = .ok (.Ok guard6,release6))
    (read6 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard6 =
      .ok (Array.to_slice (laneBytes3 masterBytes 6#u8 bump6 tree6)))
    (pda6 : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes 6#u8 bump6) pool = .ok (.Ok (table 7).key))
    (bump7 : U8) (tree7 : Tree12)
    (positive7 : 0 < tree7.next_leaf_index.val) (range7 : tree7.next_leaf_index.val ≤ 1048576)
    (canonical7 : CanonicalWords11 tree7.root) (nodes7 : CanonicalNodes12 tree7.frontier)
    (shape7 : FrontierShape12 tree7.next_leaf_index tree7.frontier empty)
    (owner7 : (table 8).owner = pool) (writable7 : (table 8).is_writable = false)
    (signer7 : (table 8).is_signer = false) (executable7 : (table 8).executable = false)
    (guard7 : Guard14) (release7 : Release14)
    (borrow7 : solana_account_info.AccountInfo.try_borrow_data (table 8) = .ok (.Ok guard7,release7))
    (read7 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard7 =
      .ok (Array.to_slice (laneBytes3 masterBytes 7#u8 bump7 tree7)))
    (pda7 : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes 7#u8 bump7) pool = .ok (.Ok (table 8).key))
    (eachRef : AspisContracts.CoreArraySliceOps.arrayEachRef59)
    (mapRow : AspisContracts.CoreArraySliceOps.arrayMapPool59)
    (boxRow : AspisContracts.AllocatorABICompilerSourceToELF.boxTryFrom66)
    (vecRow : AspisContracts.AllocatorABICompilerSourceToELF.intoBoxedSlice66)
    (boxSuccess : ∀ v : alloc.vec.Vec PoolV1PairForestLaneStateV1,
      v.val = [⟨bump0,masterBytes,0#u8,tree0⟩,⟨bump1,masterBytes,1#u8,tree1⟩,⟨bump2,masterBytes,2#u8,tree2⟩,⟨bump3,masterBytes,3#u8,tree3⟩,⟨bump4,masterBytes,4#u8,tree4⟩,⟨bump5,masterBytes,5#u8,tree5⟩,⟨bump6,masterBytes,6#u8,tree6⟩,⟨bump7,masterBytes,7#u8,tree7⟩] → ∃ s,
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = .ok s)
    (asRef : AspisContracts.SdkTypeModels.poolAsRef10)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (wireRow : AspisContracts.CoreArraySliceOps.poolSharedSliceArrayNe74)
    (unique : Function.Injective (fun i => (table i).key))
    (nonzeroBindings : ∀ bytes ∈ [id.pool,id.asset_mint,id.token_program,id.deployment_domain,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (cbump : U8) (cg : Guard14) (cr : Release14)
    (find : solana_pubkey.Pubkey.find_program_address
      (Array.to_slice (Array.make 3#usize [pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
        Array.to_slice masterBytes, Array.to_slice (core.num.U64.to_le_bytes 0#u64)])) pool = .ok ((table 9).key, cbump))
    (ckOwner : (table 9).owner = pool) (ckWritable : (table 9).is_writable = true)
    (ckExecutable : (table 9).executable = false) (ckSigner : (table 9).is_signer = false)
    (ckBorrow : solana_account_info.AccountInfo.try_borrow_data (table 9) = .ok (.Ok cg,cr))
    (ckRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref cg = .ok (Array.to_slice (zeroBytes3 192#usize)))
    (lamports : U64)
    (balance : solana_account_info.AccountInfo.impl.lamports (table 9) = .ok lamports)
    (exempt : solana_rent.Rent.is_exempt rent lamports 192#usize = .ok true)
    (system nativeLoader : solana_pubkey.Pubkey)
    (payerSigner : (table 10).is_signer = true) (payerWritable : (table 10).is_writable = true)
    (payerExecutable : (table 10).executable = false) (payerOwner : (table 10).owner = system)
    (systemKey : (table 11).key = system) (systemOwner : (table 11).owner = nativeLoader)
    (systemExecutable : (table 11).executable = true) (systemSigner : (table 11).is_signer = false)
    (systemWritable : (table 11).is_writable = false)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (rootExec : Execution21) (cells : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entry : AspisContracts.EntryData cells (checkpointTable74 table) rootExec)
    (sites : AtSitesCk106 inst pool table rent runtime rootExec)
    (t : ObservedTransaction13)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [rootExec])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    :
    ∃ lanes root plan mi ci planned,
      lanes.val = [⟨bump0,masterBytes,0#u8,tree0⟩,⟨bump1,masterBytes,1#u8,tree1⟩,⟨bump2,masterBytes,2#u8,tree2⟩,⟨bump3,masterBytes,3#u8,tree3⟩,⟨bump4,masterBytes,4#u8,tree4⟩,⟨bump5,masterBytes,5#u8,tree5⟩,⟨bump6,masterBytes,6#u8,tree6⟩,⟨bump7,masterBytes,7#u8,tree7⟩] ∧
      plan_pool_v1_pair_forest_checkpoint_v1 (masterValue3 id registry authority binding bump) lanes root cbump = .ok (.Ok plan) ∧
      encode_pool_v1_pair_forest_master_v1 plan.next_master = .ok (.Ok mi) ∧
      encode_pool_v1_pair_forest_checkpoint_v1 plan.checkpoint = .ok (.Ok ci) ∧
      pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool (table 0) (checkpointLanes74 table) (table 9) = .ok (.Ok planned) ∧
      planned.next_master_image = mi ∧ planned.checkpoint_image = ci ∧
      (account_write.write_account_data_v1 (table 9) 0#usize
        POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES (Array.to_slice ci) = .ok (.Ok ()) →
      account_write.write_account_data_v1 (table 0) 0#usize
        POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES (Array.to_slice mi) = .ok (.Ok ()) →
      pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst pool (checkpointTable74 table)
        (Array.to_slice checkpointWire74) rent runtime = .ok (.Ok (), runtime) ∧
      (t.1.after (table 9).key).copied_data.deref.val = (Array.to_slice ci).val ∧
      (t.1.after (table 0).key).copied_data.deref.val = (Array.to_slice mi).val ∧
      ∀ key, key ≠ (table 9).key → key ≠ (table 0).key →
        (t.1.after key).copied_data = (t.1.entry key).copied_data) := by
  have keyeq := checkpoint_master_bytes89 table info pool (masterValue3 id registry authority binding bump) masterBytes masterTable mkey keyBytes
  obtain ⟨hm, lanes, hl, hd, he, roots, hmap, hr⟩ := checkpoint_decoders_on_table86 fixed pool table info (masterValue3 id registry authority binding bump) masterImage mg mr masterTable mborrow mread mdecode mkey mpda masterBytes empty nonzero emptyOk keyBytes bump0 tree0 positive0 range0 canonical0 nodes0 shape0 owner0 writable0 signer0 executable0 guard0 release0 borrow0 read0 pda0 bump1 tree1 positive1 range1 canonical1 nodes1 shape1 owner1 writable1 signer1 executable1 guard1 release1 borrow1 read1 pda1 bump2 tree2 positive2 range2 canonical2 nodes2 shape2 owner2 writable2 signer2 executable2 guard2 release2 borrow2 read2 pda2 bump3 tree3 positive3 range3 canonical3 nodes3 shape3 owner3 writable3 signer3 executable3 guard3 release3 borrow3 read3 pda3 bump4 tree4 positive4 range4 canonical4 nodes4 shape4 owner4 writable4 signer4 executable4 guard4 release4 borrow4 read4 pda4 bump5 tree5 positive5 range5 canonical5 nodes5 shape5 owner5 writable5 signer5 executable5 guard5 release5 borrow5 read5 pda5 bump6 tree6 positive6 range6 canonical6 nodes6 shape6 owner6 writable6 signer6 executable6 guard6 release6 borrow6 read6 pda6 bump7 tree7 positive7 range7 canonical7 nodes7 shape7 owner7 writable7 signer7 executable7 guard7 release7 borrow7 read7 pda7 eachRef mapRow boxRow vecRow boxSuccess
  obtain ⟨lm, lo, lb, canon⟩ := checkpoint_lane_facts89 masterBytes bump0 bump1 bump2 bump3 bump4 bump5 bump6 bump7 tree0 tree1 tree2 tree3 tree4 tree5 tree6 tree7 lanes roots hl hr range0 canonical0 range1 canonical1 range2 canonical2 range3 canonical3 range4 canonical4 range5 canonical5 range6 canonical6 range7 canonical7
  have lm' : ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).master = id.pool := by
    simpa [masterValue3] using (keyeq ▸ lm)
  have len : Slice.len (checkpointLanes74 table) = 8#usize := by
    simp only [checkpointLanes74, Slice.len]
    apply UScalar.eq_of_val_eq
    simp [Usize.ofNatCore, UScalar.ofNat]
  have noalias :=  AspisRefine.BorrowFix78.checkpoint_alias_free78 table unique eqRow bytesRow
  obtain ⟨root, plan, mi, ci, planned, hp, em, ec, ha, hmi, hci, hck⟩ :=
    checkpoint_planning_join86 fixed asRef pool (table 0) (table 9) (checkpointLanes74 table)
      id registry authority binding bump lanes roots cbump masterBytes cg cr len noalias hm hd he hmap
      nonzeroBindings canon lm' lo lb keyBytes find ckOwner ckWritable ckExecutable ckSigner ckBorrow ckRead
  refine ⟨lanes, root, plan, mi, ci, planned, hl, hp, em, ec, ha, hmi, hci, ?_⟩
  intro writeC writeM
  have fresh := AspisRefine.BorrowFix79.checkpoint_fresh_reuse79 fixed pool (table 9) cg cr ckOwner ckWritable ckExecutable ckSigner ckBorrow ckRead
  have fresh' : processor.plan_fresh_program_pda (table 9) pool planned.checkpoint 192#usize = .ok (.Ok processor.FreshPdaPreparationV1.ProgramOwnedZeroed) := by simpa [hck] using fresh
  have zero := AspisRefine.BorrowFix78.checkpoint_zeroed78 fixed pool (table 9) rent cg cr lamports ckOwner ckWritable ckExecutable ckBorrow ckRead balance exempt
  have mb : solana_account_info.AccountInfo.try_borrow_data (table 0) = .ok (.Ok mg,mr) := by simpa [masterTable] using mborrow
  have wr := AspisRefine.BorrowFix78.checkpoint_writes78 (table 9) (table 0) ci mi mg mr masterImage mb mread writeC writeM
  have wr' : pair_forest.write_checkpoint_accounts_v1 (table 9) (table 0) 192#usize planned.checkpoint_image planned.next_master_image = .ok (.Ok ()) := by simpa [hmi, hci] using wr
  have payer := checkpoint_payer75 table eqRow system nativeLoader payerSigner payerWritable payerExecutable payerOwner systemKey systemOwner systemExecutable systemSigner systemWritable systemId nativeId
  have run := checkpoint_handler89 inst pool table rent runtime planned wireRow unique eqRow bytesRow payer ha fresh' zero wr'
  refine ⟨run, ?_⟩
  have obs : ObsWriteCk107 table planned masterImage (zeroBytes3 192#usize) mg cg mr cr := by
    refine ⟨mb, mread, ckBorrow, ckRead, ?_, ?_⟩
    · simpa [hci, POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES] using writeC
    · simpa [hmi, POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES] using writeM
  have distinct : (table 0).key ≠ (table 9).key := by
    intro h
    have impossible : (0 : Fin 12) = 9 := unique h
    contradiction
  have frame := checkpoint_observed_frame107 inst pool table rent runtime rootExec planned
    masterImage (zeroBytes3 192#usize) mg cg mr cr cells carried entry obs ha fresh' run sites distinct
  obtain ⟨pre, post⟩ := checkpoint_endpoint107 rootExec t committed rootEnumeration soleRoot threading
  simpa only [hmi, hci, pre, post] using frame

#print axioms checkpoint_run_endpoint_lanes123
end AspisRefine.BorrowFix123
end

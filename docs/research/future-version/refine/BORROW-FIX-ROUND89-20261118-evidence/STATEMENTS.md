# Theorem statements

## AspisCheckpointMasterBytes89.lean:8

```lean
theorem checkpoint_master_bytes89
    (table : Fin 12 → solana_account_info.AccountInfo)
    (info : solana_account_info.AccountInfo) (program : solana_pubkey.Pubkey)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (bytes : Array U8 32#usize)
    (tableMaster : table 0 = CheckpointMasterInfo76 info program)
    (masterBytes : solana_pubkey.Pubkey.to_bytes info.key = .ok master.identity.pool)
    (laneBytes : solana_pubkey.Pubkey.to_bytes (table 0).key = .ok bytes) :
    bytes = master.identity.pool
```

## AspisCheckpointLaneFacts89.lean:9

```lean
theorem checkpoint_lane_facts89
    (mb : Array U8 32#usize) (b0 b1 b2 b3 b4 b5 b6 b7 : U8)
    (t0 t1 t2 t3 t4 t5 t6 t7 : Tree12)
    (lanes : Array PoolV1PairForestLaneStateV1 8#usize) (roots : Array Digest12 8#usize)
    (h : lanes.val = [⟨b0,mb,0#u8,t0⟩,⟨b1,mb,1#u8,t1⟩,⟨b2,mb,2#u8,t2⟩,⟨b3,mb,3#u8,t3⟩,⟨b4,mb,4#u8,t4⟩,⟨b5,mb,5#u8,t5⟩,⟨b6,mb,6#u8,t6⟩,⟨b7,mb,7#u8,t7⟩])
    (hr : roots.val = lanes.val.map (fun x => x.tree.root))
    (bound0 : t0.next_leaf_index.val ≤ 1048576) (canonical0 : CanonicalWords11 t0.root)
    (bound1 : t1.next_leaf_index.val ≤ 1048576) (canonical1 : CanonicalWords11 t1.root)
    (bound2 : t2.next_leaf_index.val ≤ 1048576) (canonical2 : CanonicalWords11 t2.root)
    (bound3 : t3.next_leaf_index.val ≤ 1048576) (canonical3 : CanonicalWords11 t3.root)
    (bound4 : t4.next_leaf_index.val ≤ 1048576) (canonical4 : CanonicalWords11 t4.root)
    (bound5 : t5.next_leaf_index.val ≤ 1048576) (canonical5 : CanonicalWords11 t5.root)
    (bound6 : t6.next_leaf_index.val ≤ 1048576) (canonical6 : CanonicalWords11 t6.root)
    (bound7 : t7.next_leaf_index.val ≤ 1048576) (canonical7 : CanonicalWords11 t7.root)
    : (∀ i : Fin 8, (lanes.val[i.val]'(by simp)).master = mb) ∧
      (∀ i : Fin 8, core.convert.num.FromUsizeU8.from (lanes.val[i.val]'(by simp)).lane_id = UScalar.ofNat i.val (by scalar_tac)) ∧
      (∀ i : Fin 8, (lanes.val[i.val]'(by simp)).tree.next_leaf_index ≤ 1048576#u64) ∧
      CanonicalNodes12 roots
```

## AspisCheckpointHandler89.lean:11

```lean
theorem checkpoint_handler89 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (a : Fin 12 → solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (runtime : R)
    (planned : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (row : AspisContracts.CoreArraySliceOps.poolSharedSliceArrayNe74)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (payer : processor.require_payer_and_system_program (a 10) (a 11) = .ok (.Ok ()))
    (plan : pair_forest.plan_pair_forest_checkpoint_accounts_v1 program (a 0) (checkpointLanes74 a) (a 9) = .ok (.Ok planned))
    (fresh : processor.plan_fresh_program_pda (a 9) program planned.checkpoint 192#usize = .ok (.Ok processor.FreshPdaPreparationV1.ProgramOwnedZeroed))
    (zeroed : pair_forest.checkpoint_zeroed_data_len_v1 program (a 9) none rent = .ok (.Ok 192#usize))
    (writes : pair_forest.write_checkpoint_accounts_v1 (a 9) (a 0) 192#usize planned.checkpoint_image planned.next_master_image = .ok (.Ok ())) :
    pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst program (checkpointTable74 a)
      (Array.to_slice checkpointWire74) rent runtime = .ok (.Ok (), runtime)
```

## AspisCheckpointRunSuccess89.lean:16

```lean
theorem checkpoint_run_success86 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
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
    (writeC : ∀ (plan : PoolV1PairForestCheckpointPlanV1) image, encode_pool_v1_pair_forest_checkpoint_v1 plan.checkpoint = .ok (.Ok image) →
      account_write.write_account_data_v1 (table 9) 0#usize
      POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES (Array.to_slice image) = .ok (.Ok ()))
    (writeM : ∀ (plan : PoolV1PairForestCheckpointPlanV1) image, encode_pool_v1_pair_forest_master_v1 plan.next_master = .ok (.Ok image) →
      account_write.write_account_data_v1 (table 0) 0#usize
      POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES (Array.to_slice image) = .ok (.Ok ())) :
    ∃ lanes root plan mi ci planned,
      plan_pool_v1_pair_forest_checkpoint_v1 (masterValue3 id registry authority binding bump) lanes root cbump = .ok (.Ok plan) ∧
      encode_pool_v1_pair_forest_master_v1 plan.next_master = .ok (.Ok mi) ∧
      encode_pool_v1_pair_forest_checkpoint_v1 plan.checkpoint = .ok (.Ok ci) ∧
      pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool (table 0) (checkpointLanes74 table) (table 9) = .ok (.Ok planned) ∧
      planned.next_master_image = mi ∧ planned.checkpoint_image = ci ∧
      pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst pool (checkpointTable74 table)
        (Array.to_slice checkpointWire74) rent runtime = .ok (.Ok (), runtime)
```

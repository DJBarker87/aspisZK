# Round 82 statements

## AspisCheckpointPlanFirst82.lean:22

```lean
theorem checkpoint_plan_first82
    (master : PoolV1PairForestMasterV1) (lanes : Array LaneState59 8#usize)
    (root : Array aspis_core.field.M31 8#usize) (bump : U8)
    (valid : validate_master master = .ok (.Ok ()))
    (mask : master.initialized_lane_mask = POOL_V1_PAIR_FOREST_ALL_LANES_MASK)
    (canonical : digest_is_canonical root = .ok true)
    (first : master.has_checkpoint = false)
    (sequence : master.next_checkpoint_sequence = 0#u64)
    (next_valid : validate_master { master with has_checkpoint := true, next_checkpoint_sequence := 1#u64, last_checkpoint_lane_sequences := laneSequences82 lanes } = .ok (.Ok ()))
    (lane_master : ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).master = master.identity.pool)
    (lane_order : ∀ i : Fin 8, core.convert.num.FromUsizeU8.from (lanes.val[i.val]'(by simp)).lane_id =
      UScalar.ofNat i.val (by scalar_tac))
    (lane_bound : ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).tree.next_leaf_index ≤ 1048576#u64) :
    ∃ plan, plan_pool_v1_pair_forest_checkpoint_v1 master lanes root bump = .ok (.Ok plan)
```

## AspisCheckpointPlanConcrete82.lean:11

```lean
theorem checkpoint_plan_concrete82
    (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (bump : U8)
    (lanes : Array LaneState59 8#usize) (root : Array aspis_core.field.M31 8#usize) (cbump : U8)
    (nonzero : ∀ bytes ∈ [id.pool,id.asset_mint,id.token_program,id.deployment_domain,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8))
    (canonical : digest_is_canonical root = .ok true)
    (lane_master : ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).master = id.pool)
    (lane_order : ∀ i : Fin 8, core.convert.num.FromUsizeU8.from (lanes.val[i.val]'(by simp)).lane_id =
      UScalar.ofNat i.val (by scalar_tac))
    (lane_bound : ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).tree.next_leaf_index ≤ 1048576#u64) :
    ∃ plan, plan_pool_v1_pair_forest_checkpoint_v1 (masterValue3 id registry authority binding bump) lanes root cbump = .ok (.Ok plan)
```

## AspisCheckpointPlanEncode82.lean:14

```lean
theorem checkpoint_plan_encode82
    (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (bump : U8)
    (lanes : Array LaneState59 8#usize) (root : Array aspis_core.field.M31 8#usize) (cbump : U8)
    (nonzero : ∀ bytes ∈ [id.pool,id.asset_mint,id.token_program,id.deployment_domain,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8))
    (canonical : CanonicalWords11 root)
    (lane_master : ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).master = id.pool)
    (lane_order : ∀ i : Fin 8, core.convert.num.FromUsizeU8.from (lanes.val[i.val]'(by simp)).lane_id =
      UScalar.ofNat i.val (by scalar_tac))
    (lane_bound : ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).tree.next_leaf_index ≤ 1048576#u64) :
    ∃ plan mi ci,
      plan_pool_v1_pair_forest_checkpoint_v1 (masterValue3 id registry authority binding bump) lanes root cbump = .ok (.Ok plan) ∧
      encode_pool_v1_pair_forest_master_v1 plan.next_master = .ok (.Ok mi) ∧
      encode_pool_v1_pair_forest_checkpoint_v1 plan.checkpoint = .ok (.Ok ci)
```

## AspisCheckpointAddress82.lean:10

```lean
theorem checkpoint_address_reuse82
    (fixed : Fixed10) (asRef : AspisContracts.SdkTypeModels.poolAsRef10)
    (program master : solana_pubkey.Pubkey) (mb : Array U8 32#usize)
    (info : solana_account_info.AccountInfo) (bump : U8)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (bytes : solana_pubkey.Pubkey.to_bytes master = .ok mb)
    (find : solana_pubkey.Pubkey.find_program_address
      (Array.to_slice (Array.make 3#usize [pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
        Array.to_slice mb, Array.to_slice (core.num.U64.to_le_bytes 0#u64)])) program = .ok (info.key, bump))
    (owner : info.owner = program) (writable : info.is_writable = true)
    (executable : info.executable = false) (signer : info.is_signer = false)
    (borrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok guard, release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice (zeroBytes3 192#usize))) :
    pair_forest.pool_v1_pair_forest_checkpoint_address program master 0#u64 = .ok (info.key,bump) ∧
    processor.plan_fresh_program_pda info program info.key 192#usize = .ok (.Ok processor.FreshPdaPreparationV1.ProgramOwnedZeroed)
```

## AspisCheckpointGlobalPlan82.lean:11

```lean
theorem checkpoint_global_plan82
    (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (bump : U8)
    (lanes : Array LaneState59 8#usize) (roots : Array Digest12 8#usize) (cbump : U8)
    (nonzero : ∀ bytes ∈ [id.pool,id.asset_mint,id.token_program,id.deployment_domain,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8))
    (canonical : CanonicalNodes12 roots)
    (lane_master : ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).master = id.pool)
    (lane_order : ∀ i : Fin 8, core.convert.num.FromUsizeU8.from (lanes.val[i.val]'(by simp)).lane_id =
      UScalar.ofNat i.val (by scalar_tac))
    (lane_bound : ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).tree.next_leaf_index ≤ 1048576#u64) :
    ∃ root plan mi ci,
      pair_forest.pool_v1_pair_forest_global_root_v1 roots = .ok root ∧
      plan_pool_v1_pair_forest_checkpoint_v1 (masterValue3 id registry authority binding bump) lanes root cbump = .ok (.Ok plan) ∧
      encode_pool_v1_pair_forest_master_v1 plan.next_master = .ok (.Ok mi) ∧
      encode_pool_v1_pair_forest_checkpoint_v1 plan.checkpoint = .ok (.Ok ci)
```

## AspisCheckpointAccountPlan82.lean:12

```lean
theorem checkpoint_account_plan82
    (program : solana_pubkey.Pubkey) (master ck : solana_account_info.AccountInfo)
    (accounts : Slice solana_account_info.AccountInfo)
    (mv : PoolV1PairForestMasterV1) (lanes a : Array LaneState59 8#usize)
    (roots : Array Digest12 8#usize) (root : Digest12) (bump : U8)
    (plan : PoolV1PairForestCheckpointPlanV1) (mi : Array U8 384#usize) (ci : Array U8 192#usize)
    (len : Slice.len accounts = 8#usize)
    (noalias : pair_forest.require_alias_free master accounts ck = .ok (.Ok ()))
    (hm : pair_forest.decode_checkpoint_master_box_v1 program master = .ok (.Ok mv))
    (hl : pair_forest.decode_checkpoint_lanes_box_v1 program master.key accounts = .ok (.Ok lanes))
    (each : core.array.Array.each_ref lanes = .ok a)
    (map : core.array.Array.map pair_forest.plan_pair_forest_checkpoint_accounts_v1.closure.Insts.CoreOpsFunctionFnMutTupleShared0PoolV1PairForestLaneStateV1ArrayM318 a () = .ok roots)
    (global : pair_forest.pool_v1_pair_forest_global_root_v1 roots = .ok root)
    (addr : pair_forest.pool_v1_pair_forest_checkpoint_address program master.key mv.next_checkpoint_sequence = .ok (ck.key,bump))
    (pure : plan_pool_v1_pair_forest_checkpoint_v1 mv lanes root bump = .ok (.Ok plan))
    (fresh : processor.plan_fresh_program_pda ck program ck.key 192#usize = .ok (.Ok processor.FreshPdaPreparationV1.ProgramOwnedZeroed))
    (em : encode_pool_v1_pair_forest_master_v1 plan.next_master = .ok (.Ok mi))
    (ec : encode_pool_v1_pair_forest_checkpoint_v1 plan.checkpoint = .ok (.Ok ci)) :
    ∃ planned, pair_forest.plan_pair_forest_checkpoint_accounts_v1 program master accounts ck = .ok (.Ok planned) ∧
      planned.master = master.key ∧ planned.checkpoint = ck.key ∧ planned.lane_sequences = plan.checkpoint.lane_sequences ∧
      planned.next_master_image = mi ∧ planned.checkpoint_image = ci
```

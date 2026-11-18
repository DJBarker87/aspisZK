# Exact round-13 theorem statements

Namespaces and opens are those of the linked source files. Each local precursor is distinguished in the round record. No page-image goal is proved by its declaration.

## `AspisDepositLoadEnvironment13.lean`

`decoded_lane_bump13`, source line 30.

```lean
theorem decoded_lane_bump13 (bytes : Array U8 768#usize) (empty : EmptyRoots12)
    (lane : Lane12)
    (decoded : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
      (Array.to_slice bytes) empty = .ok (.Ok lane)) :
    Slice.index_usize (Array.to_slice bytes) 72#usize = .ok lane.bump
```

`lane_boundary13`, source line 44.

```lean
theorem lane_boundary13 (pool master : solana_pubkey.Pubkey)
    (info : solana_account_info.AccountInfo) (masterBytes : Array U8 32#usize)
    (laneId bump : U8) (tree : Tree12) (empty : EmptyRoots12)
    (bytes : Array U8 768#usize) (fixed : Fixed10)
    (sliceComparisonTotality13 : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (pubkeyEqTotality13 : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (isOkAndTotality13 : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (optionResultTotality13 : AspisContracts.CoreOptionResultCombinators.poolDeposit10)
    (asRefTotality13 : AspisContracts.SdkTypeModels.poolAsRef10) (laneRange : laneId.val < 8)
    (owner : info.owner = pool) (writable : info.is_writable = true)
    (signer : info.is_signer = false) (executable : info.executable = false)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (borrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice bytes))
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (decoded : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
      (Array.to_slice bytes) empty = .ok (.Ok ⟨bump,masterBytes,laneId,tree⟩))
    (keyBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (pda : solana_pubkey.Pubkey.create_program_address (LaneSeeds13 masterBytes laneId bump) pool = .ok (.Ok info.key)) :
    pair_forest.decode_deposit_lane_box_v1 pool master laneId info =
      .ok (.Ok ⟨bump,masterBytes,laneId,tree⟩)
```

`request_wire13`, source line 94.

```lean
theorem request_wire13 : RequestBytes12 ZeroDigest11 ZeroDigest11 (1#u32) = .ok OneData10
```

`initialized13`, source line 110.

```lean
theorem initialized13 (lane : U8) (range : lane.val < 8) :
    (255#u8 &&& U8.wrapping_shl (1#u8) (core.convert.num.FromU32U8.from lane)) ≠ 0#u8
```

## `AspisDepositLoadRelative13.lean`

`load_relative13`, source line 28.

```lean
theorem load_relative13
    (pool token loader : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (poolBytes mint tokenBytes deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump : U8) (fixed : Fixed10)
    (sliceComparisonTotality13 : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (pubkeyEqTotality13 : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (isOkAndTotality13 : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (optionResultTotality13 : AspisContracts.CoreOptionResultCombinators.poolDeposit10)
    (asRefTotality13 : AspisContracts.SdkTypeModels.poolAsRef10)
    (nonzero : ∀ bytes ∈ [poolBytes,mint,tokenBytes,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8))
    (requestTarget : RequestCodecGoal12) (masterTarget : MasterCodecGoal12)
    (noteTarget : NoteCommitmentGoal12) (laneTarget : DepositLaneGoal12)
    (singleTarget13 : SingleOutputGoal12) (entryTarget : EntryLaneCodecGoal12) (appendTarget : PrepareAppendGoal12)
    (chunksTotality13 : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12) :
    let a := Accounts13 pool token loader raw
    ∃ (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.DepositInputsV1) (laneHeader : Array U8 88#usize) (laneTail : Array U8 672#usize),
      inputs.amount = 1#u32 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
      inputs.append.root_sequence.val = 2 ∧ CanonicalWords11 inputs.append.root ∧
      Array.to_slice laneImage = LaneCounter10 laneHeader laneTail ∧
      inputs.master.identity.pool = poolBytes ∧
      ∀ (gM gL : core.cell.Ref (Slice U8))
        (rM rL : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit),
      ObsLoad13 pool a inputs.master inputs.lane masterImage laneImage gM gL rM rL →
      pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) OneData10 = .ok (.Ok inputs)
```

`ObsLoad13`, source line 12.

```lean
def ObsLoad13 (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (lane : Lane12) (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
    (gM gL : core.cell.Ref (Slice U8))
    (rM rL : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 0) = .ok (.Ok gM,rM) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref gM = .ok (Array.to_slice masterImage) ∧
  solana_pubkey.Pubkey.to_bytes (a 0).key = .ok master.identity.pool ∧
  solana_pubkey.Pubkey.create_program_address (MasterSeeds12 master.identity.asset_mint master.bump) pool = .ok (.Ok (a 0).key) ∧
  solana_account_info.AccountInfo.try_borrow_data (a 1) = .ok (.Ok gL,rL) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref gL = .ok (Array.to_slice laneImage) ∧
  solana_pubkey.Pubkey.create_program_address (LaneSeeds13 lane.master lane.lane_id lane.bump) pool = .ok (.Ok (a 1).key)
```

## `AspisDepositObservationCheck13.lean`

`functional_pair13`, source line 16.

```lean
theorem functional_pair13 {A B : Type} (x y : A) (u v : B) :
    Functional13 [(x,u),(y,v)] ↔ (x = y → u = v)
```

`load_create_arguments_distinct13`, source line 31.

```lean
theorem load_create_arguments_distinct13
    (pool : solana_pubkey.Pubkey) (mint masterBytes : Array U8 32#usize)
    (masterBump laneId laneBump : U8) :
    (MasterSeeds12 mint masterBump,pool) ≠
      (LaneSeeds13 masterBytes laneId laneBump,pool)
```

`load_assignments_iff13`, source line 61.

```lean
theorem load_assignments_iff13
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (lane : Lane12) (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
    (gM gL : core.cell.Ref (Slice U8))
    (rM rL : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) :
    LoadAssignmentsConsistent13 pool a master lane masterImage laneImage gM gL rM rL ↔ gM ≠ gL
```

`aliased_load_assignments_fail13`, source line 103.

```lean
theorem aliased_load_assignments_fail13
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (lane : Lane12) (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
    (guard : core.cell.Ref (Slice U8))
    (rM rL : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) :
    ¬ LoadAssignmentsConsistent13 pool a master lane masterImage laneImage guard guard rM rL
```

`load_cell_assignments_iff13`, source line 117.

```lean
theorem load_cell_assignments_iff13
    (a : Fin 8 → solana_account_info.AccountInfo)
    (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize) :
    Functional13 [( (a 0).data,Array.to_slice masterImage),
      ((a 1).data,Array.to_slice laneImage)] ↔ (a 0).data ≠ (a 1).data
```

`repeated_lane_assignment13`, source line 133.

```lean
theorem repeated_lane_assignment13
    (info : solana_account_info.AccountInfo) (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) :
    Functional13 [(info,Result.ok ((core.result.Result.Ok guard : core.result.Result (core.cell.Ref (Slice U8))
      solana_program_error.ProgramError),release)),
      (info,Result.ok (core.result.Result.Ok guard,release))]
```

`Functional13`, source line 13.

```lean
def Functional13 {A B : Type} (sites : List (A × B)) : Prop :=
  ∀ x y, x ∈ sites → y ∈ sites → x.1 = y.1 → x.2 = y.2
```

`LoadAssignmentsConsistent13`, source line 43.

```lean
def LoadAssignmentsConsistent13
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (lane : Lane12) (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
    (gM gL : core.cell.Ref (Slice U8))
    (rM rL : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) : Prop :=
  Functional13 [(a 0,Result.ok ((core.result.Result.Ok gM : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError),rM)),
    (a 1,Result.ok (core.result.Result.Ok gL,rL)),
    (a 1,Result.ok (core.result.Result.Ok gL,rL))] ∧
  Functional13 [(gM,Result.ok (Array.to_slice masterImage)),
    (gL,Result.ok (Array.to_slice laneImage)),(gL,Result.ok (Array.to_slice laneImage))] ∧
  Functional13 [((a 0).key,Result.ok master.identity.pool)] ∧
  Functional13 [((MasterSeeds12 master.identity.asset_mint master.bump,pool),Result.ok (.Ok (a 0).key : core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError)),
    ((LaneSeeds13 lane.master lane.lane_id lane.bump,pool),Result.ok (.Ok (a 1).key))]
```

## `AspisDepositPageFrontier13.lean`

`word_zip_self13`, source line 44.

```lean
theorem word_zip_self13 (xs : List U32) :
    List.allM (fun x : U32 × U32 => Result.ok (decide (x.1 = x.2))) (xs.zip xs) = .ok true
```

`select_from_page13`, source line 57.

```lean
theorem select_from_page13
    (pool token loader : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (lane : Lane12) (laneBytes : Array U8 32#usize) (pageBytes : Array U8 8256#usize)
    (bump : U8) (fixed : Fixed10)
    (pubkeyEqTotality13 : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (asRefTotality13 : AspisContracts.SdkTypeModels.poolAsRef10) (locationTarget : RootLocationGoal12)
    (indexOne : lane.tree.next_leaf_index = 1#u64)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (borrow : solana_account_info.AccountInfo.try_borrow_data (Accounts13 pool token loader raw 2) = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice pageBytes))
    (keyBytes : solana_pubkey.Pubkey.to_bytes (raw 1).key = .ok laneBytes)
    (find : solana_pubkey.Pubkey.find_program_address (PageSeeds13 laneBytes) pool = .ok ((raw 2).key,bump))
    (decode : history.validate_root_page_bytes (Array.to_slice pageBytes) (raw 1).key (0#u64) =
      .ok (.Ok ⟨(raw 1).key,0#u64,0#u64,2#u16⟩))
    (retained : history.read_retained_root (Array.to_slice pageBytes)
      ⟨(raw 1).key,0#u64,0#u64,2#u16⟩ (1#u64) = .ok (.Ok lane.tree.root)) :
    let a := Accounts13 pool token loader raw
    pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 a) (a 1) (a 2) lane (2#u64) =
      .ok (.Ok (.ExistingSamePage ⟨(raw 1).key,0#u64,0#u64,2#u16⟩,3#usize,8#usize))
```

`PageImage13`, source line 18.

```lean
def PageImage13 (laneBytes first second : Array U8 32#usize) : Array U8 8256#usize :=
  Array.make 8256#usize
    ([65#u8,83#u8,80#u8,82#u8,1#u8,8#u8,1#u8,0#u8] ++ laneBytes.val ++
      List.replicate 16 (0#u8) ++ [2#u8,0#u8] ++ List.replicate 6 (0#u8) ++
      first.val ++ second.val ++ List.replicate 8128 (0#u8)) (by
        simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,
          Array.length_eq,UScalar.ofNatCore_val_eq])
```

`PageImageDecodesGoal13`, source line 29.

```lean
def PageImageDecodesGoal13 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  AspisContracts.CoreOptionResultCombinators.poolDeposit10 →
  AspisContracts.SdkTypeModels.poolPubkeyEq →
  ∀ (laneKey : solana_pubkey.Pubkey) (laneBytes : Array U8 32#usize)
    (first second : Digest12) (firstBytes secondBytes : Array U8 32#usize),
    CanonicalWords11 first → CanonicalWords11 second →
    solana_pubkey.Pubkey.new_from_array laneBytes = .ok laneKey →
    aspis_statement.atomic_statement.encode_digest_canonical first = .ok firstBytes →
    aspis_statement.atomic_statement.encode_digest_canonical second = .ok secondBytes →
    history.validate_root_page_bytes (Array.to_slice (PageImage13 laneBytes firstBytes secondBytes)) laneKey (0#u64) =
      .ok (.Ok ⟨laneKey,0#u64,0#u64,2#u16⟩) ∧
    history.read_retained_root (Array.to_slice (PageImage13 laneBytes firstBytes secondBytes))
      ⟨laneKey,0#u64,0#u64,2#u16⟩ (1#u64) = .ok (.Ok second)
```

## `AspisDepositLoadWrite13.lean`

`load_and_writes_relative13`, source line 25.

```lean
theorem load_and_writes_relative13
    (pool token loader : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (poolBytes mint tokenBytes deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump : U8) (fixed : Fixed10)
    (sliceComparisonTotality13 : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (pubkeyEqTotality13 : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (isOkAndTotality13 : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (optionResultTotality13 : AspisContracts.CoreOptionResultCombinators.poolDeposit10)
    (asRefTotality13 : AspisContracts.SdkTypeModels.poolAsRef10)
    (nonzero : ∀ bytes ∈ [poolBytes,mint,tokenBytes,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8))
    (requestTarget : RequestCodecGoal12) (masterTarget : MasterCodecGoal12)
    (noteTarget : NoteCommitmentGoal12) (laneTarget : DepositLaneGoal12)
    (singleTarget : SingleOutputGoal12) (entryTarget : EntryLaneCodecGoal12)
    (appendTarget : PrepareAppendGoal12) (digestTarget : DigestEncodingGoal12)
    (chunksTotality13 : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12) :
    let a := Accounts13 pool token loader raw
    ∃ (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize),
      aspis_statement.atomic_statement.encode_digest_canonical inputs.append.root = .ok rootBytes ∧
      ∀ (pageImage : Array U8 8256#usize) (gM gL gP : core.cell.Ref (Slice U8))
        (rM rL rP : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit),
      ObsLoad13 pool a inputs.master inputs.lane masterImage laneImage gM gL rM rL →
      ObsWrite13 a inputs rootBytes pageImage gP rP →
      pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) OneData10 = .ok (.Ok inputs) ∧
      pair_forest.write_deposit_accounts_v1 (EntrySlice10 a) 2#usize none
        (.ExistingSamePage ⟨(raw 1).key,0#u64,0#u64,2#u16⟩) inputs = .ok (.Ok ())
```

`ObsWrite13`, source line 12.

```lean
def ObsWrite13 (a : Fin 8 → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize)
    (pageImage : Array U8 8256#usize) (gP : core.cell.Ref (Slice U8))
    (rP : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 2) = .ok (.Ok gP,rP) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref gP = .ok (Array.to_slice pageImage) ∧
  account_write.write_account_data_v1 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 2) 128#usize 160#usize (Array.to_slice rootBytes) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 2) 56#usize 58#usize
    (Array.to_slice (core.num.U16.to_le_bytes (U16.wrapping_add (2#u16) (1#u16)))) = .ok (.Ok ())
```

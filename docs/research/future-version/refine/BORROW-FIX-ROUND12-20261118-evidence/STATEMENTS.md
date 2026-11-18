# Round 12 exact theorem statements

Local namespaces, opens and notation are those in each linked source. No proof body is reproduced here. The open goal definitions are in AspisDepositClosedGoals12.lean, and remain unproved.

## goal_statement_audit12

`lean/refine/AspisDepositClosedGoals12.lean:249`

```lean
theorem goal_statement_audit12 :
    PermutationGoal12 = PermutationSuccessGoal11 ∧
    (HashFieldsGoal12 → HashFieldsGoal12) ∧
    (NoteCommitmentGoal12 → NoteCommitmentGoal12) ∧
    (TreeParentGoal12 → TreeParentGoal12) ∧
    (SingleOutputGoal12 → SingleOutputGoal12) ∧
    (DepositLaneGoal12 → DepositLaneGoal12) ∧
    (TreeAppendGoal12 → TreeAppendGoal12) ∧
    (LaneEncodingGoal12 → LaneEncodingGoal12) ∧
    (PrepareAppendGoal12 → PrepareAppendGoal12) ∧
    (EmptyRootsGoal12 → EmptyRootsGoal12) ∧
    (DigestEncodingGoal12 → DigestEncodingGoal12) ∧
    (RootAppendBytesGoal12 → RootAppendBytesGoal12) ∧
    (MasterCodecGoal12 → MasterCodecGoal12) ∧
    (EntryLaneCodecGoal12 → EntryLaneCodecGoal12) ∧
    (RequestCodecGoal12 → RequestCodecGoal12) ∧
    (RootLocationGoal12 → RootLocationGoal12) ∧
    (MintParserRowGoal12 → MintParserRowGoal12) ∧
    (TokenParserRowGoal12 → TokenParserRowGoal12) ∧
    (PageCodecRowGoal12 → PageCodecRowGoal12)
```

## byte_zip_self12

`lean/refine/AspisDepositMasterEnvironment12.lean:23`

```lean
theorem byte_zip_self12 (xs : List U8) :
    List.allM (fun x : U8 × U8 => (Result.ok (decide (x.1.val = x.2.val)))) (xs.zip xs) = .ok true
```

## terminal_master_from_image12

`lean/refine/AspisDepositMasterEnvironment12.lean:36`

```lean
theorem terminal_master_from_image12
    (pool : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (bytes : Array U8 384#usize) (fixed : Fixed10)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (borrow : solana_account_info.AccountInfo.try_borrow_data (MasterInfo12 info pool) = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice bytes))
    (decode : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1
      (Array.to_slice bytes) = .ok (.Ok master))
    (keyBytes : solana_pubkey.Pubkey.to_bytes info.key = .ok master.identity.pool)
    (pda : solana_pubkey.Pubkey.create_program_address (MasterSeeds12 master.identity.asset_mint master.bump)
      pool = .ok (.Ok info.key)) :
    pair_forest.decode_terminal_master_box_v1 pool (MasterInfo12 info pool) = .ok (.Ok master)
```

## master_image_boundary12

`lean/refine/AspisDepositMasterEnvironment12.lean:71`

```lean
theorem master_image_boundary12 (codec : MasterCodecGoal12) (fixed : Fixed10)
    (pool : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo)
    (poolBytes mint token deployment registry authority binding : Array U8 32#usize)
    (asset : U32) (bump : U8)
    (nonzero : ∀ bytes ∈ [poolBytes,mint,token,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8)) (assetRange : asset.val < 2147483647) :
    ∃ bytes : Array U8 384#usize,
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
        (MasterValue12 poolBytes mint token deployment registry authority binding asset bump) = .ok (.Ok bytes) ∧
      ∀ (guard : core.cell.Ref (Slice U8))
        (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit),
      solana_account_info.AccountInfo.try_borrow_data (MasterInfo12 info pool) = .ok (.Ok guard,release) →
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice bytes) →
      solana_pubkey.Pubkey.to_bytes info.key = .ok poolBytes →
      solana_pubkey.Pubkey.create_program_address (MasterSeeds12 mint bump) pool = .ok (.Ok info.key) →
      pair_forest.decode_terminal_master_box_v1 pool (MasterInfo12 info pool) =
        .ok (.Ok (MasterValue12 poolBytes mint token deployment registry authority binding asset bump))
```

## load_requires_master_read12

`lean/refine/AspisDepositMasterEnvironment12.lean:96`

```lean
theorem load_requires_master_read12
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1)
    (success : pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) OneData10 = .ok (.Ok inputs)) :
    ∃ (guard : core.cell.Ref (Slice U8))
      (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
      (bytes : Slice U8),
      solana_account_info.AccountInfo.try_borrow_data (a 0) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes
```

## repeated_read_equal12

`lean/refine/AspisDepositMasterEnvironment12.lean:126`

```lean
theorem repeated_read_equal12
    (info : solana_account_info.AccountInfo)
    (g h : core.cell.Ref (Slice U8))
    (r s : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (before after : Slice U8)
    (firstBorrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok g,r))
    (secondBorrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok h,s))
    (firstRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok before)
    (secondRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref h = .ok after) : before = after
```

## small_mod12

`lean/refine/AspisDepositWriteEnvironment12.lean:16`

```lean
theorem small_mod12 (n : Nat) (h : n < 65536) : n % UScalar.size .Usize = n
```

## page_append_two12

`lean/refine/AspisDepositWriteEnvironment12.lean:23`

```lean
theorem page_append_two12 (header : history.RootPageHeaderV1) (root : Digest12)
    (rootBytes : Array U8 32#usize) (filled : header.filled = 2#u16)
    (encoded : aspis_statement.atomic_statement.encode_digest_canonical root = .ok rootBytes) :
    history.root_page_append_one_v1 header root = .ok (PageAppend12 rootBytes)
```

## array_len12

`lean/refine/AspisDepositWriteEnvironment12.lean:42`

```lean
theorem array_len12 {T : Type} {N : Usize} (bytes : Array T N) :
    Slice.len (Array.to_slice bytes) = N
```

## lane_size12

`lean/refine/AspisDepositWriteEnvironment12.lean:47`

```lean
theorem lane_size12 :
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok (768#usize)
```

## small_sub12

`lean/refine/AspisDepositWriteEnvironment12.lean:60`

```lean
theorem small_sub12 (x y : Usize) (h : y.val ≤ x.val) :
    (Usize.wrapping_sub x y).val = x.val - y.val
```

## length_from_borrow12

`lean/refine/AspisDepositWriteEnvironment12.lean:72`

```lean
theorem length_from_borrow12 (info : solana_account_info.AccountInfo)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (bytes : Slice U8)
    (borrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes) :
    pair_forest.account_data_len_v1 info = .ok (.Ok (Slice.len bytes))
```

## write_existing_two12

`lean/refine/AspisDepositWriteEnvironment12.lean:83`

```lean
theorem write_existing_two12
    (a : Fin 8 → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1)
    (rootBytes : Array U8 32#usize) (filled : header.filled = 2#u16)
    (encoded : aspis_statement.atomic_statement.encode_digest_canonical inputs.append.root = .ok rootBytes)
    (laneGuard pageGuard : core.cell.Ref (Slice U8))
    (laneRelease pageRelease :
      core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (laneBytes : Array U8 768#usize) (pageBytes : Array U8 8256#usize)
    (laneBorrow : solana_account_info.AccountInfo.try_borrow_data (a 1) = .ok (.Ok laneGuard,laneRelease))
    (laneRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref laneGuard = .ok (Array.to_slice laneBytes))
    (pageBorrow : solana_account_info.AccountInfo.try_borrow_data (a 2) = .ok (.Ok pageGuard,pageRelease))
    (pageRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref pageGuard = .ok (Array.to_slice pageBytes))
    (writeLane : account_write.write_account_data_v1 (a 1) 0#usize 768#usize
      (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()))
    (writeRoot : account_write.write_account_data_v1 (a 2) 128#usize 160#usize
      (Array.to_slice rootBytes) = .ok (.Ok ()))
    (writeFilled : account_write.write_account_data_v1 (a 2) 56#usize 58#usize
      (Array.to_slice (core.num.U16.to_le_bytes (U16.wrapping_add (2#u16) (1#u16)))) = .ok (.Ok ())) :
    pair_forest.write_deposit_accounts_v1 (EntrySlice10 a) 2#usize none (.ExistingSamePage header) inputs =
      .ok (.Ok ())
```

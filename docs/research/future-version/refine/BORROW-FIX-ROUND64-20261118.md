# BORROW-FIX round 64 — checkpointed master codec

Status: target not yet established.

The consumer is `joint_load60`, which previously required `MasterCodecGoal60` as a premise. `master_codec64` proves that exact proposition; `joint_load64` removes that premise and otherwise preserves the round-60 statement. The full before statement is [joint_load60](../lean/refine/AspisCheckpointWithdrawJoint60.lean); the after statement is below. This is a conditional load-stage join, not a successful checkpoint run or a complete withdrawal witness. Item 31 remains suspended.

The broad arbitrary-boolean wording requires a domain correction. The emitted validator rejects a master with `has_checkpoint = false` and `next_checkpoint_sequence = 1`, even with all lane sequences zero. `false_checkpoint_counterexample64` compiles this case with concrete nonzero bindings, canonical asset and bounded sequences. The corrected domain is the validator's: for false, next sequence and all last sequences must be zero; for true, next sequence is nonzero and lane sequences satisfy the capacity bound. `master_codec3` supplies the false/zero case, and `master_codec64` supplies the true case. No universal codec is claimed outside these domains.

The source-helper chain isolates the symbolic word write/read, boolean byte, and eight-word suffix. `master_encode_step64` is one actual emitted loop step; `master_read_cell64` reads the just-written slot. `master_write_loop64` and `master_array_read64` cover the eight-slot writer and reader over one symbolic prefix. `master_encode64`, `master_decode64` and `master_codec64` compose the actual emitted codec, with no concrete 384-byte image normalized. `checkpoint_root_canonical64` derives `CanonicalWords11` from successful checkpoint encoding. `joint_load64` uses the proved codec but retains the successful-run hypothesis, the remaining bounds and observations of `joint_load60`; it does not derive a source-shaped run, the later stages, or account-table composition.

Hypotheses: the bounded list and next-sequence nonzero conditions are emitted validator conditions; canonical asset is the identity decoder domain; nonzero bindings are emitted identity/policy conditions; the comparison proposition is the adopted CoreArraySliceOps row. The indexed helper bounds ensure writes fit and loop indices are valid; `hlen` describes the 320-byte prefix and `previous` is the reader induction invariant. The boolean and byte lemmas require only the shown index bound. The domain rejection assumes nonzero bindings in its general form; its concrete corollary discharges them. The canonicality theorem assumes only the shown successful encoder result. The joint theorem retains the hypotheses and classifications in [round 60 premises](BORROW-FIX-ROUND60-20261118-evidence/PREMISES.md), except `masterCodec`; `eachRef` and `mapRow` are adopted owner item 33. Owner item 32 adopts row R, but this round does not derive the physical-call-tree premises from it.

All claims below are local emitted-source helper results or conditional joins; none is a complete source-to-model refinement or security theorem. Each full statement follows, including every hypothesis. Definitions appearing in them are in the linked source.

## [AspisMasterStep64.lean](../lean/refine/AspisMasterStep64.lean)

`master_encode_step64`, line 19:

```lean
theorem master_encode_step64 (bytes : Array U8 384#usize) (words : Array U64 8#usize)
    (i : Usize) (hi : i.val < 8) :
    encode_pool_v1_pair_forest_master_v1_loop.body (masterIter64 words i) bytes =
      .ok (.cont (masterIter64 words (Usize.wrapping_add i (1#usize)),
        masterPut64 bytes i.val (words.val[i.val]'(by simpa using hi))))
```

## [AspisMasterRead64.lean](../lean/refine/AspisMasterRead64.lean)

`master_read_range64`, line 13:

```lean
theorem master_read_range64 (bytes : Array U8 384#usize) (i : Usize) (hi : i.val < 8) (word : U64) :
    rangeSlice2 (Array.to_slice (masterPut64 bytes i.val word))
      (Usize.wrapping_add 320#usize (Usize.wrapping_mul 8#usize i))
      (Usize.wrapping_add (Usize.wrapping_add 320#usize (Usize.wrapping_mul 8#usize i)) 8#usize) =
      .ok (Array.to_slice (core.num.U64.to_le_bytes word))
```

`master_read_cell64`, line 35:

```lean
theorem master_read_cell64 (bytes : Array U8 384#usize) (state : Array U64 8#usize)
    (i : Usize) (hi : i.val < 8) (word : U64) :
    lane_sequences_at_loop.body (Array.to_slice (masterPut64 bytes i.val word)) 320#usize state i =
      .ok (.cont (Aeneas.Std.Array.set state i word,Usize.wrapping_add i 1#usize))
```

## [AspisMasterArray64.lean](../lean/refine/AspisMasterArray64.lean)

`master_put_next64`, line 22:

```lean
theorem master_put_next64 (head : List U8) (hlen : head.length = 320)
    (words : Array U64 8#usize) (i : Fin 8) :
    masterPut64 (masterPartial64 head hlen words i.val (by omega)) i.val words[i.val]! =
      masterPartial64 head hlen words (i.val+1) (by omega)
```

`master_write_loop64`, line 31:

```lean
theorem master_write_loop64 (head : List U8) (hlen : head.length = 320)
    (words : Array U64 8#usize) (i : Usize) (hi : i.val ≤ 8) :
    encode_pool_v1_pair_forest_master_v1_loop (masterIter64 words i)
      (masterPartial64 head hlen words i.val hi) = .ok (masterImage64 head hlen words)
```

## [AspisMasterArrayRead64.lean](../lean/refine/AspisMasterArrayRead64.lean)

`master_sequence_range64`, line 12:

```lean
theorem master_sequence_range64 (head : List U8) (hlen : head.length = 320)
    (words : Array U64 8#usize) (i : Fin 8) :
    (masterImage64 head hlen words).val.slice (320+8*i.val) (328+8*i.val) =
      (core.num.U64.to_le_bytes words[i.val]!).val
```

`master_array_read_range64`, line 20:

```lean
theorem master_array_read_range64 (head : List U8) (hlen : head.length = 320)
    (words : Array U64 8#usize) (i : Usize) (hi : i.val < 8) :
    rangeSlice2 (Array.to_slice (masterImage64 head hlen words))
      (Usize.wrapping_add 320#usize (Usize.wrapping_mul 8#usize i))
      (Usize.wrapping_add (Usize.wrapping_add 320#usize (Usize.wrapping_mul 8#usize i)) 8#usize) =
      .ok (Array.to_slice (core.num.U64.to_le_bytes words[i.val]!))
```

`master_array_read_cell64`, line 41:

```lean
theorem master_array_read_cell64 (head : List U8) (hlen : head.length = 320)
    (words : Array U64 8#usize) (state : Array U64 8#usize) (i : Usize) (hi : i.val < 8) :
    lane_sequences_at_loop.body (Array.to_slice (masterImage64 head hlen words)) 320#usize state i =
      .ok (.cont (Aeneas.Std.Array.set state i words[i.val]!,Usize.wrapping_add i 1#usize))
```

`master_array_read_loop64`, line 53:

```lean
theorem master_array_read_loop64 (head : List U8) (hlen : head.length = 320)
    (words : Array U64 8#usize) (state : Array U64 8#usize) (i : Usize) (hi : i.val ≤ 8)
    (previous : ∀ j : Fin 8, j.val < i.val → state[j.val]! = words[j.val]!) :
    lane_sequences_at_loop (Array.to_slice (masterImage64 head hlen words)) 320#usize state i =
      .ok words
```

`master_array_read64`, line 95:

```lean
theorem master_array_read64 (head : List U8) (hlen : head.length = 320)
    (words : Array U64 8#usize) :
    lane_sequences_at (Array.to_slice (masterImage64 head hlen words)) 320#usize = .ok words
```

## [AspisMasterBool64.lean](../lean/refine/AspisMasterBool64.lean)

`bool_byte64`, line 12:

```lean
theorem bool_byte64 (b : Bool) :
    decodeBool64 (core.convert.num.FromU8Bool.from b) = some b
```

`byte_update_read64`, line 16:

```lean
theorem byte_update_read64 {n : Usize} (bytes : Array U8 n) (offset : Usize)
    (bound : offset.val < n.val) (byte : U8) :
    Array.update bytes offset byte = .ok (Aeneas.Std.Array.set bytes offset byte) ∧
    Slice.index_usize (Array.to_slice (Aeneas.Std.Array.set bytes offset byte)) offset = .ok byte
```

## [AspisMasterImage64.lean](../lean/refine/AspisMasterImage64.lean)

`master_head_length64`, line 19:

```lean
theorem master_head_length64 (format : Array U8 32#usize) (identity : Array U8 144#usize)
    (policy : Array U8 104#usize) (bump : U8) (nx : U64) (has : Bool) :
    (masterHead64 format identity policy bump nx has).length = 320
```

`master_encode64`, line 24:

```lean
theorem master_encode64
    (pool mint token deployment registry authority binding : Array U8 32#usize)
    (asset : U32) (bump : U8) (nx : U64) (last : Array U64 8#usize)
    (nonzero : ∀ bytes ∈ [pool,mint,token,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8))
    (nxNZ : nx ≠ 0#u64) (bounded : ∀ n ∈ last.val, n.val ≤ 1048576) :
    encode_pool_v1_pair_forest_master_v1 (MasterValue60 pool mint token deployment registry authority binding asset bump nx last) =
      .ok (.Ok (masterImage64 (masterHead64 bindingBytes3
        (identityBytes3 ⟨pool,mint,token,asset,deployment⟩) (policyBytes3 registry authority binding) bump nx true)
        (master_head_length64 _ _ _ _ _ _) last))
```

## [AspisMasterParts64.lean](../lean/refine/AspisMasterParts64.lean)

`master_parts64`, line 11:

```lean
theorem master_parts64 (format : Array U8 32#usize) (identity : Array U8 144#usize)
    (policy : Array U8 104#usize) (bump : U8) (nx : U64) (has : Bool) (last : Array U64 8#usize) :
    let image := masterImage64 (masterHead64 format identity policy bump nx has)
      (master_head_length64 _ _ _ _ _ _) last
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (Array.to_slice image) {«end» := 4#usize} =
      .ok (Array.to_slice POOL_V1_PAIR_FOREST_MASTER_MAGIC) ∧
    Slice.index_usize (Array.to_slice image) (4#usize) = .ok (2#u8) ∧
    Slice.index_usize (Array.to_slice image) (5#usize) = .ok (8#u8) ∧
    Slice.index_usize (Array.to_slice image) (6#usize) = .ok (1#u8) ∧
    Slice.index_usize (Array.to_slice image) (7#usize) = .ok bump ∧
    rangeSlice2 (Array.to_slice image) (50#usize) (64#usize) =
      .ok (Array.to_slice (zeroBytes3 (14#usize))) ∧
    rangeSlice2 (Array.to_slice image) (312#usize) (320#usize) =
      .ok (Array.to_slice (zeroBytes3 (8#usize))) ∧
    rangeSlice2 (Array.to_slice image) (8#usize) (40#usize) = .ok (Array.to_slice format) ∧
    Slice.index_usize (Array.to_slice image) (49#usize) =
      .ok (core.convert.num.FromU8Bool.from has) ∧
    rangeSlice2 (Array.to_slice image) (64#usize) (208#usize) = .ok (Array.to_slice identity) ∧
    rangeSlice2 (Array.to_slice image) (208#usize) (312#usize) = .ok (Array.to_slice policy) ∧
    rangeSlice2 (Array.to_slice image) (40#usize) (48#usize) =
      .ok (Array.to_slice (core.num.U64.to_le_bytes nx)) ∧
    Slice.index_usize (Array.to_slice image) (48#usize) = .ok (255#u8)
```

## [AspisMasterCodec64.lean](../lean/refine/AspisMasterCodec64.lean)

`master_decode64`, line 13:

```lean
theorem master_decode64 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (pool mint token deployment registry authority binding : Array U8 32#usize)
    (asset : U32) (bump : U8) (nx : U64) (last : Array U64 8#usize)
    (nonzero : ∀ bytes ∈ [pool,mint,token,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8))
    (canonical : asset.val < 2147483647)
    (nxNZ : nx ≠ 0#u64) (bounded : ∀ n ∈ last.val, n.val ≤ 1048576) :
    decode_pool_v1_pair_forest_master_v1 (Array.to_slice (masterImage64
      (masterHead64 bindingBytes3 (identityBytes3 ⟨pool,mint,token,asset,deployment⟩)
        (policyBytes3 registry authority binding) bump nx true)
      (master_head_length64 _ _ _ _ _ _) last)) =
      .ok (.Ok (MasterValue60 pool mint token deployment registry authority binding asset bump nx last))
```

`master_codec64`, line 58:

```lean
theorem master_codec64 : MasterCodecGoal60
```

## [AspisMasterDomain64.lean](../lean/refine/AspisMasterDomain64.lean)

`false_checkpoint_reject64`, line 13:

```lean
theorem false_checkpoint_reject64
    (pool mint token deployment registry authority binding : Array U8 32#usize)
    (asset : U32) (bump : U8)
    (nonzero : ∀ bytes ∈ [pool,mint,token,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8)) :
    validate_master
      { MasterValue60 pool mint token deployment registry authority binding asset bump 1#u64
          (Array.repeat 8#usize 0#u64) with has_checkpoint := false } =
      .ok (.Err .InvalidMasterState)
```

`false_checkpoint_no_encode64`, line 37:

```lean
theorem false_checkpoint_no_encode64
    (pool mint token deployment registry authority binding : Array U8 32#usize)
    (asset : U32) (bump : U8)
    (nonzero : ∀ bytes ∈ [pool,mint,token,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8)) :
    ¬ ∃ image, encode_pool_v1_pair_forest_master_v1
      { MasterValue60 pool mint token deployment registry authority binding asset bump 1#u64
          (Array.repeat 8#usize 0#u64) with has_checkpoint := false } = .ok (.Ok image)
```

`false_checkpoint_counterexample64`, line 50:

```lean
theorem false_checkpoint_counterexample64 :
    ¬ ∃ image, encode_pool_v1_pair_forest_master_v1
      { MasterValue60 (Array.repeat 32#usize 1#u8) (Array.repeat 32#usize 1#u8)
          (Array.repeat 32#usize 1#u8) (Array.repeat 32#usize 1#u8)
          (Array.repeat 32#usize 1#u8) (Array.repeat 32#usize 1#u8)
          (Array.repeat 32#usize 1#u8) 1#u32 0#u8 1#u64
          (Array.repeat 8#usize 0#u64) with has_checkpoint := false } = .ok (.Ok image)
```

## [AspisCheckpointCanonical64.lean](../lean/refine/AspisCheckpointCanonical64.lean)

`checkpoint_root_canonical64`, line 12:

```lean
theorem checkpoint_root_canonical64 (c : Checkpoint18) (image : Array U8 192#usize)
    (h : aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 c = .ok (.Ok image)) :
    CanonicalWords11 c.global_root
```

## [AspisCheckpointJoint64.lean](../lean/refine/AspisCheckpointJoint64.lean)

`joint_load64`, line 15:

```lean
theorem joint_load64 (eachRef : AspisContracts.CoreArraySliceOps.arrayEachRef59)
    (mapRow : AspisContracts.CoreArraySliceOps.arrayMapPool59) (fixed : Fixed10)
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r0 out : R)
    (h : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst pool accounts data rent r0 = .ok (.Ok (), out))
    (token loader system : solana_pubkey.Pubkey) (raw : Fin 17 → solana_account_info.AccountInfo)
    (hraw0 : Slice.index_usize accounts pair_forest.FOREST_MASTER_ACCOUNT_INDEX = .ok (raw 0))
    (hraw1 : Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok (raw 1))
    (nul chg : Digest12) (nulC : CanonicalWords11 nul) (chgC : CanonicalWords11 chg)
    (mint tokenBytes registry authority binding destination profile release programBytes checkpointBytes : Array U8 32#usize)
    (laneBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (empty : EmptyRoots12) (tree : Tree12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty) (indexTwo : tree.next_leaf_index = 2#u64)
    (canonical : CanonicalWords11 tree.root) (nodes : CanonicalNodes12 tree.frontier)
    (shape : FrontierShape12 tree.next_leaf_index tree.frontier empty) :
    ∃ (planned : pair_forest.PlannedPairForestCheckpointAccountsV1) (len : Usize) (lanes : Slice solana_account_info.AccountInfo)
      (mv : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
      (ls : Array LaneState59 8#usize) (G : Digest12) (addr : solana_pubkey.Pubkey) (bump : U8)
      (laneSeq : Array U64 8#usize) (nx : U64),
    (raw 1).key = addr ∧
    pair_forest.decode_checkpoint_master_box_v1 pool (raw 0) = .ok (.Ok mv) ∧
    pair_forest.decode_checkpoint_lanes_box_v1 pool (raw 0).key lanes = .ok (.Ok ls) ∧
    pair_forest.write_checkpoint_accounts_v1 (raw 1) (raw 0) len planned.checkpoint_image planned.next_master_image = .ok (.Ok ()) ∧
    Global57 (fun i => (ls.val[i.val]'(by simp)).tree.root) G ∧
    (∀ i : Fin 8, laneSeq.val[i.val]'(by simp) = (ls.val[i.val]'(by simp)).tree.next_leaf_index) ∧
    U64.checked_add mv.next_checkpoint_sequence 1#u64 = some nx ∧
    (solana_pubkey.Pubkey.to_bytes (raw 0).key = .ok mv.identity.pool →
     mv.identity.asset_mint = mint → mv.identity.token_program = tokenBytes → mv.identity.asset_id = 1#u32 →
     mv.verifier_policy = ⟨0#u8,registry,authority,binding⟩ → mv.initialized_lane_mask = 255#u8 →
     mv.next_checkpoint_sequence.val ≤ 1048576 → (∀ n ∈ laneSeq.val, n.val ≤ 1048576) → CanonicalWords11 G →
     (∀ b ∈ [programBytes, mv.identity.pool, mint, tokenBytes, mv.identity.deployment_domain, registry, authority, binding,
        checkpointBytes, destination, profile, release], NonzeroBytes18 b) →
     ∃ (wire : Slice U8) (requestImage : Array U8 320#usize) (masterImage : Array U8 384#usize)
       (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize) (inputs : pair_forest.TerminalInputsV1),
     inputs.master = { mv with has_checkpoint := true, next_checkpoint_sequence := nx, last_checkpoint_lane_sequences := laneSeq } ∧
     inputs.checkpoint = Stored59 G mv.identity.pool mv.identity.deployment_domain bump mv.next_checkpoint_sequence laneSeq ∧
     masterImage = planned.next_master_image ∧ checkpointImage = planned.checkpoint_image ∧
     inputs.checkpoint.global_root = G ∧
     solana_pubkey.Pubkey.create_program_address
       (CheckpointSeeds19 inputs.checkpoint.master inputs.checkpoint.checkpoint_sequence inputs.checkpoint.bump) pool = .ok (.Ok (raw 1).key) ∧
     ∀ g r, ObsLoad19 pool (Accounts19 pool token loader system raw) programBytes checkpointBytes inputs masterImage checkpointImage laneImage g r →
       pair_forest.load_terminal_inputs_v1 pool (Entry18 (Accounts19 pool token loader system raw)) wire = .ok (.Ok inputs))
```

The printed external declarations for `joint_load64` are the same as its unchanged dependency `joint_load60`; their individual trust rows are listed in [round 60 axioms](BORROW-FIX-ROUND60-20261118-evidence/AXIOMS.md). The codec uses `Slice.Insts.CoreCmpPartialEqArray.ne` (CoreArraySliceOps); the other new local helper results use only the three logical axioms. The exact printed outputs, including failed attempts, are in the receipts.

X21 pin `25693841f3e`; [ordered path](BORROW-FIX-ROUND64-20261118-evidence/LEAN-PATH.txt), [compile receipts](BORROW-FIX-ROUND64-20261118-evidence/COMPILES.json). The source revision in each receipt is the merged base; source hashes identify uncommitted working files compiled against it. Every attempt ran in its own 8 GiB cap with zero swap, one at a time. Failed elaborations were followed by source edits. Final receipts match the committed sources; prior objects were reused by reference. No unchanged compile was repeated. No background job remains.

Stopped after item 2: the conditional load-stage restatement is proved; the source-shaped checkpoint run and composition with withdrawal stages remain open. The next deliverable is a source-shaped checkpoint run and a common-account-table composition. No history or item-31 restoration is claimed.

landing check exits 0.

Status: target not yet established.

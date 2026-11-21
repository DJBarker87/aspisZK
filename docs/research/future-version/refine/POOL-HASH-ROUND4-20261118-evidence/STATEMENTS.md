# Round 4 theorem statements

All names are in `AspisRefine.PoolHash4`. These are local source-helper theorems about the pinned emitted computations. The named goal theorems discharge unchanged consumer propositions. Helper premises are printed in full below; their subcall facts are derived in the final goal proofs. None is a model security theorem or a deployed execution claim.

## `AspisPoolHashAfterstateReverse4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashAfterstateReverse4.lean`. SHA256 `c8a5c5fad0daf6507dcf7001cd0bfd6c76dcd8cd7170233cf4a66aa832f78805`.

### `pool_frontier_validation_next4`

`AspisPoolHashAfterstateReverse4.lean:12`. Local symbolic component used by the consumer discharges.

```lean
theorem pool_frontier_validation_next4 (a : Array (Array U32 8#usize) 20#usize)
    (i : Usize) (hi : i.val < 20)
    (h : validate_verified_afterstate_loop a i = .ok (.Ok ())) :
    aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
      (a.val[i.val]'(by have := a.property; scalar_tac)) = .ok true ∧
    validate_verified_afterstate_loop a (Usize.wrapping_add i 1#usize) = .ok (.Ok ())
```

### `afterstate_frontier_reverse4`

`AspisPoolHashAfterstateReverse4.lean:41`. Local symbolic component used by the consumer discharges.

```lean
theorem afterstate_frontier_reverse4 (a : Array (Array U32 8#usize) 20#usize)
    (i : Usize) (hi : i.val ≤ 20)
    (h : AspisX2.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop a i = .ok (.Ok ())) :
    AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate_loop a i = .ok (.Ok ())
```

### `afterstate_validation_reverse4`

`AspisPoolHashAfterstateReverse4.lean:74`. Local symbolic component used by the consumer discharges.

```lean
theorem afterstate_validation_reverse4
    (a : AspisX1.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (h : AspisX2.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate
      (poolPoolV1PairVerifiedAfterstateV1 a) = .ok (.Ok ())) :
    AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate a = .ok (.Ok ())
```

## `AspisPoolHashAuthenticatedLane4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashAuthenticatedLane4.lean`. SHA256 `144d9b1bbe0e0871156f9f392fef95a03b33028a9fc82601900bc279b2876dfa`.

### `authenticated_write_spec4`

`AspisPoolHashAuthenticatedLane4.lean:10`. Local symbolic component used by the consumer discharges.

```lean
theorem authenticated_write_spec4 (a : Frontier12) (bytes : Slice U8)
    (length : bytes.val.length = 688) :
    pair_forest.encode_lane_from_authenticated_result_v1_loop2
      ⟨⟨Array.to_slice a,0⟩,0#usize⟩ bytes ⦃ fun out => out.val.length = 688 ⦄
```

### `authenticated_lane4`

`AspisPoolHashAuthenticatedLane4.lean:20`. Consumer discharge or explicit consumer obstruction.

```lean
theorem authenticated_lane4 : AuthenticatedLanePositiveGoal22
```

## `AspisPoolHashAuthenticatedWrite4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashAuthenticatedWrite4.lean`. SHA256 `b03fe7112822f867183900915873111879d70b0443a5926ed17fe6f1072aba8d`.

### `authenticated_write_suffix4`

`AspisPoolHashAuthenticatedWrite4.lean:12`. Local symbolic component used by the consumer discharges.

```lean
theorem authenticated_write_suffix4 (a : Frontier12) (bytes : Slice U8)
    (length : bytes.val.length = 688) (i : Usize) (bound : i.val ≤ 20) :
    ∃ out, pair_forest.encode_lane_from_authenticated_result_v1_loop2 (frontierIter a i) bytes = .ok out ∧
      out.val.length = 688
```

## `AspisPoolHashAuthenticatedWriteStep4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashAuthenticatedWriteStep4.lean`. SHA256 `653ebdc7d7de6db683d1fe78ea7e41b0174e802c4525ce18ea5263def6406832`.

### `authenticated_write_step4`

`AspisPoolHashAuthenticatedWriteStep4.lean:13`. Local symbolic component used by the consumer discharges.

```lean
theorem authenticated_write_step4 (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Slice U8) (length : bytes.val.length = 688) (i : Usize) (hi : i.val < 20) :
    pair_forest.encode_lane_from_authenticated_result_v1_loop2.body (frontierIter a i) bytes =
      .ok (.cont (frontierIter a (Usize.wrapping_add i 1#usize),
        slicePut4 bytes length i.val (a.val[i.val]'(by have := a.property; scalar_tac))))
```

## `AspisPoolHashCheckpointCodec4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashCheckpointCodec4.lean`. SHA256 `a456e2d1ad530fec926788da8d7e8f85df4b4fc70628837f82b6fafcfce8defd`.

### `checkpoint_decode4`

`AspisPoolHashCheckpointCodec4.lean:12`. Local symbolic component used by the consumer discharges.

```lean
theorem checkpoint_decode4 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (c : Checkpoint18) (hm : NonzeroBytes18 c.master) (hd : NonzeroBytes18 c.deployment_domain)
    (root : CanonicalWords11 c.global_root) (sequences : ∀ n ∈ c.lane_sequences.val, n.val ≤ 1048576) :
    decode_pool_v1_pair_forest_checkpoint_v1 (Array.to_slice (checkpointImage4 c)) = .ok (.Ok c)
```

### `checkpoint_codec4`

`AspisPoolHashCheckpointCodec4.lean:33`. Consumer discharge or explicit consumer obstruction.

```lean
theorem checkpoint_codec4 : CheckpointCodecGoal18
```

## `AspisPoolHashCheckpointEncode4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashCheckpointEncode4.lean`. SHA256 `bf52619e02ecd8646dfa621eedfe68be18093c5bb855b6be8e032533a6a537a1`.

### `checkpoint_encode4`

`AspisPoolHashCheckpointEncode4.lean:10`. Local symbolic component used by the consumer discharges.

```lean
theorem checkpoint_encode4 (c : Checkpoint18) (hm : NonzeroBytes18 c.master)
    (hd : NonzeroBytes18 c.deployment_domain) (root : CanonicalWords11 c.global_root)
    (sequences : ∀ n ∈ c.lane_sequences.val, n.val ≤ 1048576) :
    encode_pool_v1_pair_forest_checkpoint_v1 c = .ok (.Ok (checkpointImage4 c))
```

## `AspisPoolHashCheckpointImage4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashCheckpointImage4.lean`. SHA256 `57f87c42feed1bac51d716a142a2a87c95c681fd9caf2c53df97043494349abb`.

### `sequence_bytes_length4`

`AspisPoolHashCheckpointImage4.lean:18`. Local symbolic component used by the consumer discharges.

```lean
theorem sequence_bytes_length4 (a : Array U64 8#usize) : (sequenceBytes4 a).length = 64
```

### `checkpoint_head_length4`

`AspisPoolHashCheckpointImage4.lean:25`. Local symbolic component used by the consumer discharges.

```lean
theorem checkpoint_head_length4 (c : Checkpoint18) : (checkpointHead4 c).length = 112
```

### `checkpoint_sequence_range4`

`AspisPoolHashCheckpointImage4.lean:34`. Local symbolic component used by the consumer discharges.

```lean
theorem checkpoint_sequence_range4 (c : Checkpoint18) (i : Fin 8) :
    (checkpointImage4 c).val.slice (112+8*i.val) (120+8*i.val) =
      (core.num.U64.to_le_bytes c.lane_sequences[i.val]!).val
```

## `AspisPoolHashCheckpointParts4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashCheckpointParts4.lean`. SHA256 `8d467388082d34135e6040a3d1f091548c10f90401b0c7fcec1bd31d0394f969`.

### `checkpoint_layout4`

`AspisPoolHashCheckpointParts4.lean:10`. Local symbolic component used by the consumer discharges.

```lean
theorem checkpoint_layout4 (c : Checkpoint18) :
    (checkpointImage4 c).val = checkpointHead4 c ++ sequenceBytes4 c.lane_sequences ++ List.replicate 16 0#u8
```

### `checkpoint_parts4`

`AspisPoolHashCheckpointParts4.lean:15`. Local symbolic component used by the consumer discharges.

```lean
theorem checkpoint_parts4 (c : Checkpoint18) :
    let bytes := Array.to_slice (checkpointImage4 c)
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes {«end» := 4#usize} =
      .ok (Array.to_slice POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC) ∧
    Slice.index_usize bytes 4#usize = .ok 2#u8 ∧
    Slice.index_usize bytes 5#usize = .ok 8#u8 ∧
    Slice.index_usize bytes 6#usize = .ok 1#u8 ∧
    Slice.index_usize bytes 7#usize = .ok c.bump ∧
    rangeSlice2 bytes 176#usize 192#usize = .ok (Array.to_slice (zeroBytes3 16#usize)) ∧
    rangeSlice2 bytes 8#usize 40#usize = .ok (Array.to_slice c.master) ∧
    rangeSlice2 bytes 40#usize 72#usize = .ok (Array.to_slice c.deployment_domain) ∧
    rangeSlice2 bytes 72#usize 80#usize = .ok (Array.to_slice (core.num.U64.to_le_bytes c.checkpoint_sequence)) ∧
    rangeSlice2 bytes 80#usize 112#usize = .ok (Array.to_slice (digestEncoderBytes c.global_root))
```

## `AspisPoolHashCheckpointRead4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashCheckpointRead4.lean`. SHA256 `ae3fa04efcc56c88c18d580228de24a1d517a3a8a646b74778a505bf520fa38a`.

### `checkpoint_read_suffix4`

`AspisPoolHashCheckpointRead4.lean:10`. Local symbolic component used by the consumer discharges.

```lean
theorem checkpoint_read_suffix4 (c : Checkpoint18) (state : Array U64 8#usize) (i : Usize) (hi : i.val ≤ 8)
    (previous : ∀ j : Fin 8, j.val < i.val → state[j.val]! = c.lane_sequences[j.val]!) :
    lane_sequences_at_loop (Array.to_slice (checkpointImage4 c)) 112#usize state i =
      .ok c.lane_sequences
```

### `checkpoint_sequences4`

`AspisPoolHashCheckpointRead4.lean:54`. Local symbolic component used by the consumer discharges.

```lean
theorem checkpoint_sequences4 (c : Checkpoint18) :
    lane_sequences_at (Array.to_slice (checkpointImage4 c)) 112#usize = .ok c.lane_sequences
```

## `AspisPoolHashCheckpointReadStep4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashCheckpointReadStep4.lean`. SHA256 `1d1fb4d5db5ad506490824866e33a676b6f2bc2086806758eeda11bb2e0f7a1b`.

### `checkpoint_read_range4`

`AspisPoolHashCheckpointReadStep4.lean:11`. Local symbolic component used by the consumer discharges.

```lean
theorem checkpoint_read_range4 (c : Checkpoint18) (i : Usize) (hi : i.val < 8) :
    rangeSlice2 (Array.to_slice (checkpointImage4 c))
      (Usize.wrapping_add 112#usize (Usize.wrapping_mul 8#usize i))
      (Usize.wrapping_add (Usize.wrapping_add 112#usize (Usize.wrapping_mul 8#usize i)) 8#usize) =
      .ok (Array.to_slice (core.num.U64.to_le_bytes c.lane_sequences[i.val]!))
```

### `checkpoint_read_cell4`

`AspisPoolHashCheckpointReadStep4.lean:31`. Local symbolic component used by the consumer discharges.

```lean
theorem checkpoint_read_cell4 (c : Checkpoint18) (state : Array U64 8#usize) (i : Usize) (hi : i.val < 8) :
    lane_sequences_at_loop.body (Array.to_slice (checkpointImage4 c)) 112#usize state i =
      .ok (.cont (Aeneas.Std.Array.set state i c.lane_sequences[i.val]!,Usize.wrapping_add i 1#usize))
```

## `AspisPoolHashCheckpointTail4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashCheckpointTail4.lean`. SHA256 `abff9de0da884f91744e618c449d3ed0913e4463f367c8e8eeb3ec8ebdcf099e`.

### `checkpoint_tail4`

`AspisPoolHashCheckpointTail4.lean:9`. Local symbolic component used by the consumer discharges.

```lean
theorem checkpoint_tail4 (c : Checkpoint18) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      (Array.to_slice (checkpointImage4 c)) {start := 176#usize} = .ok (Array.to_slice (zeroBytes3 16#usize))
```

## `AspisPoolHashCheckpointWrite4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashCheckpointWrite4.lean`. SHA256 `54665985ed3a53774d7f26c405788d423310803809da9fe0d460cb007ff6dce3`.

### `checkpoint_put_next4`

`AspisPoolHashCheckpointWrite4.lean:11`. Local symbolic component used by the consumer discharges.

```lean
theorem checkpoint_put_next4 (c : Checkpoint18) (i : Fin 8) :
    sequencePut4 (checkpointPartial4 c i.val (by omega)) i.val c.lane_sequences[i.val]! =
      checkpointPartial4 c (i.val+1) (by omega)
```

### `checkpoint_write_loop4`

`AspisPoolHashCheckpointWrite4.lean:19`. Local symbolic component used by the consumer discharges.

```lean
theorem checkpoint_write_loop4 (c : Checkpoint18) (i : Usize) (hi : i.val ≤ 8) :
    encode_pool_v1_pair_forest_checkpoint_v1_loop c.lane_sequences (checkpointPartial4 c i.val hi) i =
      .ok (checkpointImage4 c)
```

## `AspisPoolHashFrontierIter4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashFrontierIter4.lean`. SHA256 `400226e96929c7fd05d3c847bcabebba95f10c49c479f950b78f5f1b86f465c8`.

### `frontier_next4`

`AspisPoolHashFrontierIter4.lean:9`. Local symbolic component used by the consumer discharges.

```lean
theorem frontier_next4 (a : Frontier12) (i : Usize) (hi : i.val < 20) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter Digest12) (frontierIter a i) =
      .ok (some (i,frontierAt a ⟨i.val,hi⟩),frontierIter a (Usize.wrapping_add i 1#usize))
```

### `frontier_done4`

`AspisPoolHashFrontierIter4.lean:22`. Local symbolic component used by the consumer discharges.

```lean
theorem frontier_done4 (a : Frontier12) (i : Usize) (hi : 20 ≤ i.val) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter Digest12) (frontierIter a i) =
      .ok (none,frontierIter a i)
```

## `AspisPoolHashHint4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashHint4.lean`. SHA256 `a1b30d007f1077209e3c9cd55283437d140b662a4045100193e36e5bfe3f43d6`.

### `hint_split4`

`AspisPoolHashHint4.lean:9`. Consumer discharge or explicit consumer obstruction.

```lean
theorem hint_split4 : HintSplitGoal18
```

## `AspisPoolHashInvariantFrontier4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashInvariantFrontier4.lean`. SHA256 `f6588c1d11692708408ec7159ed22e4a4faa583ba7261e268f658fe47520873a`.

### `invariant_frontier_suffix4`

`AspisPoolHashInvariantFrontier4.lean:11`. Local symbolic component used by the consumer discharges.

```lean
theorem invariant_frontier_suffix4 (tree : Tree12) (empty : EmptyRoots12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (shape : FrontierShape12 tree.next_leaf_index tree.frontier empty)
    (canonical : CanonicalNodes12 tree.frontier) (state : Frontier12) (i : Usize) (hi : i.val ≤ 20)
    (previous : ∀ j : Fin 20, j.val < i.val → state[j.val]! = tree.frontier[j.val]!) :
    pair_forest.decode_lane_bytes_from_program_invariant_v1_loop (Array.to_slice (treeImage3 tree)) tree.next_leaf_index state 0#u8 i =
      .ok (tree.frontier,0#u8)
```

### `invariant_frontier4`

`AspisPoolHashInvariantFrontier4.lean:65`. Consumer discharge or explicit consumer obstruction.

```lean
theorem invariant_frontier4 : InvariantFrontierGoal19
```

## `AspisPoolHashInvariantStep4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashInvariantStep4.lean`. SHA256 `db22ac2fc9f351dd8a2e7473ae81d99602579596dc75410926b18ba0e64988df`.

### `invariant_frontier_step4`

`AspisPoolHashInvariantStep4.lean:11`. Local symbolic component used by the consumer discharges.

```lean
theorem invariant_frontier_step4 (tree : Tree12) (empty : EmptyRoots12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (shape : FrontierShape12 tree.next_leaf_index tree.frontier empty)
    (state : Frontier12) (i : Usize) (hi : i.val < 20)
    (canonical : CanonicalWords11 (frontierAt tree.frontier ⟨i.val,hi⟩)) :
    pair_forest.decode_lane_bytes_from_program_invariant_v1_loop.body
      (Array.to_slice (treeImage3 tree)) tree.next_leaf_index state 0#u8 i =
      .ok (.cont (Aeneas.Std.Array.set state i (frontierAt tree.frontier ⟨i.val,hi⟩),
        0#u8,Usize.wrapping_add i (1#usize)))
```

## `AspisPoolHashLateEncode4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashLateEncode4.lean`. SHA256 `f838e7048b30edf04b54477f540e0c67766fbcd33708752cedb1c78830c14480`.

### `late_bytes4`

`AspisPoolHashLateEncode4.lean:10`. Local symbolic component used by the consumer discharges.

```lean
theorem late_bytes4 : POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_BYTES = .ok 1520#usize
```

### `late_encode_one4`

`AspisPoolHashLateEncode4.lean:16`. Local symbolic component used by the consumer discharges.

```lean
theorem late_encode_one4 (row : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (statement : PoolV1PairLatePublicStatementV1) (output : Slice U8)
    (length : output.val.length = 1520) (before : statement.live_snapshot.next_pair_index = 1#u64)
    (after : statement.candidate_afterstate.next_pair_index = 2#u64)
    (liveValid : validate_pool_v1_pair_live_snapshot_v1 statement.live_snapshot = .ok (.Ok ()))
    (afterValid : aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate statement.candidate_afterstate = .ok (.Ok ())) :
    encode_pool_v1_pair_late_public_statement_v1 statement output
      ⦃ fun out => out.1 = .Ok () ∧ out.2.val.length = 1520 ⦄
```

## `AspisPoolHashMarkerEncoding4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashMarkerEncoding4.lean`. SHA256 `174601669842e85180eb5713188cbc0b3117352e2605b1df121e8acc5e17f710`.

### `marker_encoding4`

`AspisPoolHashMarkerEncoding4.lean:8`. Consumer discharge or explicit consumer obstruction.

```lean
theorem marker_encoding4 : MarkerEncodingGoal18
```

## `AspisPoolHashMarkerPack4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashMarkerPack4.lean`. SHA256 `90ee72c7f5b2ad5fc2b73d63537faffe36cfd3764f177a43bdab6591fea43540`.

### `pack_outer4`

`AspisPoolHashMarkerPack4.lean:10`. Local symbolic component used by the consumer discharges.

```lean
theorem pack_outer4 (digest : Array U8 32#usize) (seed : Array U8 32#usize)
    (chunk : Usize) (bound : chunk.val ≤ 4) (ascii : AsciiSeed4 seed) :
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1_loop0 digest seed chunk
      ⦃ fun out => AsciiSeed4 out ⦄
```

### `marker_pack4`

`AspisPoolHashMarkerPack4.lean:31`. Consumer discharge or explicit consumer obstruction.

```lean
theorem marker_pack4 : MarkerPackGoal18
```

## `AspisPoolHashNextLane4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashNextLane4.lean`. SHA256 `a1d356316e5c2d0ea388cacb520a47d0f8db76a76c1b16b48ac9689e004e59af`.

### `next_lane_step4`

`AspisPoolHashNextLane4.lean:12`. Local symbolic component used by the consumer discharges.

```lean
theorem next_lane_step4 (lane : Lane12) (result : TerminalResult18) (empty : EmptyRoots12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (shape : FrontierShape12 result.verified_afterstate.next_pair_index result.verified_afterstate.next_frontier empty)
    (i : Usize) (hi : i.val < 20) :
    pair_forest.next_pair_forest_lane_v1_loop.body lane.bump lane.master lane.lane_id
      result.verified_afterstate.next_pair_index result.verified_afterstate.next_root result.verified_afterstate.next_frontier
      (frontierIter result.verified_afterstate.next_frontier i) =
      .ok (.cont (frontierIter result.verified_afterstate.next_frontier (Usize.wrapping_add i 1#usize)))
```

### `next_lane_suffix4`

`AspisPoolHashNextLane4.lean:32`. Local symbolic component used by the consumer discharges.

```lean
theorem next_lane_suffix4 (lane : Lane12) (result : TerminalResult18) (empty : EmptyRoots12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (shape : FrontierShape12 result.verified_afterstate.next_pair_index result.verified_afterstate.next_frontier empty)
    (i : Usize) (hi : i.val ≤ 20) :
    pair_forest.next_pair_forest_lane_v1_loop (frontierIter result.verified_afterstate.next_frontier i)
      lane.bump lane.master lane.lane_id result.verified_afterstate.next_pair_index
      result.verified_afterstate.next_root result.verified_afterstate.next_frontier =
      .ok (.Ok ⟨lane.bump,lane.master,lane.lane_id,
        ⟨result.verified_afterstate.next_pair_index,result.verified_afterstate.next_root,result.verified_afterstate.next_frontier⟩⟩)
```

### `next_lane4`

`AspisPoolHashNextLane4.lean:59`. Consumer discharge or explicit consumer obstruction.

```lean
theorem next_lane4 : NextLaneRowGoal18
```

## `AspisPoolHashPackArithmetic4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashPackArithmetic4.lean`. SHA256 `b5aebace0a74ac583d81babea75605b6c0e8225416bbca827e4bf78271833ed0`.

### `pack_index4`

`AspisPoolHashPackArithmetic4.lean:7`. Local symbolic component used by the consumer discharges.

```lean
theorem pack_index4 (stride chunk pos : Usize)
    (hs : stride.val ≤ 8) (hc : chunk.val < 4) (hp : pos.val < 8) :
    (Usize.wrapping_add (Usize.wrapping_mul stride chunk) pos).val =
      stride.val*chunk.val+pos.val ∧ stride.val*chunk.val+pos.val < 32
```

### `pack_ascii4`

`AspisPoolHashPackArithmetic4.lean:18`. Local symbolic component used by the consumer discharges.

```lean
theorem pack_ascii4 (word : U64) (shift : U32) :
    (UScalar.cast .U8 (U64.wrapping_shr word shift &&& (127#u64))).val < 128
```

## `AspisPoolHashPackRead4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashPackRead4.lean`. SHA256 `c7807f7cea68b245c8d138d150ce090982266e6896d1f6b3cc0022641522f6bc`.

### `pack_read4`

`AspisPoolHashPackRead4.lean:8`. Local symbolic component used by the consumer discharges.

```lean
theorem pack_read4 (digest : Array U8 32#usize) (chunk : Usize)
    (chunkBound : chunk.val < 4) (word : U64) (byte : Usize) (byteBound : byte.val ≤ 7) :
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop0 digest chunk word byte
      ⦃ fun _ => True ⦄
```

## `AspisPoolHashPackWrite4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashPackWrite4.lean`. SHA256 `84a3ea3e791b75a0c905cc0ff07aec2f5ea8dc88e0231a39751598639cfa02d4`.

### `pack_write4`

`AspisPoolHashPackWrite4.lean:10`. Local symbolic component used by the consumer discharges.

```lean
theorem pack_write4 (seed : Array U8 32#usize) (chunk : Usize) (word : U64)
    (chunkBound : chunk.val < 4) (ascii : AsciiSeed4 seed) (group : Usize) (groupBound : group.val ≤ 8) :
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop1 seed chunk word group
      ⦃ fun out => AsciiSeed4 out ⦄
```

## `AspisPoolHashPlainValidation4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashPlainValidation4.lean`. SHA256 `1c49dbca6e0a1d3d9c1b7f2993664482ddf10414c227dc43f5d4f4c851a604bc`.

### `snapshot_frontier_valid4`

`AspisPoolHashPlainValidation4.lean:10`. Local symbolic component used by the consumer discharges.

```lean
theorem snapshot_frontier_valid4 (a : Array (Array U32 8#usize) 20#usize)
    (hc : ∀ j : Fin 20, AspisX2.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
      (frontierAt a j) = .ok true) (i : Usize) (hi : i.val ≤ 20) :
    aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1_loop a i = .ok (.Ok ())
```

### `canonical_frontier_checks4`

`AspisPoolHashPlainValidation4.lean:43`. Local symbolic component used by the consumer discharges.

```lean
theorem canonical_frontier_checks4 (f : Frontier12) (canonical : CanonicalNodes12 f) :
    ∀ j : Fin 20, aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical (frontierAt f j) = .ok true
```

### `afterstate_valid4`

`AspisPoolHashPlainValidation4.lean:51`. Local symbolic component used by the consumer discharges.

```lean
theorem afterstate_valid4 (a : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (positive : 0 < a.next_pair_index.val) (bound : a.next_pair_index.val ≤ 1048576)
    (root : CanonicalWords11 a.next_root) (nodes : CanonicalNodes12 a.next_frontier) :
    aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate a = .ok (.Ok ())
```

### `afterstate_encode_success4`

`AspisPoolHashPlainValidation4.lean:62`. Local symbolic component used by the consumer discharges.

```lean
theorem afterstate_encode_success4 (a : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (valid : aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate a = .ok (.Ok ())) :
    ∃ image : Array U8 688#usize,
      aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1 a = .ok (.Ok image)
```

### `snapshot_valid4`

`AspisPoolHashPlainValidation4.lean:74`. Local symbolic component used by the consumer discharges.

```lean
theorem snapshot_valid4 (s : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (pool : s.pool.val ≠ List.replicate 32 0#u8) (deployment : s.deployment_domain.val ≠ List.replicate 32 0#u8)
    (sequence : s.sequence = s.next_pair_index) (bound : s.next_pair_index.val < 1048576)
    (root : CanonicalWords11 s.current_root) (nodes : CanonicalNodes12 s.frontier) :
    aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1 s = .ok (.Ok ())
```

## `AspisPoolHashRegistryCorrected4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashRegistryCorrected4.lean`. SHA256 `63335203a2d6344a332498f2cf13196b82c38b6189cae2783a5bcf6403b79310`.

### `registry_entry_valid4`

`AspisPoolHashRegistryCorrected4.lean:11`. Local symbolic component used by the consumer discharges.

```lean
theorem registry_entry_valid4 (master verifier profile release binding : Array U8 32#usize) (bump : U8)
    (nonzero : ∀ b ∈ [master,verifier,profile,release,binding], NonzeroBytes18 b) :
    validate_verifier_registry_entry_v1 (RegistryEntry21 master verifier profile release binding bump) = .ok (.Ok ())
```

### `registry_entry_decode4`

`AspisPoolHashRegistryCorrected4.lean:24`. Local symbolic component used by the consumer discharges.

```lean
theorem registry_entry_decode4 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (master verifier profile release binding : Array U8 32#usize) (bump : U8)
    (nonzero : ∀ b ∈ [master,verifier,profile,release,binding], NonzeroBytes18 b) :
    decode_verifier_registry_entry_v1 (Array.to_slice (registryEntryImage4 master verifier profile release binding bump)) =
      .ok (.Ok (RegistryEntry21 master verifier profile release binding bump))
```

### `registry_images_largest_domain4`

`AspisPoolHashRegistryCorrected4.lean:46`. Consumer discharge or explicit consumer obstruction.

```lean
theorem registry_images_largest_domain4 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (master verifier authority binding profile release : Array U8 32#usize) (rb eb : U8) (delay : U64)
    (nonzero : ∀ b ∈ [master,verifier,authority,binding,profile,release], NonzeroBytes18 b) :
    (∃ (ri : Array U8 128#usize) (ei : Array U8 192#usize),
      decode_verifier_registry_v1 (Array.to_slice ri) = .ok (.Ok (RegistryDelay4 master authority binding rb delay)) ∧
      decode_verifier_registry_entry_v1 (Array.to_slice ei) = .ok (.Ok (RegistryEntry21 master verifier profile release binding eb))) ↔
      delay ≠ 0#u64
```

## `AspisPoolHashRegistryDecode4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashRegistryDecode4.lean`. SHA256 `99b8be649f9c3a84ddb23b711860baf495ccfac45f59b10b823a5c4d1d51b6d1`.

### `registry_delay_decode4`

`AspisPoolHashRegistryDecode4.lean:13`. Local symbolic component used by the consumer discharges.

```lean
theorem registry_delay_decode4 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (master authority binding : Array U8 32#usize) (bump : U8) (delay : U64)
    (hm : NonzeroBytes18 master) (ha : NonzeroBytes18 authority) (hb : NonzeroBytes18 binding) :
    decode_verifier_registry_v1 (Array.to_slice (registryImage4 master authority binding bump delay)) =
      .ok (if delay = 0#u64 then .Err PoolV1VerifierRegistryFormatError.InvalidActivationDelay
        else .Ok (RegistryDelay4 master authority binding bump delay))
```

### `registry_decodable_largest_domain4`

`AspisPoolHashRegistryDecode4.lean:32`. Local symbolic component used by the consumer discharges.

```lean
theorem registry_decodable_largest_domain4 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (master authority binding : Array U8 32#usize) (bump : U8) (delay : U64)
    (hm : NonzeroBytes18 master) (ha : NonzeroBytes18 authority) (hb : NonzeroBytes18 binding) :
    (∃ image : Array U8 128#usize, decode_verifier_registry_v1 (Array.to_slice image) =
      .ok (.Ok (RegistryDelay4 master authority binding bump delay))) ↔ delay ≠ 0#u64
```

## `AspisPoolHashRegistryDomain4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashRegistryDomain4.lean`. SHA256 `ebf0b4e959f1c30560c1131f545f100e524cb5cb1b3a453e33328d9b5e8135db`.

### `registry_delay_result4`

`AspisPoolHashRegistryDomain4.lean:14`. Local symbolic component used by the consumer discharges.

```lean
theorem registry_delay_result4 (master authority binding : Array U8 32#usize) (bump : U8) (delay : U64)
    (hm : NonzeroBytes18 master) (ha : NonzeroBytes18 authority) (hb : NonzeroBytes18 binding) :
    validate_verifier_registry_v1 (RegistryDelay4 master authority binding bump delay) =
      .ok (if delay = 0#u64 then .Err PoolV1VerifierRegistryFormatError.InvalidActivationDelay else .Ok ())
```

### `registry_largest_domain4`

`AspisPoolHashRegistryDomain4.lean:31`. Local symbolic component used by the consumer discharges.

```lean
theorem registry_largest_domain4 (master authority binding : Array U8 32#usize) (bump : U8) (delay : U64)
    (hm : NonzeroBytes18 master) (ha : NonzeroBytes18 authority) (hb : NonzeroBytes18 binding) :
    validate_verifier_registry_v1 (RegistryDelay4 master authority binding bump delay) = .ok (.Ok ()) ↔
      delay ≠ 0#u64
```

## `AspisPoolHashRegistryEntryImage4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashRegistryEntryImage4.lean`. SHA256 `a4243449992acf52b04535ad9ffe710bdb86bdbb9069388b1270085cf16c6eea`.

### `registry_entry_parts4`

`AspisPoolHashRegistryEntryImage4.lean:15`. Local symbolic component used by the consumer discharges.

```lean
theorem registry_entry_parts4 (master verifier profile release binding : Array U8 32#usize) (bump : U8) :
    let bytes := Array.to_slice (registryEntryImage4 master verifier profile release binding bump)
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes {«end» := 4#usize} =
      .ok (Array.to_slice POOL_V1_VERIFIER_ENTRY_MAGIC) ∧
    Slice.index_usize bytes 4#usize = .ok 2#u8 ∧
    Slice.index_usize bytes 5#usize = .ok 1#u8 ∧
    Slice.index_usize bytes 6#usize = .ok 1#u8 ∧
    Slice.index_usize bytes 7#usize = .ok bump ∧
    rangeSlice2 bytes 184#usize 192#usize = .ok (Array.to_slice (Array.repeat 8#usize 0#u8)) ∧
    rangeSlice2 bytes 8#usize 40#usize = .ok (Array.to_slice master) ∧
    rangeSlice2 bytes 40#usize 72#usize = .ok (Array.to_slice verifier) ∧
    rangeSlice2 bytes 72#usize 104#usize = .ok (Array.to_slice profile) ∧
    rangeSlice2 bytes 104#usize 136#usize = .ok (Array.to_slice release) ∧
    rangeSlice2 bytes 136#usize 144#usize = .ok (Array.to_slice (core.num.U64.to_le_bytes 0#u64)) ∧
    rangeSlice2 bytes 144#usize 152#usize = .ok (Array.to_slice (core.num.U64.to_le_bytes core.num.U64.MAX)) ∧
    rangeSlice2 bytes 152#usize 184#usize = .ok (Array.to_slice binding)
```

## `AspisPoolHashRegistryFinding4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashRegistryFinding4.lean`. SHA256 `fd2af48feb8b56acf9fef43c22700fc7a94db20d3d43b7d9d29098530590036d`.

### `registry_decode_valid4`

`AspisPoolHashRegistryFinding4.lean:10`. Local symbolic component used by the consumer discharges.

```lean
theorem registry_decode_valid4 (bytes : Slice U8) (registry : RegistryValue21)
    (h : decode_verifier_registry_v1 bytes = .ok (.Ok registry)) :
    validate_verifier_registry_v1 registry = .ok (.Ok ())
```

### `registry_zero_delay_rejects4`

`AspisPoolHashRegistryFinding4.lean:39`. Local symbolic component used by the consumer discharges.

```lean
theorem registry_zero_delay_rejects4 (master authority binding : Array U8 32#usize) (bump : U8)
    (hm : NonzeroBytes18 master) (ha : NonzeroBytes18 authority) (hb : NonzeroBytes18 binding) :
    validate_verifier_registry_v1 (Registry21 master authority binding bump) =
      .ok (.Err PoolV1VerifierRegistryFormatError.InvalidActivationDelay)
```

### `registry_images_false4`

`AspisPoolHashRegistryFinding4.lean:56`. Consumer discharge or explicit consumer obstruction.

```lean
theorem registry_images_false4 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) :
    ¬ RegistryImagesGoal21
```

## `AspisPoolHashRegistryImage4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashRegistryImage4.lean`. SHA256 `0367d0ff611bd6d9337213397fad765a20868dc9aa97b63fc67125ebd18d2467`.

### `registry_parts4`

`AspisPoolHashRegistryImage4.lean:17`. Local symbolic component used by the consumer discharges.

```lean
theorem registry_parts4 (master authority binding : Array U8 32#usize) (bump : U8) (delay : U64) :
    let bytes := Array.to_slice (registryImage4 master authority binding bump delay)
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes {«end» := 4#usize} =
      .ok (Array.to_slice POOL_V1_VERIFIER_REGISTRY_MAGIC) ∧
    Slice.index_usize bytes 4#usize = .ok 2#u8 ∧
    Slice.index_usize bytes 5#usize = .ok 0#u8 ∧
    Slice.index_usize bytes 6#usize = .ok bump ∧
    Slice.index_usize bytes 7#usize = .ok 0#u8 ∧
    rangeSlice2 bytes 120#usize 128#usize = .ok (Array.to_slice (Array.repeat 8#usize 0#u8)) ∧
    rangeSlice2 bytes 8#usize 40#usize = .ok (Array.to_slice master) ∧
    rangeSlice2 bytes 40#usize 72#usize = .ok (Array.to_slice authority) ∧
    rangeSlice2 bytes 72#usize 104#usize = .ok (Array.to_slice binding) ∧
    rangeSlice2 bytes 104#usize 112#usize = .ok (Array.to_slice (core.num.U64.to_le_bytes 0#u64)) ∧
    rangeSlice2 bytes 112#usize 120#usize = .ok (Array.to_slice (core.num.U64.to_le_bytes delay))
```

## `AspisPoolHashResultComponents4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashResultComponents4.lean`. SHA256 `0a2ba50ef005cf6eaca50fe0bf0ce9a0d32da0f8689b5e05c942af41e9b67261`.

### `pool_result_encoded_valid4`

`AspisPoolHashResultComponents4.lean:10`. Local symbolic component used by the consumer discharges.

```lean
theorem pool_result_encoded_valid4 (r : PoolV1PairForestTerminalResultV1)
    (b : Array U8 792#usize)
    (h : encode_pool_v1_pair_forest_terminal_result_v1 r = .ok (.Ok b)) :
    validate_result r = .ok (.Ok ())
```

### `pool_afterstate_encoded_valid4`

`AspisPoolHashResultComponents4.lean:24`. Local symbolic component used by the consumer discharges.

```lean
theorem pool_afterstate_encoded_valid4 (a : PoolV1PairVerifiedAfterstateV1)
    (b : Array U8 688#usize)
    (h : encode_pool_v1_pair_verified_afterstate_v1 a = .ok (.Ok b)) :
    validate_verified_afterstate a = .ok (.Ok ())
```

### `pool_result_bindings4`

`AspisPoolHashResultComponents4.lean:37`. Local symbolic component used by the consumer discharges.

```lean
theorem pool_result_bindings4 (r : PoolV1PairForestTerminalResultV1)
    (h : validate_result r = .ok (.Ok ())) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.master_account
      (Array.repeat 32#usize 0#u8) = .ok false ∧
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.selected_lane_account
      (Array.repeat 32#usize 0#u8) = .ok false ∧
    aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1
      r.nullifier = .ok (.Ok r.output_lane)
```

## `AspisPoolHashResultEncoding4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashResultEncoding4.lean`. SHA256 `7c8b72ebf0b5899b848664d1b0acc696a3c2203d06a4bd50cf8c5014c40c4b94`.

### `result_afterstate4`

`AspisPoolHashResultEncoding4.lean:11`. Local symbolic component used by the consumer discharges.

```lean
theorem result_afterstate4 (r : TerminalResult18)
    (h : validate_result r = .ok (.Ok ())) :
    ∃ a, aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
      r.verified_afterstate = .ok (.Ok a)
```

### `result_encoding4`

`AspisPoolHashResultEncoding4.lean:36`. Consumer discharge or explicit consumer obstruction.

```lean
theorem result_encoding4 : ResultEncodingGoal18
```

## `AspisPoolHashResultEquality4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashResultEquality4.lean`. SHA256 `6c10b6f3cdb7172c8b4be10c353e3805fc28b678162f69c1ab0d950c34cc441d`.

### `frontier_slice_eq4`

`AspisPoolHashResultEquality4.lean:11`. Local symbolic component used by the consumer discharges.

```lean
theorem frontier_slice_eq4 (a b : Slice Digest12) :
    core.slice.cmp.PartialEqSlice.eq (Array.Insts.CoreCmpPartialEqArray 8#usize aspis_core.field.M31.Insts.CoreCmpPartialEqM31) a b =
      .ok (decide (a = b))
```

### `frontier_eq_self4`

`AspisPoolHashResultEquality4.lean:22`. Local symbolic component used by the consumer discharges.

```lean
theorem frontier_eq_self4 (a : Frontier12) :
    core.array.equality.PartialEqArray.eq (Array.Insts.CoreCmpPartialEqArray 8#usize aspis_core.field.M31.Insts.CoreCmpPartialEqM31) a a = .ok true
```

### `afterstate_eq_self4`

`AspisPoolHashResultEquality4.lean:29`. Local symbolic component used by the consumer discharges.

```lean
theorem afterstate_eq_self4 (a : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1) :
    aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1.Insts.CoreCmpPartialEqPoolV1PairVerifiedAfterstateV1.eq a a = .ok true
```

## `AspisPoolHashResultReverse4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashResultReverse4.lean`. SHA256 `6b46f73546999f2c9c5d6b31eaffd462793c9598322ec676a791e39be9336c9c`.

### `verifier_result_covers4`

`AspisPoolHashResultReverse4.lean:16`. Local symbolic component used by the consumer discharges.

```lean
theorem verifier_result_covers4 (r : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1) :
    poolPoolV1PairForestTerminalResultV1 (verifierResult4 r) = r
```

### `map_decoded_success4`

`AspisPoolHashResultReverse4.lean:22`. Local symbolic component used by the consumer discharges.

```lean
theorem map_decoded_success4 {α β ε δ : Type} (f : α → β) (g : ε → δ)
    (action : Result (core.result.Result α ε)) (b : β)
    (h : mapDecoded f g action = .ok (.Ok b)) :
    ∃ a, action = .ok (.Ok a) ∧ f a = b
```

### `result_validation_reverse4`

`AspisPoolHashResultReverse4.lean:32`. Local symbolic component used by the consumer discharges.

```lean
theorem result_validation_reverse4
    (r : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
    (h : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.validate_result
      (poolPoolV1PairForestTerminalResultV1 r) = .ok (.Ok ())) :
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.validate_result r = .ok (.Ok ())
```

## `AspisPoolHashResultWire4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashResultWire4.lean`. SHA256 `bbd0e63f4e251a73606a9f825ea895316a77813d4530eaf42b32245da5f054d9`.

### `pool_result_wire4`

`AspisPoolHashResultWire4.lean:11`. Local symbolic component used by the consumer discharges.

```lean
theorem pool_result_wire4
    (r : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
    (a : Array U8 688#usize)
    (valid : validate_result (poolPoolV1PairForestTerminalResultV1 r) = .ok (.Ok ()))
    (afterstate : aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
      (poolPoolV1PairVerifiedAfterstateV1 r.verified_afterstate) = .ok (.Ok a)) :
    encode_pool_v1_pair_forest_terminal_result_v1 (poolPoolV1PairForestTerminalResultV1 r) =
      .ok (.Ok (resultWire r a))
```

## `AspisPoolHashSequenceStep4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashSequenceStep4.lean`. SHA256 `31d0a44d3316a8daacf54e45f67c7f49a035956e47126b750af13f4be415f039`.

### `sequence_indices4`

`AspisPoolHashSequenceStep4.lean:12`. Local symbolic component used by the consumer discharges.

```lean
theorem sequence_indices4 (i : Usize) (hi : i.val < 8) :
    (Usize.wrapping_mul 8#usize i).val = 8*i.val ∧
    (Usize.wrapping_add 112#usize (Usize.wrapping_mul 8#usize i)).val = 112+8*i.val ∧
    (Usize.wrapping_add (Usize.wrapping_add 112#usize (Usize.wrapping_mul 8#usize i)) 8#usize).val = 120+8*i.val ∧
    (Usize.wrapping_add i 1#usize).val = i.val+1
```

### `checkpoint_write_cell4`

`AspisPoolHashSequenceStep4.lean:33`. Local symbolic component used by the consumer discharges.

```lean
theorem checkpoint_write_cell4 (a : Array U64 8#usize) (bytes : Array U8 192#usize)
    (i : Usize) (hi : i.val < 8) :
    encode_pool_v1_pair_forest_checkpoint_v1_loop.body a bytes i =
      .ok (.cont (sequencePut4 bytes i.val a[i.val]!,Usize.wrapping_add i 1#usize))
```

## `AspisPoolHashShape4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashShape4.lean`. SHA256 `9e355e7ce3675fad82be99f231f4c222df163b0e4d615169f209f7c178a6b44c`.

### `shaped_comparison4`

`AspisPoolHashShape4.lean:12`. Local symbolic component used by the consumer discharges.

```lean
theorem shaped_comparison4 (n : U64) (f : Frontier12) (empty : EmptyRoots12)
    (shape : FrontierShape12 n f empty) (i : Usize) (bound : i.val < 20)
    (zero : (U64.wrapping_shr n (UScalar.cast .U32 i) &&& (1#u64)) = 0#u64) :
    f.val[i.val]'(by simp; omega) = empty.val[i.val]'(by simp; omega)
```

### `authenticated_shape_body4`

`AspisPoolHashShape4.lean:23`. Local symbolic component used by the consumer discharges.

```lean
theorem authenticated_shape_body4 (n : U64) (f : Frontier12) (empty : EmptyRoots12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty) (b : Bool) (i : Usize) :
    pair_forest.encode_lane_from_authenticated_result_v1_loop0.body n f b i =
      IncrementalMerkleTreeV1.validate_with_empty_roots_loop.body n f empty b i
```

### `authenticated_shape4`

`AspisPoolHashShape4.lean:33`. Local symbolic component used by the consumer discharges.

```lean
theorem authenticated_shape4 (n : U64) (f : Frontier12) (empty : EmptyRoots12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (shape : FrontierShape12 n f empty) :
    pair_forest.encode_lane_from_authenticated_result_v1_loop0 n f true 0#usize = .ok true
```

## `AspisPoolHashSnapshotEncode4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashSnapshotEncode4.lean`. SHA256 `c2befe7d15fa188710fab6cd81e96eb9ba9cc8960180d6c4de04cc81695cb8c7`.

### `snapshot_binding4`

`AspisPoolHashSnapshotEncode4.lean:10`. Local symbolic component used by the consumer discharges.

```lean
theorem snapshot_binding4 : POOL_V1_PAIR_TREE_FORMAT_BINDING ⦃ fun _ => True ⦄
```

### `snapshot_write_spec4`

`AspisPoolHashSnapshotEncode4.lean:15`. Local symbolic component used by the consumer discharges.

```lean
theorem snapshot_write_spec4 (a : BorrowFix12.Frontier12) (bytes : Slice U8)
    (length : bytes.val.length = 800) :
    encode_pool_v1_pair_live_snapshot_v1_loop ⟨⟨Array.to_slice a,0⟩,0#usize⟩ bytes
      ⦃ fun out => out.val.length = 800 ⦄
```

### `snapshot_encode4`

`AspisPoolHashSnapshotEncode4.lean:24`. Local symbolic component used by the consumer discharges.

```lean
theorem snapshot_encode4 (s : PoolV1PairLiveSnapshotV1) (output : Slice U8)
    (length : output.val.length = 800) (valid : validate_pool_v1_pair_live_snapshot_v1 s = .ok (.Ok ())) :
    encode_pool_v1_pair_live_snapshot_v1 s output
      ⦃ fun out => out.1 = .Ok () ∧ out.2.val.length = 800 ⦄
```

## `AspisPoolHashSnapshotWrite4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashSnapshotWrite4.lean`. SHA256 `1e429d642c1135be2b5e953d59608048e73ceca2d41d412dc63e62eb74bb8128`.

### `snapshot_write_suffix4`

`AspisPoolHashSnapshotWrite4.lean:12`. Local symbolic component used by the consumer discharges.

```lean
theorem snapshot_write_suffix4 (a : Frontier12) (bytes : Slice U8)
    (length : bytes.val.length = 800) (i : Usize) (bound : i.val ≤ 20) :
    ∃ out, aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1_loop (frontierIter a i) bytes = .ok out ∧
      out.val.length = 800
```

## `AspisPoolHashSnapshotWriteStep4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashSnapshotWriteStep4.lean`. SHA256 `e6505d48576c7c60e3c42a5813169d0545858c3d204f007f9b190d1e40c5b334`.

### `snapshot_indices4`

`AspisPoolHashSnapshotWriteStep4.lean:13`. Local symbolic component used by the consumer discharges.

```lean
theorem snapshot_indices4 (i : Usize) (h : i.val < 20) :
    (Usize.wrapping_mul 32#usize i).val = 32*i.val ∧
    (Usize.wrapping_add 160#usize (Usize.wrapping_mul 32#usize i)).val = 160+32*i.val ∧
    (Usize.wrapping_add (Usize.wrapping_add 160#usize (Usize.wrapping_mul 32#usize i)) 32#usize).val = 192+32*i.val ∧
    (Usize.wrapping_add i 1#usize).val = i.val+1
```

### `snapshot_write_step4`

`AspisPoolHashSnapshotWriteStep4.lean:41`. Local symbolic component used by the consumer discharges.

```lean
theorem snapshot_write_step4 (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Slice U8) (length : bytes.val.length = 800) (i : Usize) (hi : i.val < 20) :
    aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1_loop.body (frontierIter a i) bytes =
      .ok (.cont (frontierIter a (Usize.wrapping_add i 1#usize),
        snapshotPut4 bytes length i.val (a.val[i.val]'(by have := a.property; scalar_tac))))
```

## `AspisPoolHashTerminalCodec4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashTerminalCodec4.lean`. SHA256 `53b24ffd63fe4e31fa7fbb97983a52f46cb2aaa0a0606d6bf14b249f7c65a482`.

### `terminal_result_codec4`

`AspisPoolHashTerminalCodec4.lean:8`. Consumer discharge or explicit consumer obstruction.

```lean
theorem terminal_result_codec4 : TerminalResultCodecGoal18
```

## `AspisPoolHashWireTag4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashWireTag4.lean`. SHA256 `a9d6cd1dd1a76e547837ad177d7833ec8534ea67e3c495eb44272a30073daea6`.

### `withdrawal_wire_tag4`

`AspisPoolHashWireTag4.lean:9`. Consumer discharge or explicit consumer obstruction.

```lean
theorem withdrawal_wire_tag4 : WithdrawalWireTagGoal22
```

## `AspisPoolHashWithdrawAudit4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashWithdrawAudit4.lean`. SHA256 `f12fc72edd14f0767e810c5970b24319c76b037a98897c06ef38e0099deee889`.

## `AspisPoolHashWithdrawBundle4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashWithdrawBundle4.lean`. SHA256 `34c98a5708677ee433597e15fc7d21ed9c717e545208789265cd2dcd8e455dea`.

### `proved_targets_withdraw4`

`AspisPoolHashWithdrawBundle4.lean:20`. Consumer discharge or explicit consumer obstruction.

```lean
theorem proved_targets_withdraw4 :
    WithdrawalRequestBoundedGoal18 ∧ HintSplitGoal18 ∧ CheckpointCodecGoal18 ∧ InvariantFrontierGoal19 ∧
    MarkerEncodingGoal18 ∧ MarkerPackGoal18 ∧ WithdrawalResultValidationGoal22 ∧ NextLaneRowGoal18 ∧
    AuthenticatedLanePositiveGoal22 ∧ ResultEncodingGoal18 ∧ TerminalResultCodecGoal18 ∧ WithdrawalWireTagGoal22
```

### `closed_targets_withdraw4_impossible`

`AspisPoolHashWithdrawBundle4.lean:28`. Consumer discharge or explicit consumer obstruction.

```lean
theorem closed_targets_withdraw4_impossible
    (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) : ¬ Closed22c
```

## `AspisPoolHashWithdrawalRequest4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashWithdrawalRequest4.lean`. SHA256 `e2b5534e3f1ad3fef1b7222efdc3392120fa13baf43613801b3a49529a676285`.

### `withdrawal_public_valid4`

`AspisPoolHashWithdrawalRequest4.lean:13`. Local symbolic component used by the consumer discharges.

```lean
theorem withdrawal_public_valid4 (p : WithdrawalPublic18) (domain : PublicDomain18 p)
    (bound : p.anchor_sequence.val ≤ 1048576) :
    validate_pool_v1_withdrawal_public_v1 p = .ok (.Ok ())
```

### `withdrawal_request4`

`AspisPoolHashWithdrawalRequest4.lean:35`. Consumer discharge or explicit consumer obstruction.

```lean
theorem withdrawal_request4 : WithdrawalRequestBoundedGoal18
```

## `AspisPoolHashWithdrawalValues4.lean`

Source: `docs/research/future-version/lean/refine/AspisPoolHashWithdrawalValues4.lean`. SHA256 `d93a018f4af546c4d2d49234ea66143da3962f4ea36df6fcd1a012faa665b87f`.

### `output_lane_bound4`

`AspisPoolHashWithdrawalValues4.lean:15`. Local symbolic component used by the consumer discharges.

```lean
theorem output_lane_bound4 (digest : Digest12) (canonical : CanonicalWords11 digest) (output : U8)
    (routed : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 digest = .ok (.Ok output)) :
    output.val < 8
```

### `withdrawal_result_validation4`

`AspisPoolHashWithdrawalValues4.lean:28`. Consumer discharge or explicit consumer obstruction.

```lean
theorem withdrawal_result_validation4 : WithdrawalResultValidationGoal22
```
